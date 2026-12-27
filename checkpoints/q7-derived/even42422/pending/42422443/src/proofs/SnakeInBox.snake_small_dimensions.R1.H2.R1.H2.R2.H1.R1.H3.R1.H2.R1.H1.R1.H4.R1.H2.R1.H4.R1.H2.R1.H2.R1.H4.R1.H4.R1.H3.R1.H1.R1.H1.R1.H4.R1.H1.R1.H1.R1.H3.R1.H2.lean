import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s42210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224768221) (lf 8191345248612301635616) (lf 57349)) (node (lf 52228882882575) (lf 13087752250) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711688377) (lf 135798813491208) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 9445723832432693313544) (lf 16846135515) (lf 16846135515))) (node (node (lf 1122313) (lf 3547567) (lf 891820483057057852) (lf 1122313)) (node (lf 55528088969251) (lf 1144037463741677664) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228420168508112928) (lf 1071955127537877012) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332690051105) (lf 891789697402585100) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 140753461313646) (lf 83417800140907063963435012)) (node (lf 828759099802157192) (lf 138553498501216) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 876635) (lf 1071964475467087940) (lf 876635) (lf 876635)) (node (lf 1958123) (lf 990869989521752078) (lf 1958123) (lf 1958123))) (node (node (lf 85231410240267290920763402) (lf 3162463) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751783085) (lf 8412724189696705167388) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 9445372551661757775880) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8117288053041151606810) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597573) (lf 141304358887615) (lf 9445525689442251440164) (lf 1597573)) (node (lf 105014032031887) (lf 878300893853155356) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 1112473779751305228) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 5682263784414951669772) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 7379454317793297612932) (lf 3260687) (lf 891820483728162884) (lf 7379454317793297612932)) (node (lf 95119098552453) (lf 98966515908636) (lf 95119098552453) (lf 95119098552453)) (node (lf 811075) (lf 1112510064977739808) (lf 811075) (lf 811075)) (node (lf 15101321377) (lf 140746884644876) (lf 15101321377) (lf 15101321377))) (node (node (lf 6641530511650192507012) (lf 3408193) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 8412426952121298173980) (lf 3288703013) (lf 3288703013)) (node (lf 14832738445) (lf 1466448) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 8117261028144852451348) (lf 8523735147) (lf 8523735147))) (node (node (lf 18143888236565) (lf 3506535) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466515) (lf 8486276979910565527582) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 84671522357256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 882790194729222170) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483200005) (lf 8658083905) (lf 120957285662756) (lf 2483200005)) (node (lf 53330676293663) (lf 878300894926897196) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899516968988) (lf 12013633548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265136760400524181660) (lf 8781343810401557757964) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 918828892453707908) (lf 3277083) (lf 130855037943876) (lf 918828892453707908)) (node (lf 6912548903) (lf 116558836432926) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 12013830180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 84671925010446) (lf 1876069) (lf 1876069))) (node (node (lf 14429708439) (lf 3424585) (lf 14429708439) (lf 14429708439)) (node (lf 61026184060943) (lf 9150359765465805717532) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 16577708126) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 7231916391796985692180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537050976269) (lf 3539315) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515699) (lf 9150620983040286703660) (lf 1515699) (lf 1515699)) (node (lf 16711868617) (lf 8781388844198808289288) (lf 16711868617) (lf 16711868617)) (node (lf 1693419988264583224) (lf 9445732849527552720922) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1543577607) (lf 141304224751841) (lf 8191246178216592326704) (lf 1543577607)) (node (lf 1008894837821505688) (lf 1008913531800387648) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325087) (lf 806234503185203220) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 9445471633052583362572) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1812111379) (lf 3227941) (lf 1153042459476590672) (lf 1812111379)) (node (lf 31338833158153) (lf 125356405981236) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 107764152565820) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 792711605111881742) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268893321) (lf 3391829) (lf 10268893321) (lf 10268893321)) (node (lf 16040452263) (lf 8412553052910864777244) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 108861583835156) (lf 811091) (lf 811091))) (node (node (lf 8117288054694580748428) (lf 3359103) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543157) (lf 630578718045208584) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 107761266884616) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598971) (lf 990879885126238240) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548869) (lf 140754468946140) (lf 122056528871456) (lf 548869)) (node (lf 86441664369572614550765582) (lf 14362894422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 12013600776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 130851011411976) (lf 14967070875) (lf 14967070875))) (node (node (lf 9740205152082650513412) (lf 3227913) (lf 1153029265336860732) (lf 9740205152082650513412)) (node (lf 55528894341157) (lf 1135033563021803622) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 882803943590625306) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010313297) (lf 9445624755439914237964) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 83418980840616371454885892) (lf 3506487) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550774947) (lf 139654889193596) (lf 12550774947) (lf 12550774947)) (node (lf 1679555) (lf 135802974240838) (lf 1679555) (lf 1679555)) (node (lf 1024107) (lf 8191345238716696985614) (lf 1024107) (lf 1024107))) (node (node (lf 85232590957989897410068490) (lf 3342687) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864788446912544936) (lf 9150611967044938924060) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443482325) (lf 666607515668217864) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 738675006653104154) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1335443) (lf 9445881521099734106334) (lf 1071946878650122276) (lf 1335443)) (node (lf 122608365592719) (lf 1008892084880637963) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860061) (lf 135799081762828) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 666609716033650700) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 122891) (lf 3195157) (lf 8781541999571487998020) (lf 122891)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 1859779) (lf 10738393120) (lf 1859779) (lf 1859779)) (node (lf 141302345474209) (lf 666610814203101198) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538124849165) (lf 6346436651858344083484) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 135805658841168) (lf 6376005711) (lf 6376005711)) (node (lf 8523735087) (lf 720657309608706068) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944730714125) (lf 3244397) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025198314593337364) (lf 9298185920734395400222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 720650712538939400) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 8191246166121964421146) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 10000343173) (lf 8658067553) (lf 140748495257636) (lf 10000343173)) (node (lf 10625612834976808796184) (lf 1135001672419401772) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 1071933685114978316) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 8117288045344570212364) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9961593097067773902854) (lf 3440927) (lf 999907975236288582) (lf 9961593097067773902854)) (node (lf 11342766215) (lf 138549069316126) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 891809491229130800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 87970459942926) (lf 7852564517) (lf 7852564517))) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (node (lf 91277957943850287122137102) (lf 7822203199355556839452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 15973376110) (lf 6510223433) (lf 6510223433)) (node (lf 8657952849) (lf 96766955749396) (lf 8657952849) (lf 8657952849))) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2023609) (lf 9297996781644673400884) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 792708306576998408) (lf 16711950549) (lf 16711950549)) (node (lf 1153058410315284664) (lf 6493992592248802672672) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2617368583) (lf 1157564759124410592) (lf 999895880608383024) (lf 2617368583)) (node (lf 1008911880453062808) (lf 1135014321366990912) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325151) (lf 882803943187972116) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 792710505600253964) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10134659219) (lf 3457321) (lf 15972810832) (lf 10134659219)) (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (node (lf 1477220814650114056) (lf 1466428) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1108016365720846534) (lf 8781442890692871716878) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 76974940848136) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 9932767252) (lf 2007267) (lf 2007267))) (node (node (lf 990879889489035404) (lf 3473791) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362543145) (lf 693629112828510216) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 8117459179931387346952) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 8117450185926272122912) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 155659) (lf 70927023726687) (lf 140748226822176) (lf 155659)) (node (lf 122606352326811) (lf 16644595832) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 1071955126732570632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 6493893502061884063756) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3195149) (lf 655420) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194036617376) (lf 990890334647713818) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12987084341976450695248) (lf 1071933684510752780) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 102266259734690) (lf 7379409281792660979736) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794255) (lf 16577511494) (lf 1794255) (lf 1794255)) (node (lf 8389484589) (lf 8781650056275731136526) (lf 8389484589) (lf 8389484589))) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 105564995944616) (lf 9298275991627431346204) (lf 105564995944616) (lf 105564995944616)) (node (lf 16443416725) (lf 8781316786604770230280) (lf 16443416725) (lf 16443416725)) (node (lf 7852564565) (lf 792718202181648410) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 891802891542118436) (lf 1089541)) (node (lf 8191210140627843104910) (lf 1116999920441557020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 98415686582284) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218709) (lf 8781316788803793485836) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 1206988890263601156) (lf 3326229) (lf 13153992772) (lf 1206988890263601156)) (node (lf 6641602578041397330052) (lf 136349911810076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 98417297031204) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181492323) (lf 8117234003248553295886) (lf 7181492323) (lf 7181492323))) (node (node (lf 5838675991) (lf 3260741) (lf 5838675991) (lf 5838675991)) (node (lf 11879686309) (lf 8264898035527627112476) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 140754065293392) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 9445453623052120358932) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 51129237069837) (lf 3309935) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702322458773) (lf 8412616109902717845544) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 8781370829800298774536) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 999883785980477466) (lf 974935) (lf 974935)))) (node (node (node (lf 11074117765) (lf 70926620958785) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 88521357631641) (lf 1135014320561684532) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 806241099852414990) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 9445453618654073847820) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 96217938911367) (lf 3211553) (lf 120959567364166) (lf 96217938911367)) (node (lf 11745419399) (lf 138549740404776) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 135801497845808) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155788370116) (lf 7305649321597894688782) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 31337759285257) (lf 3342667) (lf 31337759285257) (lf 31337759285257)) (node (lf 11879702671) (lf 9150368772665060474908) (lf 11879702671) (lf 11879702671)) (node (lf 5704933395) (lf 1153052358504087662) (lf 5704933395) (lf 5704933395)) (node (lf 663601) (lf 990873288056471572) (lf 663601) (lf 663601))) (node (node (lf 86322065875085) (lf 3539321) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564839) (lf 9150539925943575281722) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 8781442887394336833544) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 90170691190816) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 1157564758855778496) (lf 120958090969136) (lf 11208302727)) (node (lf 10699552943005363372067) (lf 1144024269602144328) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738222010401) (lf 81371847065620) (lf 35738222010401) (lf 35738222010401)) (node (lf 8265145767599913156766) (lf 8781442889593360089100) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14161240211) (lf 3440943) (lf 8781650099156684619868) (lf 14161240211)) (node (lf 97318121808009) (lf 139650862661696) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 107764152664132) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 9529950222) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805780617) (lf 3473755) (lf 10805780617) (lf 10805780617)) (node (lf 26941189365801) (lf 8412670146501176623132) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 5682236760618164142088) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023651) (lf 8781641052375011262484) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 10469531676) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639529) (lf 806241099449761800) (lf 8120639529) (lf 8120639529)) (node (lf 6376087635) (lf 990866690986868744) (lf 6376087635) (lf 6376087635)) (node (lf 8389615677) (lf 891800692518862880) (lf 8389615677) (lf 8389615677))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985967) (lf 8117360116132747804708) (lf 77978150488493595035746308)) (node (lf 122606352326799) (lf 878307490654584856) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004372998078618) (lf 1152996279988445192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 8190993956846249820172) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 110512261243017) (lf 3326221) (lf 1071977664975962172) (lf 110512261243017)) (node (lf 99517413499043) (lf 86871887822876) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027619828400288) (lf 135800423940128) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321437) (lf 122055186694156) (lf 15101321437) (lf 15101321437))) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 128655344124066) (lf 6862900449926877265948) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925339) (lf 120954265763920) (lf 1925339) (lf 1925339)) (node (lf 8389435437) (lf 5903651739295679725588) (lf 8389435437) (lf 8389435437))) (node (node (lf 981886983952629915) (lf 3359079) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417811) (lf 8412471989217083588638) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 7305604282303086018568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 8781442897289941483546) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630585349) (lf 70927023841377) (lf 999889283538616356) (lf 4630585349)) (node (lf 18144022470681) (lf 1144021518340046878) (lf 18144022470681) (lf 18144022470681)) (node (lf 95507501207548606221221916) (lf 1112510063635562508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053717709) (lf 693631312455745548) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 94568470126724) (lf 3522841) (lf 9445723865418042146884) (lf 94568470126724)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 135800692539428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 9445399576558056931342) (lf 15369789603) (lf 15369789603))) (node (node (lf 14429659287) (lf 3211591) (lf 14429659287) (lf 14429659287)) (node (lf 96768634421388) (lf 6641602571436743295004) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731087) (lf 16577691740) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 8191093040436098662420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521685) (lf 3391859) (lf 51129505521685) (lf 51129505521685)) (node (lf 1098977826827436180) (lf 8265105209906579554348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711868629) (lf 7231862342004387381256) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 120956614574106) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221798021) (lf 141304359002305) (lf 107763951239216) (lf 13221798021)) (node (lf 106113677893785) (lf 1144021520219095098) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 1112510063769780238) (lf 12953575599) (lf 12953575599)) (node (lf 69825364418591) (lf 738667310071709708) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113261375897743) (lf 3391779) (lf 140750776959046) (lf 113261375897743)) (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1071953475719815216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099004218327990436) (lf 9445471634152094990350) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 84122774184073) (lf 3260753) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015240155279) (lf 8264952078723155656732) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 8117450179329202356244) (lf 958547) (lf 958547))) (node (node (lf 121506840682645) (lf 3391869) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023591) (lf 8486529204579442917448) (lf 2023591) (lf 2023591)) (node (lf 16711753881) (lf 999873890375663624) (lf 16711753881) (lf 16711753881)) (node (lf 8255135803) (lf 8117360113933724549152) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355835527) (lf 3227907) (lf 8781650074967428808752) (lf 13355835527)) (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 9932529684) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371950412022486253726) (lf 9395732492) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 46732801122323) (lf 3309873) (lf 9445804943405474496604) (lf 46732801122323)) (node (lf 828759099802173604) (lf 123159530176596) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 647235) (lf 13153894451) (lf 647235) (lf 647235)) (node (lf 1007723) (lf 8117459183229922230286) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 3244381) (lf 1269787) (lf 1269787)) (node (lf 4362477613) (lf 8265105201110486532124) (lf 4362477613) (lf 4362477613)) (node (lf 12544308438262509764628) (lf 639585919246123016) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 13087604776) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622745) (lf 1112497968739041288) (lf 12416622745) (lf 12416622745)) (node (lf 8255135771) (lf 1152996279988125704) (lf 8255135771) (lf 8255135771)) (node (lf 8389566557) (lf 999887084515360800) (lf 8389566557) (lf 8389566557)))))) (node (node (node (node (node (lf 90117) (lf 141304224719069) (lf 120957017227296) (lf 90117)) (node (lf 52231030431759) (lf 13087801408) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416524441) (lf 990890333439754248) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 122054918258696) (lf 14832853147) (lf 14832853147))) (node (node (lf 40134926082057) (lf 3383707) (lf 990899676335603772) (lf 40134926082057)) (node (lf 29140078370853) (lf 1117018065000661092) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 806234503587856410) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329681) (lf 8191246158425383026700) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 83418980732527781374738436) (lf 3359031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745468579) (lf 138553766936676) (lf 11745468579) (lf 11745468579)) (node (lf 745483) (lf 1112519962998456388) (lf 745483) (lf 745483)) (node (lf 1925347) (lf 9530114062) (lf 1925347) (lf 1925347))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751783081) (lf 9150593952646429409308) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 5682263782215928414216) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 87971265249306) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204359) (lf 141304358756543) (lf 882795691481989156) (lf 1204359)) (node (lf 122606218076303) (lf 864776894858919964) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860085) (lf 1112477078286237708) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 5903624713299868942348) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 900812294652502150) (lf 3293455) (lf 8117459212916736180292) (lf 900812294652502150)) (node (lf 125905692598437) (lf 102265050841116) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1112511164489383968) (lf 1614019) (lf 1614019)) (node (lf 141302345490593) (lf 5682263785514463297550) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7822122132367603810436) (lf 3440961) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538393350157) (lf 9150296715071022415900) (lf 33538393350157) (lf 33538393350157)) (node (lf 120960037978252) (lf 974928) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449960495) (lf 84672327663636) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143888236557) (lf 3539303) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 8781343808202534502408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 107762474844186) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 8658067577) (lf 8781641061171104284708) (lf 4630683653)) (node (lf 53328528777241) (lf 878304193461829676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 9396215820) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344028) (lf 6493974566855176880140) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1171471) (lf 3293467) (lf 140750642741316) (lf 1171471)) (node (lf 6912598055) (lf 123155906297886) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 11006828580) (lf 1630279) (lf 1630279)) (node (lf 6778806341) (lf 9445426598155821203470) (lf 6778806341) (lf 6778806341))) (node (node (lf 14429642887) (lf 3457353) (lf 14429642887) (lf 14429642887)) (node (lf 61026049777679) (lf 9297933718055750565916) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 1071978769118249054) (lf 14966972559) (lf 14966972559)) (node (lf 1056879) (lf 792714903646765076) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 3252619) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 792708305234821128) (lf 14430052505) (lf 14430052505)) (node (lf 1693423836756623416) (lf 130852219371546) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 2617319431) (lf 141304224751809) (lf 108863462883376) (lf 2617319431)) (node (lf 8265006124671624773784) (lf 1026927930309902400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 792714901700608020) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 792710504258076684) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 5570207763) (lf 3309861) (lf 14898937936) (lf 5570207763)) (node (lf 31339370061833) (lf 138550545711156) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 108863664209980) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 8117360104038119899150) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 88520954912905) (lf 3490133) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819226767) (lf 9150422815860589019164) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 630578719991365640) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8781541973183208931348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084564) (lf 3383707) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3825639465) (lf 806221308240166920) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253129368) (lf 8781532959386884407304) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 10737909792) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 155655) (lf 139105000128732) (lf 8781650066171335786528) (lf 155655)) (node (lf 88521357615255) (lf 15033983072) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 9127780360) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 140746616209416) (lf 14698569883) (lf 14698569883))) (node (node (lf 9740205152083657170950) (lf 3260681) (lf 108857020432444) (lf 9740205152083657170950)) (node (lf 88253503491431971867082756) (lf 1135043458626453624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 891811142845382682) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555735073) (lf 990868890010124300) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 83418980840616371656237060) (lf 3522871) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15772115117) (lf 6641530511643681980440) (lf 15772115117) (lf 15772115117)) (node (lf 1794253) (lf 990900781685899334) (lf 1794253) (lf 1794253)) (node (lf 876589) (lf 120955809267726) (lf 876589) (lf 876589))) (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (node (lf 97318457409704) (lf 9298185919634883772444) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832803989) (lf 7231790284410349322248) (lf 14832803989) (lf 14832803989)) (node (lf 8121131061) (lf 8191093043734633545754) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597587) (lf 9445881521099734106302) (lf 882795692287361060) (lf 1597587)) (node (lf 7010483411371519295630) (lf 1008892084880957468) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 882803942651101196) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766869) (lf 8117234002149041668108) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 221195) (lf 3227925) (lf 9445624786226239815748) (lf 221195)) (node (lf 125906229502117) (lf 117658213859356) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 16577200160) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 7231790287708884205582) (lf 17248821409) (lf 17248821409))) (node (node (lf 7822230220957885309060) (lf 3178821) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009381) (lf 6862945485923151052828) (lf 4094009381) (lf 4094009381)) (node (lf 7449747535) (lf 140746078945331) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 8117288049742616723476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537051025429) (lf 3309933) (lf 33537051025429) (lf 33537051025429)) (node (lf 93091568007182266614972436) (lf 8486276985408123666472) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 8117288043145546956808) (lf 14967038103) (lf 14967038103)) (node (lf 991351) (lf 108861986488346) (lf 991351) (lf 991351)))) (node (node (node (lf 11074084997) (lf 8658067521) (lf 9445804912619148918820) (lf 11074084997)) (node (lf 10625756950164884652056) (lf 878307492533633076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 1112519959240359948) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 8191075021639542636556) (lf 1826911) (lf 1826911))) (node (node (lf 9961593105863866925062) (lf 3473695) (lf 13288210502) (lf 9961593105863866925062)) (node (lf 15503532199) (lf 94569274638376) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 96762392371248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 9445453619753585475598) (lf 6778560549) (lf 6778560549))) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (node (lf 11142328850567594819598) (lf 7895990175650529263644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513262256791076936) (lf 15972884590) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7449747505) (lf 8781442893991406600212) (lf 7449747505) (lf 7449747505))) (node (node (lf 88521223397525) (lf 3449251) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564851) (lf 7896071253637961613364) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 8117360100739585015816) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 738678305187987488) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 1157564759124410560) (lf 11811815472) (lf 4764852231)) (node (lf 1335331) (lf 1144021520621748288) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 891811142442729492) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 8117360102938608271372) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10403094675) (lf 3522857) (lf 17180917840) (lf 10403094675)) (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477224663142154248) (lf 2023484) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1108016365720846502) (lf 882783596854083598) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268876937) (lf 3473751) (lf 10268876937) (lf 10268876937)) (node (lf 131404458745999) (lf 9150485866255372320796) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 8781280757807751200776) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 1071938082557263892) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 806229004821676040) (lf 4362543129) (lf 4362543129)) (node (lf 6241869907) (lf 8191246156226359771144) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 107762877497376) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 286739) (lf 115457138711704186634747966) (lf 7231916400593078714404) (lf 286739)) (node (lf 88521357582479) (lf 16913031292) (lf 88521357582479) (lf 88521357582479)) (node (lf 11585104751532957909018) (lf 1071931486091722760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817045) (lf 639588116927201292) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 110512261111943) (lf 3244301) (lf 130849266335804) (lf 110512261111943)) (node (lf 88255274414894044227608580) (lf 98966247473176) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 999897533902471194) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12987084341976450695200) (lf 1152998479011381260) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 128654538801314) (lf 9298023787849274884120) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925327) (lf 1071965574978715718) (lf 1925327) (lf 1925327)) (node (lf 1024101) (lf 9445732842930482954254) (lf 1024101) (lf 1024101))) (node (node (lf 120409073901723) (lf 3539297) (lf 120409073901723) (lf 120409073901723)) (node (lf 434227) (lf 9372062967922403770396) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 9445399573259522048008) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 8117360110635189665818) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 2105473) (lf 108862657576996) (lf 872488965)) (node (lf 8191210140627843072142) (lf 1134992876326379548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 76973800554508) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 9445399575458545303564) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 1206988891270258698) (lf 3375385) (lf 1071964470836330564) (lf 1206988891270258698)) (node (lf 8412526040113757855906) (lf 138548935098396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 882803944261713956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106993846205060452603936802) (lf 8191020979543525720078) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5838725143) (lf 3293509) (lf 5838725143) (lf 5838725143)) (node (lf 11879686285) (lf 8412471988117571960860) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 999920075568562268) (lf 5302181903) (lf 5302181903)) (node (lf 140203773485287) (lf 6493992585651732906004) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51131384569883) (lf 3457393) (lf 51131384569883) (lf 51131384569883)) (node (lf 828761849185206420) (lf 8264925065921484406828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 9445453616455050592264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 10335420442) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221601413) (lf 8657838145) (lf 882802289357127728) (lf 13221601413)) (node (lf 106113677910173) (lf 1144021519816441908) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 1112485874513608718) (lf 4228243487) (lf 4228243487)) (node (lf 53332690001951) (lf 6493992581253686394892) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95668115988614) (lf 3244321) (lf 122059079008326) (lf 95668115988614)) (node (lf 15503581351) (lf 98967589650476) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 999897535378866224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134155788370084) (lf 8191093037137563779086) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 31338296188937) (lf 3178833) (lf 31338296188937) (lf 31338296188937)) (node (lf 16040468655) (lf 9297942725255005323292) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1153057310265835630) (lf 6107619411) (lf 6107619411)) (node (lf 8657707057) (lf 9932603412) (lf 8657707057) (lf 8657707057))) (node (node (lf 121506572230805) (lf 3187075) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564823) (lf 8412616123096857378880) (lf 1564823) (lf 1564823)) (node (lf 16711950537) (lf 882780298319200264) (lf 16711950537) (lf 16711950537)) (node (lf 8523833451) (lf 8781388857392947822624) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355786375) (lf 1157563659344150720) (lf 8781641067768174051376) (lf 13355786375)) (node (lf 11208532131) (lf 1008922877850550356) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 135799618797588) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161194654) (lf 882782497342455820) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 9445732885811436437596) (lf 7748434236364146507923)) (node (lf 101716168319113) (lf 123158724870216) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 107760126132292) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 882783597659455502) (lf 1925227) (lf 1925227))) (node (node (lf 12416458905) (lf 3539291) (lf 12416458905) (lf 12416458905)) (node (lf 35737416622121) (lf 9150539909450900865052) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 5903597689503081414664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023635) (lf 122055723565076) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165847) (lf 13087506460) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639513) (lf 98415417982984) (lf 8120639513) (lf 8120639513)) (node (lf 8255168603) (lf 999873890375827464) (lf 8255168603) (lf 8255168603)) (node (lf 8658067549) (lf 108862389141536) (lf 8658067549) (lf 8658067549))))) (node (node (node (node (lf 1106053) (lf 141304358985951) (lf 8191147092427720228900) (lf 1106053)) (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 1112467182681440268) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 78074720927756) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 756688309476966532) (lf 3162383) (lf 14898937916) (lf 756688309476966532)) (node (lf 125905692565667) (lf 92369446043676) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 98417028759584) (lf 565315) (lf 565315)) (node (lf 141302345490653) (lf 8781650055176219508748) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 99516071190661) (lf 3309885) (lf 99516071190661) (lf 99516071190661)) (node (lf 1417261) (lf 7822131141761518780444) (lf 1417261) (lf 1417261)) (node (lf 1053962173398220994) (lf 135804450734160) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441198141484) (lf 6493947549655459119124) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 981886983818403986) (lf 3408231) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482931) (lf 6641602572536254922782) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 693629114774667272) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 990876586591354906) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1409392645) (lf 8658083961) (lf 11006509092) (lf 1409392645)) (node (lf 53328528793629) (lf 878307491728326696) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899919687708) (lf 999897532962947084) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 139103053717661) (lf 693631313797922828) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 112160656171140) (lf 3162395) (lf 122058944790596) (lf 112160656171140)) (node (lf 8412526040113757855876) (lf 102265185058846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7822338331541218279556) (lf 990890335318802468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 6493947546356924235790) (lf 15772475619) (lf 15772475619))) (node (node (lf 10671546515) (lf 3227975) (lf 10671546515) (lf 10671546515)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1071977669606621276) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 90169885884436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 33537319477261) (lf 3424627) (lf 33537319477261) (lf 33537319477261)) (node (lf 516153) (lf 9371909854331165917228) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 7305649318299359805448) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 8781641055673546145818) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7231862348606289805445) (lf 141304358969569) (lf 8781532981377116962864) (lf 7231862348606289805445)) (node (lf 123708011454621) (lf 900827140743299136) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 12013649934) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664186958) (lf 8191093036038052151308) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 927837191354310790) (lf 3457315) (lf 999920069864292432) (lf 927837191354310790)) (node (lf 22542605918217) (lf 125355869110316) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1071955129416925232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134155788124324) (lf 792711603769704462) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10268893333) (lf 3342673) (lf 10268893333) (lf 10268893333)) (node (lf 131404458762415) (lf 8412526031313100505116) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 1007715) (lf 107762072190996) (lf 1007715) (lf 1007715))) (node (node (lf 121506840682637) (lf 3416479) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023575) (lf 9150611991234194735176) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227720) (lf 9127297032) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 8191147090228696973344) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 130853695766576) (lf 13355901063)) (node (lf 1859747) (lf 1144031966183538774) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288241712) (lf 12013699092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 1071933684510588940) (lf 1843297) (lf 1843297))) (node (node (lf 46731190542357) (lf 3375413) (lf 130856782774366) (lf 46731190542357)) (node (lf 792726454291169416) (lf 125358553464916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 745551) (lf 13154803780) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 8191246159524894654478) (lf 8255299691) (lf 8255299691))) (node (node (lf 32437673631771) (lf 3277149) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362477609) (lf 9150548916650155622428) (lf 4362477609) (lf 4362477609)) (node (lf 14832804051) (lf 8190993954647226564616) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 140747421515796) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915351) (lf 13087637548) (lf 52228882915351) (lf 52228882915351)) (node (lf 16711622837) (lf 74772159815688) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 8191345235418162102280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566525) (lf 10738073632) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 155653) (lf 140754468946164) (lf 8781641058972081029152) (lf 155653)) (node (lf 86440483642843358226989070) (lf 13423370312) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711622825) (lf 999897532694511624) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 8781650052977196253192) (lf 14967070931) (lf 14967070931))) (node (node (lf 9740061028098481635332) (lf 3178761) (lf 13153894460) (lf 9740061028098481635332)) (node (lf 55528357437477) (lf 1135032463510175844) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 806241100657721370) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 108861046964236) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83418980840616371656237074) (lf 3424567) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550791341) (lf 138555109113976) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 1153029268759904324) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056427) (lf 1071934784022380558) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957989897477251082) (lf 3277151) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751766697) (lf 9298167905236374257692) (lf 106114751766697) (lf 106114751766697)) (node (lf 117112149942421) (lf 5903624711100845686792) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 9445453626350655242266) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1335431) (lf 140204578824415) (lf 891802890870947876) (lf 1335431)) (node (lf 122608365592731) (lf 900827138327379996) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064438813) (lf 806234502648332300) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 6493920523659648335884) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 900812294652502148) (lf 3326223) (lf 8191246189211708604484) (lf 900812294652502148)) (node (lf 125906229469349) (lf 105563585773596) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 10737836064) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 6051198666989325418510) (lf 17248821469) (lf 17248821469))) (node (node (lf 7822230220957885309074) (lf 3473729) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094042157) (lf 9297870667660967264284) (lf 4094042157) (lf 4094042157)) (node (lf 1695823) (lf 2023504) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 6051252713483388846100) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537319477275) (lf 3178861) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661720085) (lf 9150539910550412492830) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 9445426594857286320136) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 8781532969282489057306) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 70926889590881) (lf 122056797306916) (lf 4630814725)) (node (lf 53330676293661) (lf 1026927928967725100) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 16577036300) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811278492) (lf 720652910220017676) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 25840603750407) (lf 3326235) (lf 9445804930211334963268) (lf 25840603750407)) (node (lf 11342766243) (lf 125354929586206) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 16577232932) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806309) (lf 6493974567954688507918) (lf 6778806309) (lf 6778806309))) (node (node (lf 7895918115861830975622) (lf 3490121) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61027123585039) (lf 6862972507520915324956) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 1112519964743286878) (lf 16040714383) (lf 16040714383)) (node (lf 909393) (lf 8117360107336654782484) (lf 909393) (lf 909393))) (node (node (lf 51131384569877) (lf 3375481) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515687) (lf 8412616113201252728878) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 7231916385199915925512) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 140747824168986) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4764803079) (lf 141304224555201) (lf 9445624775231123537968) (lf 4764803079)) (node (lf 1008911880453079196) (lf 1035935129564659776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819226783) (lf 792714906264010772) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862871) (lf 7231916387398939181068) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812127763) (lf 3375401) (lf 1071978764487606352) (lf 1812127763)) (node (lf 10920724719606218145828) (lf 116560715481146) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120437257) (lf 120958292295740) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 8191147080333092323342) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 101715631349909) (lf 3359063) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040583343) (lf 9297996768450533867548) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 8117197971152999383048) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 990873288056635412) (lf 2023669) (lf 2023669))) (node (node (lf 990879889489084556) (lf 3408255) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639449) (lf 630578722608611336) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 9445615746041636225032) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 1071944679626866720) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 286727) (lf 140754468896988) (lf 9445732852826087604256) (lf 286727)) (node (lf 88521357615247) (lf 15302418532) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624059232283) (lf 16577003528) (lf 67624059232283) (lf 67624059232283)) (node (lf 16846119067) (lf 9445804897225986129928) (lf 16846119067) (lf 16846119067))) (node (node (lf 9740205152083657170948) (lf 3326217) (lf 13288128572) (lf 9740205152083657170948)) (node (lf 88255274414894044227608610) (lf 1144052856904466556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695649) (lf 98416626106394) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313249) (lf 999876089399083020) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 86321931657363) (lf 3359035) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550791331) (lf 6862891440528599253016) (lf 12550791331) (lf 12550791331)) (node (lf 1925325) (lf 999907980940656710) (lf 1925325) (lf 1925325)) (node (lf 8389484645) (lf 8781641049076476379150) (lf 8389484645) (lf 8389484645))) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (node (lf 105564995961004) (lf 9371972895929856196636) (lf 105564995961004) (lf 105564995961004)) (node (lf 16443416773) (lf 666607517010395144) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 90170288537626) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597603) (lf 9445881521099733975230) (lf 107763145932836) (lf 1597603)) (node (lf 8191075032088930599054) (lf 1026927927893983260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 891811141905858572) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 8191020978444014092300) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1155085) (lf 3277077) (lf 990899676335702084) (lf 1155085)) (node (lf 125905692565637) (lf 123155772080156) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 792723697793630244) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564941984) (lf 7305577264003856629774) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1677910035) (lf 3195205) (lf 1677910035) (lf 1677910035)) (node (lf 3020201997) (lf 7379454319987958022172) (lf 3020201997) (lf 3020201997)) (node (lf 5436465167) (lf 140749501890640) (lf 5436465167) (lf 5436465167)) (node (lf 69826438324271) (lf 87970862596116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51129237069845) (lf 3342701) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 7822257249148155150376) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 8191075019440519381000) (lf 14430036119) (lf 14430036119)) (node (lf 1040503) (lf 8781541976481743814682) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221568645) (lf 8658034785) (lf 11811651632) (lf 13221568645)) (node (lf 10625756967207516225564) (lf 1026927929504596020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 1153019920293822476) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 87970325725196) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9961593105864873598986) (lf 3522847) (lf 1071965570347958342) (lf 9961593105864873598986)) (node (lf 11745419427) (lf 102265856147496) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 98418102501424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909316706469) (lf 6493992582353198022670) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 18143619751945) (lf 3260747) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702695) (lf 8264925057125391384604) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 16577839214) (lf 5839167571) (lf 5839167571)) (node (lf 1056849) (lf 9445525680646158417940) (lf 1056849) (lf 1056849))) (node (node (lf 88521223397517) (lf 3473785) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466535) (lf 8412616116499787612212) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 8191147077034557440008) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 8117306070738196004896) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9597689991) (lf 9482770506747171569856) (lf 1071953475720052784) (lf 9597689991)) (node (lf 2617548835) (lf 1008916280780783688) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260913) (lf 81369229582356) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699579551) (lf 8191147079233580695564) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14161191059) (lf 3359023) (lf 1153052355081388112) (lf 14161191059)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 1477224663142137864) (lf 891820490371940420) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1108012517094375590) (lf 891790796243042318) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12416393365) (lf 3490135) (lf 12416393365) (lf 12416393365)) (node (lf 8781505959783715618958) (lf 9371846795140289593372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 9445363544462503018504) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 1153002877057892372) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 3539327) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 693629117391912968) (lf 8120705081) (lf 8120705081)) (node (lf 8255152219) (lf 108860778528776) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 8781532972581023940640) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 115457138711704186634616894) (lf 7305703376888051138596) (lf 548883)) (node (lf 122606352326807) (lf 17047249022) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325083) (lf 1152996279987888136) (lf 12819325083) (lf 12819325083)) (node (lf 53332555816989) (lf 7305550241306580729868) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 92919001325701) (lf 3260685) (lf 140746078945340) (lf 92919001325701)) (node (lf 99517145063587) (lf 125354526933016) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119008) (lf 12013748250) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12987084341976450596896) (lf 120955675049996) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 86321931657349) (lf 3178813) (lf 86321931657349) (lf 86321931657349)) (node (lf 128655344124076) (lf 8265042148516679974936) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794243) (lf 120952453726259) (lf 1794243) (lf 1794243)) (node (lf 827437) (lf 130851414065166) (lf 827437) (lf 827437))) (node (node (lf 837756402579759250) (lf 3228003) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 483379) (lf 9372080982320913285148) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 6493947543058389352456) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 8191147086930162090010) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1409359877) (lf 70927023841401) (lf 8781541981979301953572) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 878296495940796446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 135799081926668) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890863261) (lf 5903651734897633214476) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 9887652997285959254020) (lf 3408153) (lf 1153029265336959044) (lf 9887652997285959254020)) (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 891811143516471332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 81373390077966) (lf 15504023779) (lf 15504023779))) (node (node (lf 10671562903) (lf 3342661) (lf 10671562903) (lf 10671562903)) (node (lf 11611185293) (lf 9150341751067296202780) (lf 11611185293) (lf 11611185293)) (node (lf 7449862223) (lf 1112511168515915868) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 738671706776043540) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 3482023) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098979476296319140) (lf 8412526040109193527340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101255893) (lf 6493992579054663139336) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 1071941381092147226) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074183301) (lf 141304359002361) (lf 8117450194722365145136) (lf 11074183301)) (node (lf 106113677910169) (lf 878307492936286266) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 135799215980558) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 738667308729532428) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 113260302033030) (lf 3277089) (lf 8781650087062056714310) (lf 113260302033030)) (node (lf 15503515783) (lf 105564659515436) (lf 15503515783) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 12013928496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909249589412) (lf 90169483231246) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10330428900450345598996) (lf 3211601) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 102157552558725185994768402) (lf 5239505895649074839560) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395038999150640) (lf 7305793440084505690132) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 121506572230797) (lf 3219847) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023615) (lf 9298185939426093072448) (lf 2023615) (lf 2023615)) (node (lf 15101141145) (lf 891787497708158984) (lf 15101141145) (lf 15101141145)) (node (lf 8523833403) (lf 7305703374689027883040) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3162371) (lf 9445723854422925869104) (lf 10134610055)) (node (lf 1351843) (lf 1135023667417153620) (lf 1351843) (lf 1351843)) (node (lf 70922862567473) (lf 990890334245060628) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918371161129118) (lf 891789696731414540) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1220629) (lf 3522863) (lf 130856648556636) (lf 1220629)) (node (lf 101716705222793) (lf 125357748158536) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490495625) (lf 135802840023108) (lf 13490495625) (lf 13490495625)) (node (lf 909419) (lf 107761669537806) (lf 909419) (lf 909419))) (node (node (lf 12416393353) (lf 3178845) (lf 12416393353) (lf 12416393353)) (node (lf 3288719401) (lf 9298113862040845713436) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879316) (lf 6493893499862860808200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023603) (lf 8781650059574266019860) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121423) (lf 10603749406) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526453) (lf 882803942382665736) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 9127460872) (lf 6376087579) (lf 6376087579)) (node (lf 8658067517) (lf 9445624766435030515744) (lf 8658067517) (lf 8658067517))))) (node (node (node (node (lf 1204357) (lf 141304358985919) (lf 96768029491236) (lf 1204357)) (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026797) (lf 806225706555179020) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 8781289767206029213708) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 900803497552822404) (lf 3211535) (lf 15972810812) (lf 900803497552822404)) (node (lf 125906229436579) (lf 94568469331996) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 87968916832288) (lf 581699) (lf 581699)) (node (lf 123710025212065) (lf 9445732841830971326476) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538393350181) (lf 7895918118056491204636) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738501) (lf 122057803939920) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 693635710502256660) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621714) (lf 3424615) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1532083) (lf 7895981169550786134046) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 8117261021547782684680) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549861) (lf 10335256602) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 70927023808609) (lf 1071946878650286116) (lf 2483134469)) (node (lf 35736342749209) (lf 1135014319756378152) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 1112511163147206668) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053652125) (lf 8117261023746805940236) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 112161729912964) (lf 3195163) (lf 8781650085962545086532) (lf 112161729912964)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 999897534573559844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7305604285601620901902) (lf 15504007331) (lf 15504007331))) (node (node (lf 14429642899) (lf 3375433) (lf 14429642899) (lf 14429642899)) (node (lf 26941189316623) (lf 8264916049926136627228) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 1112519964609069148) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 8781388850795878055956) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129505521677) (lf 3473779) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 8412724198492798189612) (lf 516135) (lf 516135)) (node (lf 15101255881) (lf 738665111048454152) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623476) (lf 122056126218266) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1105927) (lf 141304358969537) (lf 891809488611885104) (lf 1105927)) (node (lf 123708011454617) (lf 954870336271843392) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 806229005626982420) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 90169349013516) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1204243) (lf 3178789) (lf 14764703824) (lf 1204243)) (node (lf 26940786663433) (lf 138550008840236) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1071953476324278320) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7231916388498450808846) (lf 1892455) (lf 1892455))) (node (node (lf 88520954929289) (lf 3342675) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221903) (lf 9297969746852769595420) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 6051162634893771505672) (lf 14698602707) (lf 14698602707)) (node (lf 1007699) (lf 8781532965983954173972) (lf 1007699) (lf 1007699))) (node (node (lf 121506572181645) (lf 3441021) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361316282518) (lf 9298185943824139583560) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008923978503880856) (lf 1071931485487333384) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 96767761055776) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 140749300564016) (lf 13356032135)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288176160) (lf 9933086740) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051153) (lf 107761535320076) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 46732801155093) (lf 3391797) (lf 140752387571806) (lf 46732801155093)) (node (lf 828755251310133384) (lf 138552693194836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876623) (lf 13154312260) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 108861181181966) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437673615379) (lf 3293533) (lf 32437673615379) (lf 32437673615379)) (node (lf 11215908654132681343016) (lf 9298122869240100470812) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916741) (lf 78074452492296) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 9445804903823055896596) (lf 1859795) (lf 1859795))) (node (node (lf 34636696870927) (lf 13087653934) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526441) (lf 98415418146824) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 120955406614536) (lf 14967087323) (lf 14967087323)) (node (lf 8389369917) (lf 1071944679627030560) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 286725) (lf 1153060609606975708) (lf 9445723845626832846880) (lf 286725)) (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 9127223304) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 9445732839631948070920) (lf 16846151899) (lf 16846151899))) (node (node (lf 9740205143286557491204) (lf 3211529) (lf 1071964470836232252) (lf 9740205143286557491204)) (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744801) (lf 98416625942554) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010329633) (lf 8781541968785162420236) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83418980840614172431630340) (lf 3473719) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15772016813) (lf 139654620758136) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 108863664291910) (lf 1695949) (lf 1695949)) (node (lf 876645) (lf 1152999578523009038) (lf 876645) (lf 876645))) (node (node (lf 85232590957988797898440714) (lf 3318163) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446912544936) (lf 9371954881531346681884) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804037) (lf 6493920521460625080328) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 6493992588950267789338) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597575) (lf 140203773386943) (lf 11006345252) (lf 1597575)) (node (lf 122606218043535) (lf 954870333855924252) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860077) (lf 98415686418444) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 666609714691473420) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 106507) (lf 3178773) (lf 108864805060676) (lf 106507)) (node (lf 125905424130181) (lf 109961632350236) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 12013797408) (lf 1728707) (lf 1728707)) (node (lf 15101304993) (lf 6493920524759159963662) (lf 15101304993) (lf 15101304993))) (node (node (lf 7822230218758660702340) (lf 3522881) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288702989) (lf 9371657643955939688476) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 130853897093200) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 7231844334202947633172) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129505521691) (lf 3195245) (lf 51129505521691) (lf 51129505521691)) (node (lf 93089501971846011145191444) (lf 8412724190796216795166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 720650711196762120) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 891797393983979546) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 70926889590849) (lf 130852890460196) (lf 9463472261)) (node (lf 53330676293657) (lf 1116999921515298860) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 1071955127001006092) (lf 4362592303) (lf 4362592303)) (node (lf 9298154428528259072156) (lf 720652911562194956) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9961448981879698046982) (lf 3490077) (lf 990900775847329862) (lf 9961448981879698046982)) (node (lf 11745435815) (lf 136350046027806) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 891809487940640816) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 720654011073822734) (lf 7852564549) (lf 7852564549))) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 11142328850567662002214) (lf 7379481341585722294300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510223439) (lf 15972810803) (lf 6510223439) (lf 6510223439)) (node (lf 909361) (lf 8191147083631627206676) (lf 909361) (lf 909361))) (node (node (lf 51131384569869) (lf 3408249) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 8412553066105004310580) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 7305703361494888349704) (lf 15101239497) (lf 15101239497)) (node (lf 17249018041) (lf 9445804907121590779930) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1543626759) (lf 141303956119745) (lf 990888681219424304) (lf 1543626759)) (node (lf 1008911880453079192) (lf 1116999922857476160) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 98416223289364) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162911) (lf 7305703363693911605260) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5570256915) (lf 3424553) (lf 1153043558988234832) (lf 5570256915)) (node (lf 10920724719606218145800) (lf 123157785346106) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1477224663142154308) (lf 135804450734140) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407143297191) (lf 96766553096206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805780629) (lf 3408215) (lf 10805780629) (lf 10805780629)) (node (lf 16040452239) (lf 9371783744745506291740) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 8190984947447971807240) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056437) (lf 999880487445594132) (lf 2056437) (lf 2056437))) (node (node (lf 990878240020267148) (lf 3441023) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120639541) (lf 806225706286743560) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 891787498379329544) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 882793493264105504) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548871) (lf 2089087) (lf 130852622024736) (lf 548871)) (node (lf 105014166282395) (lf 15436636262) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751533025091634) (lf 1071931485487259656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 6051171644292049518604) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 92919001325703) (lf 3178765) (lf 122052099571772) (lf 92919001325703)) (node (lf 88255274378863047984037892) (lf 85772107743256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 135800021450778) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010214945) (lf 9395896332) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 99516071190675) (lf 3391803) (lf 99516071190675) (lf 99516071190675)) (node (lf 15772115119) (lf 7379400274593406222360) (lf 15772115119) (lf 15772115119)) (node (lf 1695939) (lf 13289021510) (lf 1695939) (lf 1695939)) (node (lf 7181475885) (lf 122055320911886) (lf 7181475885) (lf 7181475885))) (node (node (lf 120409073885339) (lf 3490145) (lf 120409073885339) (lf 120409073885339)) (node (lf 105564995961000) (lf 9150620974244193681436) (lf 105564995961000) (lf 105564995961000)) (node (lf 14295802005) (lf 81372987424776) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 7231916395095520575514) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 873787397950718084) (lf 9445881518900173848766) (lf 8781532974780047196196) (lf 873787397950718084)) (node (lf 8191210140627843104918) (lf 1035935127148740636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 76971183071244) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766813) (lf 81373255860236) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1206980094170578948) (lf 3293461) (lf 999906875724660804) (lf 1206980094170578948)) (node (lf 125906229436549) (lf 125354795368476) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266882) (lf 792723702357032996) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6913040483) (lf 666610815545278478) (lf 6913040483) (lf 6913040483))) (node (node (lf 2080579607) (lf 3227973) (lf 2080579607) (lf 2080579607)) (node (lf 4094009357) (lf 7822176177757792567324) (lf 4094009357) (lf 4094009357)) (node (lf 6375989319) (lf 140746079264848) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 8781370836397368541204) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537051025421) (lf 3285391) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025301) (lf 9298023796645367906344) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 87970057289736) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 990876586591518746) (lf 974951) (lf 974951)))) (node (node (node (lf 10000375941) (lf 8658034753) (lf 1071953475719888944) (lf 10000375941)) (node (lf 10625756967207516209176) (lf 1116999922052169780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 806229005224329230) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034719) (lf 8781370831999322030092) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 81605370723245044522893318) (lf 3178785) (lf 1153030364848586822) (lf 81605370723245044522893318)) (node (lf 15503515811) (lf 125355600674856) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 96765009854512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705543946405) (lf 7231862345302922264590) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 31338296188949) (lf 3293515) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819243183) (lf 8412499009715336232988) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 17181892736) (lf 6107603027) (lf 6107603027)) (node (lf 1056817) (lf 882786895388966932) (lf 1056817) (lf 1056817))) (node (node (lf 121506840682651) (lf 3506553) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 8265105214304626065460) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 96766150443016) (lf 14295834777) (lf 14295834777)) (node (lf 8389615707) (lf 8191093047033168429088) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10134560903) (lf 1157564759124213952) (lf 8191345257408394657840) (lf 10134560903)) (node (lf 6644080675) (lf 1135017070347386952) (lf 6644080675) (lf 6644080675)) (node (lf 35738356260897) (lf 98416223453204) (lf 35738356260897) (lf 35738356260897)) (node (lf 9371954918371161194702) (lf 96766418878476) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10403111059) (lf 3408175) (lf 122060555403356) (lf 10403111059)) (node (lf 101716705222821) (lf 138551351017536) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512069) (lf 107757508788275) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 990869989521588238) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 101715631349897) (lf 3539287) (lf 101715631349897) (lf 101715631349897)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 64327672045589) (lf 5460875831733246869512) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056439) (lf 120956211920916) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 13087473688) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825541145) (lf 806234502379896840) (lf 3825541145) (lf 3825541145)) (node (lf 6241869851) (lf 8781541966586139164680) (lf 6241869851) (lf 6241869851)) (node (lf 8389615709) (lf 9445615759235775758368) (lf 8389615709) (lf 8389615709))))) (node (node (node (node (lf 548899) (lf 115457138711701987074490430) (lf 792723699739787300) (lf 548899)) (node (lf 105014166282383) (lf 878287699444989976) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845856923) (lf 1153019920025387016) (lf 16845856923) (lf 16845856923)) (node (lf 68725718605909) (lf 8117206980551277395980) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 110512261111941) (lf 3293453) (lf 14764703804) (lf 110512261111941)) (node (lf 125905424130211) (lf 138548666662936) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231053472) (lf 1071955127940530202) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12987084341976316379168) (lf 9445723834631716569100) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 99516339658901) (lf 3195197) (lf 99516339658901) (lf 99516339658901)) (node (lf 128655344107682) (lf 6420178592157042720796) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925315) (lf 120958292295760) (lf 1925315) (lf 1925315)) (node (lf 1024045) (lf 140747018862606) (lf 1024045) (lf 1024045))) (node (node (lf 981871590655615122) (lf 3342691) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417827) (lf 7822176178857304195102) (lf 417827) (lf 417827)) (node (lf 134704470204565) (lf 693629113432489992) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 96767358402586) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483101701) (lf 8658083965) (lf 990882084149657636) (lf 2483101701)) (node (lf 1318945) (lf 1134993975838007326) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 990890333708189708) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 6493947545257412608012) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 95118293049477) (lf 3490073) (lf 120959433146436) (lf 95118293049477)) (node (lf 8412526037914533249156) (lf 92369580261406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 98417297195044) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772459235) (lf 8781316789903305113614) (lf 15772459235) (lf 15772459235))) (node (node (lf 10268893319) (lf 3162439) (lf 10268893319) (lf 10268893319)) (node (lf 97318390243469) (lf 9297915703657241051164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989263) (lf 14765416540) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 738671708118220820) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537319477269) (lf 3359091) (lf 33537319477269) (lf 33537319477269)) (node (lf 1098979476296319124) (lf 9297969755648862617644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150857) (lf 738665109706276872) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 1153006175592775706) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221666949) (lf 141304359002337) (lf 8191237171017337569328) (lf 13221666949)) (node (lf 123708011454623) (lf 1135014320964337722) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 98415820800014) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938719) (lf 7305649320498383061004) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 113261375774854) (lf 3326241) (lf 130855172161606) (lf 113261375774854)) (node (lf 8486285992611741450374) (lf 109962706092076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 16577331248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099004218327990436) (lf 8781388847497343172622) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10330428896601853558792) (lf 3244369) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131403519221927) (lf 6862999529118679597084) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 882786896194338836) (lf 958563) (lf 958563))) (node (node (lf 88521223348365) (lf 3375485) (lf 88521223348365) (lf 88521223348365)) (node (lf 1368215) (lf 9298276011418640646208) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 990866690986704904) (lf 16711950489) (lf 16711950489)) (node (lf 8255266875) (lf 792721500716531744) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 122057602613296) (lf 11208351879)) (node (lf 15235063971) (lf 1144030866671910996) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 999897533499818004) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918370892693662) (lf 990868890009960460) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 46730922074131) (lf 3244337) (lf 140752253354076) (lf 46730922074131)) (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514207752328) (lf 999906881429028932) (lf 110514207752328) (lf 110514207752328)) (node (lf 876643) (lf 891790796914212878) (lf 876643) (lf 876643))) (node (node (lf 6789122479188201341064) (lf 3195229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362477615) (lf 9371900838335818137628) (lf 4362477615) (lf 4362477615)) (node (lf 12544308434414017740820) (lf 639585917903945736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 9445732846229017837588) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 13087522846) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 891811141637423112) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 1071931485487497224) (lf 6107586587) (lf 6107586587)) (node (lf 70926889361469) (lf 990879885126402080) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 8781442902787499622436) (lf 1335429)) (node (lf 122606218076311) (lf 878297595318222876) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311931) (lf 806229005090111500) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 9445372553860781031436) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 900812293645844612) (lf 3244303) (lf 17180917820) (lf 900812293645844612)) (node (lf 99517413531813) (lf 95667980976156) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 135800424103968) (lf 680003) (lf 680003)) (node (lf 17248821471) (lf 130851279847436) (lf 17248821471) (lf 17248821471))) (node (node (lf 117110136348821) (lf 3375425) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941055082509) (lf 8264852999531353325596) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 655411) (lf 13758931085) (lf 13758931085)) (node (lf 7449960551) (lf 693635711844433940) (lf 7449960551) (lf 7449960551))) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (node (lf 1466531) (lf 8264916051025648255006) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 8191047997842755108872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 7305793443383040573466) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630618117) (lf 8658083937) (lf 1153011673150914596) (lf 4630618117)) (node (lf 53328528793625) (lf 810742495423397932) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714816837451367415836) (lf 9395658764) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976811344076) (lf 84671790792716) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 112161730035853) (lf 3244315) (lf 9445732872617296904260) (lf 112161730035853)) (node (lf 3154452519) (lf 109961766567966) (lf 3154452519) (lf 3154452519)) (node (lf 8412670170696942895236) (lf 11006271524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 693632413309550606) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671546503) (lf 3408201) (lf 10671546503) (lf 10671546503)) (node (lf 34637904994319) (lf 8412490002516081475612) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 14899634270) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712428351662) (lf 9445471637450629873684) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51131384602653) (lf 3506547) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 9371954890327439704108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950551) (lf 90169080578056) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 8781650062872800903194) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1006706695) (lf 141304358772929) (lf 8117459201921619902512) (lf 1006706695)) (node (lf 864779649745649816) (lf 963877535526600768) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325103) (lf 806232304161914900) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664186910) (lf 8781388846397831544844) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 1543675923) (lf 3195173) (lf 1071977664975962192) (lf 1543675923)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1112519961656279088) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365639) (lf 7305703364793423233038) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10805780631) (lf 3375445) (lf 10805780631) (lf 10805780631)) (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 630578718649188360) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 891794095449096212) (lf 1007667) (lf 1007667))) (node (node (lf 720662262378037388) (lf 3539325) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1515577) (lf 9298185957018279116896) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227672) (lf 882780299124572168) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 9445525687243228184608) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9445804919216218685488) (lf 7305658333200028598407)) (node (lf 29139809902627) (lf 1135030264486920288) (lf 29139809902627) (lf 29139809902627)) (node (lf 96718788228421268019740704) (lf 16577101844) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 9445615748240659480588) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 46732801187861) (lf 3424565) (lf 9445804944504986124382) (lf 46732801187861)) (node (lf 828759099802173576) (lf 125359358771296) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647179) (lf 16577495108) (lf 647179) (lf 647179)) (node (lf 16846282987) (lf 8781541969884674048014) (lf 16846282987) (lf 16846282987))) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (node (lf 97318524526761) (lf 9371909845535072895004) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916693) (lf 8781289765007005958152) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 720660606801412122) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 13087703092) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 74774777298952) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 8781641045777941495816) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 1153009474127659040) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))))
set_option maxRecDepth 524288 in
private def p42210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb409352ada486099a955c50b032d482627f84fb24114aa60b1809ca54f009493a52a58a320c62951c051250f09d494352a18c12067248cc9af1231226648e8898a53f161c320529d866a030246ac9af11a94a6e036923aa5331c0418c925706294a5e4ea8976a52b1c0439e52938b161902948c701063200b428d528f86ce0362946d26f00360352945d15b0c494a26380851aa50f0cd415852858d3e19d2941c5fd103e1a6c33a528186ce1c048c7527f8f3e201293ec1bf0c4949ee075880ca4f301b406a5277881649d63808318a4e703ac938c609032d49be29081db017549b601980b0a4d71ee43da8678a4d3142c28392678f721ed433752658a1a0d7c13c8312a4c709d40175261879a1dfc375525f8f6a1f1c8d7525d86ba035a92dc033011149660d1923101c2480a460c9af1181495e13a8338a4ab09d418c52538b5219ba928c81f0ce9493e02680a0a49b01cc27884d6a4971f1c2f1524984ea0ad2923c58f024549160b3858f01d6015c0915243890e12341ee52418a1248fe1d0839f005d48f61b2873ca4770d9c06b48f9930e23e291cc48d10e548de10c8670a46b256c4bf854b09f6188a8ffc03f23fd48ce02b851d0b2a12ea918c0a7007606d4057522f8426085c1ee51038582440a4d5c987135548b628f80c08cef016425f46738cee144433951ab8f6a118c8d5482d8f6a20b2915c04d09ea12fa914c40505fd489e3e687ad106e1ca440952258736045c1fc83b6a447021c44dc89b13a62212721ce4303623f62910c3c7078608d290fc69d0c8925464a88504a43b24b44aa521b807e486605892178a96485644c891d12b5474e0588893011222264e1888893c3474c4f049a793aa269a490c9210751484e0de8f9288230e540bd8410a4230e54208520f878e0f0c115520d93c627823e4c7b3080a1f22905c5f503fe060a904c0e10305481e8fe80b0a40b2274496c9d51259480e0c19201a252223a8ffc0af096247f644c891d126947ee49d89c3113d47e63d79102a3ef05ac04e48ff939623fa486c9e3121947d6835906309be41628f9c3f705fd47c616586eca3df47141d451ed8f661f228f5c171013947a62d48670a3cf05c413151e58af61e028f1c1670241469e3d98405234d119e233873aa3c3047432051df8f561e2488f87c112cb474c4b2513985ca0efc89c88e4a2d3081c1df9169119147760e38f52a3b7071471e43a987260ea28ecc9c723af276c4b051d587360fd43d083b6a35b1edc8d651d393c627128e5c3f10f56472a474c9b511d147461fa8492a39f248c4e4c9cb13910ee61cd83b8a39b1f6c40251cb85ce1f048e4c8e9136a27328e3c39b07ea0eda8e2c8fd138d470e234822a8463162c094422d845a0f4c11851c1835a38d28dfc24b1ea3224478ec9d511a1249e78e81b11ea122064408926a37b1ad436851bb92d6267e4da899ea3731ecc3cb91ad078a1f228dbc7b30f360fec3e451b593b622d24dbc8b302a9220e44189b70ec546ce8cb88b2a36323f445a51af878a0f0c41587770dd546b635a86ec9243248447ec9db11f946ae3f3882c9207220c48183be91cf272c473499993c626628d4c155077e44e445951a78f2a1f224d9c9b513653c660de8f18a34b1dec1ee51a38fb61e028d0c7b508ce20b4417877b06ae0f728cfc17101413cae26f8bf6916f06c40d18f2a90ff21fc45b519d873a1ed43f38780876b0e6c1da519b82d60282226c44d081f1f441ca840ea33326644f188e4a32f278c4b251958fb620aa8c9c6a702ce46460ec8268a31f09d4189518d8962040c49888ad935e22b2406c603032d0ece1cd83b2901320343b38808a3171e7440591898eee1b4a8c3c79f10151b6e223847f077e44e448f46d58f6e0b3c35e86ea89331b543b486da892f12641e18496a267141405a9133128d46161e183d105f9460e108918181d6065a8bfc1db22fb014c05d517b8f461b428bcc85f08ba20b28bbc40305fd45d60eb9173809e02ea8b8c48b090a0f728b7c5a909a945b64d4892f938624ba2d1c7b10b4545ae290804f03ba02ea88ac053222945a64e5890489af129426b516780a6147c05e5165866e02f2479c9b511e50c0616586ee85f70bec1e28300a2c70b4c35a86eaa2c3035406b809f013a050423284032235457e1a9873a90f702c4449887b125e12ca8aec89522b726bc4bd515989361b2c259515789361b2c02284b2a2ab0b3c166873aa2a7058c0905151808a126c2598291229f24cc471c98711c545363028780a2970d048a051498c12146a891c03d224602c28a3c7fd0e3502c605380b0a28b011416f84e12287019404451418152032a89fc35101ad44f604f809d2277100c17c493793a624da89cc9e3120544de178809ea26b0534125513393a6223a898c06b0195045623487db022944be447912d93a6226a895c15d07b944a64e988baa24f22f44ea889ca24b26ac4c38896a2470a3c890c89311c3270c470498f9322263a88fc54d0b3d04563da866910ae20b2086c10d022a00ba88ec5410e7d446e3db82cb07b9446623187e70831445e2a280da854f0a5c153802ea22b147c25e51138892090423f51118f6a1cd4887c2d30de1443639382c3068d442e16586eaa21316cc09c85e4a20f01ec26d510587c2106c23d51038d5e1b823dec7ab0f792f063d587af1781) (q (ReplayFast.packedGroup 6 0x129c2b044bb894612ea417c7b5105d03ce1d080f2876f0e6c1db46ed8f6e1bb2887c7b7221d1bc63db86f08dd31edc374510b8f6e442a375c7b70dd51bbe3db86ee89b3129426c44d5894a135235fc4a90d7d12e625184b88983128c26044bf894612fa25ec4a3097916ce3dc85b28b27128c2c943698a8a0da2930c77524c148ce2519232a22b128c88a539d86a2083406c8513231d26be03c853f227d26164d78984a407029c0d480e1240602d29cdc0290612066a9ccc331231d4e5e039816300924e56279809c82cb0f740b283ad02414e4e4968886a7230cc415a538f85621e948e3459380b214742c986cf09814e36353929ea71714f428d4fe18c023f829c4c4a509de48ca9c3c04b24c54e1617a82ed041e082c1ee529f8a3a4a7a9c1c53b23d14db60b1933505ea0bb4917936d04bd4e0628385110c814dfe106880d04ca008c07784830912034c9bec35507b926c64c389b0a6f70cc415953798946161c260537786620d4413a8311231e144c382841901b148de2a185fd0d3a48da9bac27f02014dce2a2937186ba1cea9b7c54524b94db6917848307060f7403a80d2a6d7013428e84a30b0e13d425d53698a424d629a7c163269d4d9e2449356a6cb015415a40cb80d602a424e8887113a24e404380890192032c264813108a60afc9aa5363807e0cb4365887aa6c31f8418b535f8152221c44e80870192051c0f58260a6af01bc9ab535d89060d6c1c7535b8a42076c9acc333017d4d5e03883dca69f4d3c0915355a4b6021c1f79138a6a70efc48289cb11e20d1a9a8c5410bfa1a74338534f8046026a8ccd19905c94d2e29081db2693011c05d53478ac64d1a446c91d111945fe28e917ea68f166c0a385dc814b073c40640a38146006c05253458f3a201284ac4a30a3a161c02c84baa1271c041a98312a11f13ec845c7fd0c4913fe032925a857713fc3a88525211614c4849874f212a14bc9a5908e85670aec00f82b286d301dc1b480d6a67b1e74405533189220fd41ff8120a61b0fdc09052d9843a0f727f0c5ff0f0113fe27f8751261a1d448654581a5b214bc29890e489ff149427f82190b024d0c29380d90a620d9c9a445818a4a13fc10c80d926a60d9c7f044ff8a4a4d449a18527268a13fc0cf81bb034a06dc0df8f7f268e3c7c8b5934e89ff4d449a185270a624d242c084ff0a4a4bba27fc5270a624d249a2847306de125c27f880915dd13fe4128325268a11cc1b784970a4a17f494781eb0446106427f8521266116069a893430b021494293853125de4d222c0c5270ffa4d3c2fe853126920c949a2847306de125c2928825251e088c33484190b024cc27f0d33d1fc1242e1df892912154d46292935326a24d2c99e52c590de4b1443853518a4a4d429a9c5250a4e4d469a58fe0a69f1d3c870534da2324bba9a5c81f25dd22f64ea88bca6170cd494052cd8e064b3278ec24f12ef3c744bb497ba61625ea27fc3250e9e149427f8fb6a6931d3c87653478e9e3a4a9a2c74f1ffd4d0e3a78751219d4cf629890e89fc31d1c3a890cc9eff1824111933c9c8b3dfc7228e39034e39da7bfcf7f034606f47cd4f7f9fc206c47bf5341910e22464ea889088f311e484f5089a1061fcc8445119873a446227cc04309f613e42b6862709624cfe4bd89af12614cf60cb933b8046035299cc7e510594cde1b183dca66b01b4024809aa66720841b5873ca6634c5456a4419873a118420c4e359c6a06ec0d281bf1c794cbe1b391169c6b4cbc0e381b31c694cbe72481af1f014cb630385c10cdd4cae3fe8aeea6531ddc37f86ed0e814c9e3468624a31b0e7420c44ffa31a13fa992c70106254c8e0b88266a643075c0b38260a63f0cd48b3531d866a09d418b499d9396267298dc70106294c662ab8780a62f051c08052938d324a4a98ac33906ce4a463809254937326e43b144ff89fe13ec9485313809e07440758128a623008c0ce52e1804a0ad294dc3670e024b82948c43d030a44a448a518d88164a422c0c5210a62149c29287ed0fea191431f8d3121da34b40cf81dd03aa158c2c08f6d1f6e42d4070918d253637e2987d2f90f014a461b39290a61b14bc871518d808613e40a684e123194c2e4d7888aa6134a5c4aa5307844649ca454c887011b2754454408b811a0004045530587a61242981d0d30a6e3bf22c0c4a30b0218fa980c40b08714bfe44a88d5049d16062c9858125d52506275898b13962502455c9c311554bf64e4898a917722ec4e9892a92d3272c4b452fb84ea0ada97cc4a90e06146a97bc7050e061e0297ac24925e722ec4e988cea5e301b406b52ef86ce4a52942c81f2509487e2fe921ea5db01b4023809e91af247446b52eba5ce146a974c3670e814b9e37f86fd0f014b9610c9250a5c711cc12652e18632009406d52df85ba022296ec3ad07b94b6e29490d2a5b346d48668535219146d6295852921a925868da8960a5af084493852d58d820e8c15c52d381c204028e6c5fd2506473433a52d1828e048a967c60903314b3613d8318a4a31a8c92852cb904e19d2964c7690eee202a963c81f0e794b163ca880aa53b014494e52c389521e02960c70125794afe2fe9288a57b0cd48c752bb84ea0c4295cc27505614aae0e692ab0175245e4ea8916a56f0ffc24852b58cfe1892959c3a305254ac61fe8492a55f) (ReplayFast.packedGroup 6 0x52be07081a9137552b626594ab86761b7439d52b38ac612b49598124a95322644a854a7a35a1ceaa52c60d082e066aa51c5372651528616c8088a48f015c923549f91360212a42c537290952760768560a93700a415a5365a6ca0eda095c4cb23f644c2092c12b003a0492a4cc6010c064632a4bd26d2682496aa4ac00d2245524e0b98268a923083406d548f8c161e02a16c1a92859521ea4380aea91b4d04057548b863e45149a0926ca913070c2b689e2a90f224c4448086a90b07fc06454838a8a49e2a40c40505f151fe8979130a8fb224405a543f809a50fa128c06d04a2085c109947ba3d2026aa3cc04d02e250faa3bc35b0e7951d62b684b0a8e7227444880b2a8e30fdc1db546f87ee1e9c1db546d911e02d2a35d12f016951a623187e71061519e35a86ea933f267c46d5465841a079aa31c0d500ea0f72a30c58f09814fa629c93e8a8bf2304282545d89360194270887d126a12c2a2dc171013551662fa8951118a060aa2bc57d0b1a1e02a2ac5e90c4544ae0b7912aa8a716c40a25451913202baa27c4dd23d5513649b892aa897117c8c65449809a163ca065447912202ba403c79f100d51162b18102a8435084a1b544380a20cdc05c54418ab603caa1fc4f1287b01cc04e543b903e19baa1cd1191efd50de07081ad030550d63f48418a86704ec09f802ea86344b4064542f91822284064542d81c2060aa15c2d9071d50a63558afea84f0ccca0e801f017149663619258a84b15b402188bf225224bc4ba855528471c34313470f8ada010c388870f0c4e4cfc2aa542191761552a0fc023013950761999092a83724ac2f78904a8330e8c989541784d649d28a4c5412291505619d9140a82712f4a08c4bb281f1e8c369540d89ea12eaa05c04105260424360856309815026039802ea80f14644e054058b761352a01c5a909a55006189831504d6102c43c88bf030d4ffe4298624a7fb4e4c25953fb82461e9415583f907694fe628380baa7ef05c405153f180a24fc29fac9750c454fce9ab809aa7e30cd405c53ef866602e28bec51f22f94fb61999166a7d7123c13253e980be452a9f3c5190e6d4f9640f93e386a61cf29f0c48f04cd4f7e4c0899aa7bb072c8c053db8e8219cc9ecc6dd27af166c26753d586a203629e9c273005d4f462f781848b0b16143c053cf8b8e09a29e6c48f071d4f2e0e1803b01694f2602b84c0a78f140431253c583964a0a9e1c01f06254f0636686cf0f01167630489c08aab15b425a40e38ace16740718554a77f1e5c35a86d2a77b207c43753bb82ba47a29dcc6dd099d059602a8164a76f013403984f1013d4ec689485ef2762060a9dac8d913cd4ece89485ef030e4ec600a8904a75f17bc9d6c0e1030d4eae02582f101354d9e2419366a75300cc05753a790064b9a9d2c51d00ae165426053a38bea27529d0c05f01914e76193926ca70f14f426a536386764a629aac35d2667151406c532980be4502977c51306254b9629f807924754b2e29f807901b54a0e0758122a4b309c446d5251868244c2905c1ff1376480e00580c8a3ff1a742fe85410ce947a617682f507b9473629f807901a946d602f888f225a450288fc53b223d46be03984a5270d45be4b987fea2c3151494d511f8bfa47a2884c03326a944162a091cca20701b48b04f7f8ede4ca24f1c0a723fd276e055925890f700fc43d49d98f7244224eac03b2405274e198939c9397126c9b149c38a8a4cca4e0c54124a126fe2a292e4937b150496549bb8156482a4dcc7af220522de0d488b6936b1ed48d749978a7645ba370c7af0dc112c624d84b0896b126c25a44af893612ba259c49b0965104e1ca84128b3f1ec42cf49958f62447a3e1c7ab0f851efe3d587be8f831eac3e045a18f62168240ac7ad1029205e3d6881690271eb440944cf893a133a0c4c0ab031106060558180830f02ac0c3418581560612263c49d098d133624e84cc8997127426541838156060a066c0a901990e9e1c983a687570e4c1d540c78152031a067c0a9019d032605480c889931274264494f888a4412057c0a7015d02ce05380b2816b029c05a4581929e16024c8c54525dd261e2a18f7e929f149c8da49298a824a0a489c929122523d649488f491d724a447548cd9252233245cc929117124764e5894e91b3272c46c487d923a21f2462c91d118922c648e88b0914b2474452490993aa242200cc9d50031237e4ea88de92db26444b649639322258a4a2c9911289231e4c888c684e326d41384943936a250a4c0c9db137121de4ed887692e7276c4ec490f93b6243a476c9e311d9246e4c3891a9297270c4a54879938621e249dc9c3127524164e9890490eb274c43a497193a626023b1c9c10ec525764df8762929f26ec3b1494d937a1d8a359c9970d65252e4ca86b28bf725cc2fd494992e217ea2aac95d0aa914164a68504928f252c282490992921412483c94f0a0924164a38504877f24241df48db920e0efa46cc905077d09c646d827090ef2364138401990ee006243ec87d003121e643c801890eb21d400c51318a6602a4898539f809a12f2915c4a32455489e22a9226a3e31edc8f851958f6a465233bc4a30ced45e63da9178a2c71edc8b143018f6e0c0226dc4a509b5134e25284d2a20f129488348298f6a20a2418c7b5106120ae3da882a8ac3))) (q (ReplayFast.packedGroup 6 0x1f6c3329178ac5700bc91f82cd07b91f7e3ee87df0a3558a622a8812ac4f0dac10b80d8ac4b137c2a556238946147428d56218a42076c320561f8936139443d561d8e024e62b0dc4572319586612d8494ac2f01e429f80d6ac2b1f34409561381fa0552b08c18d083112be257849b2c1f1c3448255a78fb620b295ac5e92569542e05481ff0bea569c06451599126224449791592a1612cab06c5fd0a82146a72ace551bb5582e01e9607865a02c2b02c001015d3956846904d09ee4fb48489607006600dcb028e54ac0f137484896072c0a582c813560986a21c042a2936f26aa146c012820d2c11582e03285271cf2425c19680b1111e224449b89550996152c36e874d0e8a19f484f909d21360d4c88ec81f2239581e27b960721215826a1a9274a6ef274c9bb56078b0e019429384dd2c0a409c73c832d0162223c4498891126e22244aa84cb0992021c2a586dd0b36051c3a687450cf6177c84f909d06a61c0439d87390a22215431f560584ea0cc484996038e8a4272b00c337018157fe0de95bb2b8557f62348830a7bf4f7c37055d7839a575a8b2c05122c957ee4ce89690dc21d842cf550b80ca221c49c80870112132c1f7950aabf32224ac15553aaa64602afbc065291a00e424d88871272255404384c90a96052c3428243015e278c4498967125e1e4425955f58432099aaf9c1cf26fd57c63018640abdf146432055ed80ea45c2af5c7bf239e11eaaf4c69b2875579e02781dd0181535e01a94d68b0b165c2c255e58c12578e0e89180abc3577c90a95c2abbf00ccaeec1bd015d576eae0854aabb305cc0af83dcabaf0844130543b8a8250eaaead4311109460e0e5918290f321e444955d38a86086406a55d184220992ae7c9550a9557362478390ab9750c44a955c9914a256aae3c953225a4e82ae2c1ed0191570e345854aab8322344ad55bf903e19caadec065291b00cca4655bba42a02baa4ed49d25cd56e689280b0ab6f17bc484545981c25162adad35506ba48bc24482ef070d56ce01d80b0ab6314dc0fb80cca5d7129497555afa25a561aad6c023014156ae3048232ab5324b425855a7914a2542902d20509654fee02993faaaff1e94abf55a581d20f72ad1c16d024556860068088a28b138401c9144ab3f1f848c6559d828e049aacdd14f051d566601781110571565e16c838aab230cccac85595a6fa089e11380d4ab27008c093559186a202f406b850d004a0c4a8a2d1450d964ff2ac7c6b50f0155163039544920f26ac483558d808a1b2c25a558b8e1a2422ac4c2752961561e0358533019156162d684d4ab0700e425880870ac64b42ac0c67b0bc94a4e2fe81dd25254fee075931327f648b2abfc2ab076954ee2c7953aa4f349e423292f0aafb19742cd84d4a5d714f49755571aae212c2abdc53f00e6135c88184d4aaf301cc25284f3132d55de0239534a29714e48a555758a42075405d55738ada51d4ab8d33f28a955be3f9868d0c5155b61f387beaad71aec26d55698b521bac26d5567926224d4456888d2ac7558c0815555808601942709554aacb1914320879f0fba1e02ab1c00b010d55862fe85a90d32136c399866eaabf158c258555d81c2545a231c7e708c620aa4aec98f12b9556e26e8996aab307ac9d0555780be010caaad4d7272651d2aa9c461033551d60219474aaa301f437584d2aa9f07dc34094f4aa9b1bf4a2b554b8d820a42282d15b0a095526a2a94eb2a8f22944bf55458e0a146aaa1c05f29d9550601a805f29ae221c44288bd225a53b2a9fc1ed274154f62c3953b89de12eaa9cc51f253954de19980c081f303e41485535866602f2a99c6990c7d05a610e822123d20f740b49334aa6301b489f552f82ea05841ee552d8f3a1b4aa95c53512094df606a937d01ad54a61fc83b6aa4f01b49d555258d32190299bc35f266d08a6113822907b94df6232937caa47012c0369136a8ab1a04a2a552183a6547e075819aaa3b221c44893a8aa370374009812907460a4214ec29d005d54664898762aa2f07bca8ac5f50305544e352863ea6eb4dd443a548d836a5234a6b52af82da4abaa88c5ad07b9133626584cd0a5e167aa87c07500ee0f72a86c0590a16183430593c109814b6611092d88bef17dc2fc89638aea258c4ae550b858246644dc49678a9a167c2ba91d712cd54269d286cd0b263f8428e84a30b16150c34c851b0c7e1f749e080ed29c9541e485896f0b3e26542f58622a5e74bcc1255505a7824e7aa81c5ef03da50bc0c1550182d24d5aa7fc025056d53f648188e505cd53ee9739148a9f305b40ad83dca9ef01541da54f5a9d6092ca79c8d51141466e024919aa507074c94154f180960272a77c07d07b953ae29b94eaa9db07b4904d209019153ae0fb80c8a9d303ac02494e78b1605ac09154e58b4a1582a71c06b0a6607b40d194e1819244bc05754df86722b6aa6ed3b90e754e4613a9390a9b7017c04354d9a96a02baa6bc14d010d53563809148a9a747f42aa54d1915a2252a67c27b0d7d27560ff89d4a99b52cc89854cb87fa0be2a64c34d0625531e29b81ff019953160758121052a00baa61c1210f4e048aa60c7e1083152fe10c854324f152f62a28369245e49e2a5dc06d2477151491d54b98b160492a5bc171275552d68fe84b2a967227444880b0a963048409187a70769) (q (ReplayFast.packedGroup 6 0x135c2d686e722e221cc43787c710420f7292ec22301a944e64bc892f2ab651d2514c40b2536411a001c00309be40cc2728dbf02d6012426e943c895f12bc7e845f78a1617da001c0030c67149c819852b208e14a4822850b0e9a41242fbc69f0c6512be29390330a5a3b5403c852b208e14a4822850b0a0e26fc92e90490ea64072001c003208a59340cf84af12aa224494b96351cba14840e89041204e3e3489c87fd0bde1892257c003208a59340cf80f50936330c65f967f208214840e98e5d204e3e3405389e32c6a0cbc44c887b0f221b0c38385f712a1000e00190410a42174472e81d91fa2592c34295ce8007142c6618cbf2cfe44e42f4895512a6255c4489297225a2224b458fd12d1a28a40018e5d007e02c4b1b8f8d2302594c1068dbf06e23b52001c8912d1a28a44969297009e000c310856302ce048c075963f1f19000e30f84b1000612ba514d2970956126c31284990fe641243558b811452562ab46c19f03ae58d472e568bacae5986b308624a20717a434596570a0e33042b695730c46137427284df12ea25fc6df903312e22264039967709aa135c72e859b008e197488181f71da95936b26910589ca137c88256838bd214a44845657837e409ab26c5d1208259fc4aa9297227212ac24d84990e223f44b268f8d015617bc0d389090c4a1fcc38690490d3e2e02b26c5d120821c447e8967f12aa24b4a3a8f3b12a644b4285930723023b540f593a12cae36fc035937faaf240ca388d67f12a644b489c871103d6086476a80c900d6017c882d0332af236fa2e8d03b0ba219263a690488ba340ec28585d10a5214ac2939045208e40cc34d86338b5250ea2e8c51d205a40ec31984dd09ca36fc35285d08c67147481685211cba00fc24c903b0c9218cc813832f016222443a8874526fe255480e90472c9a5a0c6df9105208a1a147e89689891e05c413451058a42397428e902d007e409c19780b1111e44b440186330a1a141c882881f03d61cf419d835d019a3b52324c51d093219225eec5b909a9192681d8745208e1d348248751203a147481685211cba00fc28685072d1202c438a871717ba0d4c324873d103e4112b44c893112224bc4aa84b10a96158cb43c67b0c854dfe81d874d20921d4480e851d205a148472e803f0a163314660832f038206ec0d780b11e763f447c6888f0d524dfc8c09653225a3b540f58dbf0a5a4e82b26d03b0e9a412428e902d09ca126c2908e5d2c6a278c2b186431002200c5568aa70a8e147481685211cba00fc81d84e5112624bc2598707111e44b444c8745208e1d348248751203a126c053915912a240ccb26833b06ba4ca476a564d8a1a142c2838cc519821cec39e84d10dc6207c3c090450ac217d40788f8c8ba3148472e851d205a409c81d964d0ba240cc26f8aa6ad0b01ac26545d18a423974813964d0a3a40b401f832f016222444aa8499207614240398997208a14a4b4186850d063f4482481710ba2190c2f2886304d118e63a3901c8ba340ec28e902d0932148472e803f204e0cbc058889112aa14a4b4186390a921742b41c54b17021c4c2568b850c722dba2e8c5290a961d443a68685203a41247e8848f10e6174413446498a521374b2589550a961d3433d868520923f4432487510c8640742e69681891e21ca324c0a70936067c0e796351f1a409c44c85f5065e2544383887a8c87190c2858648ac9700fcb25567fa272152aaa0c1a12a8159f60d1967b864e02cab27c891225a593c05756798fc25842b3bc03f2bb959d604e809f058e44eab39c09d013e0b1ca975671803a02eab37c40305f959b603584c8acd718241088670acd30134278957aaccf4ebc08484230c4d59963fe8626a86f17bca1b5663a67e189ab30c7fd204d597e462897eacbb12c499f8622acb7058c0248483091252c49ab80e928f50dc6019805f2652032492d808708a604bc1b89659857e4422b2bc0c929d607ac9399044acab137cae15653833e03ac0249027038e539c8205651912e228c058964f80020322b26c19f038206bc79d94e91f191c46286850b0a0e1c4482096230a4240b481d8e5d0a9600fc4aa964b9122590eb1780b08e23142cb21902d0a3e40ec72e854b014e25544a98891252e592479d93dd1f1a17bc0d880af0166189400487111209592601d81c3015d590e28596431f1a4f7479d9475125e255cb245643ac862554b24c54b2075591e3868624ac8717bc055849b0a164a5c48486f5208e270482487f30c4a58fe0d99026a2731a24824868b1fa219f4822867b0936142cb218f8d015617bc89c8dbf2af252fc0b890331daa01acb1f81eb0192227444f890912761324265859b0e3e50ec823563f93824f84823874b203944e6055850b0a0e00e4b1f913912723b5410c86710b3616a4819964580ca1322b21c68920921a2c7e8867d208a08442ce96418e8a411a89cc05f015200e46618cbf2c7e221c44e80870112450406483ef057e0dd40fc81fd227158fe2f7849b2c7b24b4484963b8e0e12cab1cd21d096158de0d89635807e02bab19c49b007e15b40e180af111e224c44a8905125e456ca1184b4aa8705340d080e10206229c89691292a850c2e00d80230c06075428d819b06160302b18c09d013e04d48f453f9808e4fe4978562f865e409ab16c751203945e63c387bc8ccb) (ReplayFast.packedGroup 6 0x3c8cb52958b1d555a9601f80b5111e44a44dd8eb4ad43180c2f3803b2d4202d4447912d1d8244c47d556a1807602d44ea889711f24a6e1be8ee6812717fc2fe85151fc20f3c91f85b301261772315c62b25354d363018601001218bc88c961b10dd0a861b380d7004a4d3493a400980120a82b4ec7c707b9495e4608895016918ae28c851106131edc3da87408543180c130943505420c242fe860304c2488428c8317062a09d413c862a8543180c1309435054204fc401864324ae1e6443942a18bfa180c1308309286a488400f82a124ea0d84315c35305f10c2613086030bfa145431596a12d3a1184184943304695a8e09d802ead3b5a8431582612d3a04fe30185fd0a2a5a4c11a83db027e04ec94d8303005d495e30185fd0a161454243848f017608d409f813b24ae00bab50c2610c0617f428c9435062e0c541cf827b06ca08d41ed969e8c57180c1308519003e18aca1a8316ad331b2c72e462bad3218ac13085fd0c06007cb4b823507b60f3c28c943524ea1cd4a67969f9fc25a7640185890c855a6615696988c5717f41308603003e5a5c11a83db079e1464288862b15ee3f8435a8736ad331264134848f22fe0ce257bc8030f46190a315c2610bfa180c00f9697046a050428c85110e7a0d4c57b862b2d31031e02f80c6ad3738fcae780e11c5d5a6613488630bbd2bde28c85110e7a0cec2fe86030c8621a42e680a30b0e162c57b95a52c952bde57b871315e95a5e232846124e91d7e90687ad08aa58a43af8902ac2b1f34b0a87ff12e62792b4ac5891fc15a4e1ea846525351b6e1b982bf0db55a4629680ccad1f01ac29980cea20f1b8c8834ef3a15e07fc7795641808612c2ad2d5a501c25902b25cd8f1eb613947b4556d9f1e592c0708f409cc71e2cab64e37921a275a708ce371c2238940708e62ab9f38bc71f8e791c36573c74c568d807e481c258568b9f4e3a047af90c913aa3bdab3fc5190a2259863db87b50e6d371e035805f1b8d595e02f8088aca706bc05956098c0617f4674cce9192a316c69f960918f521ee24d887a9cc739b471295cf1cc5593628a83cf00fe48fab25d0572b163b72b20d62f0ea23b9c83b904d2b9e3d22b1fc5190a22217439b562fa1223c0c7b490e32c130384ae7c1ab2b1556967cb87511f65562ea639431a24e26ea94dd275259a0e7c7f052458e6a21a24dfc055024a048c1cd95a4930b4d5c05044d1803a006c0a244af8b6613442f240098c02180c28585150a220d9cb048009286a4a6493a801f24dd0026131961b2535000e001902d0a3a410481d80091fa21a2ca188985208a1434283874d0e8a1d449229048801340ecb208003205a1474820903b2b1619f482286892092151c28f8e5d00123cecb24888f0a1627044df84af1da9562eac58003205a1474820903b0bd217bc8228f8d0e9a1d1410890490b3a411aac5d431000640b428e90410a3e39740048f3b2c9228ae44a915b2cc1002600490268ba31bd4295890480131744001902d0a3a41040048f8d0bde50c428f8e5d2076142c19787fd016622548ad86250d1219f48249045138259022e8c003205a147482080091f1a17bca18851f1cba029c81d850b03d61744813832f0ffa02cc4478895225a44a49d8915b03061bd4312800b208e1a2433e80c9209241144df8ed48ba314b42948ed504324112004d4310012000c816851f1cba029c28e90412076142c0e5962f230202cc10885d1111e2254822915b0bd219f43128a2b287b1c244825431800640b428f8e5d0a3a4104285819f0386595c0d88f3b1fa23e34b29962f230236fc0f585d1041a00cc76a80b127cb017ca18888ea20b137436084be80130024882869f2091491682393e5203944163a6903a80134114001902d0a3e397428e90410012067c0e1965703623cec7e892451f190026001902d0a3a41042f4903b0a5219ec28f8e5d001218944c287f31fa21aac8244985800640b428e90410bd240ec28f8e5d0a5200243129105111e029c44889550e12241424e9033001e1d4480e8745208e44b4a1e89850a1a141cae184dd29d63b541ae80790e7a445c26a880f03d6166c331543d912a441638b80b28013029c4ba897f113202bc05980090e162412001c00320751c460f586708c6701e44cb45d1841a084476a8537208912be894912d03d608440648f8d001606c42f78182800718cc7e884af0ba241040019045220a1c42001c0031e761744820943d038a409aa1ec0031e761744820856d0bd219f45148e5d0c663f443118979125e51d426e84e509be36fc819807302e2440e023809c9453070cb24863da2ba188a2e8c4af0c663f440018f3b0936141c29085d1039e39740cf8f8d014e58d4070888f225218f482285f5295e2414a1681871daa1bd40f58a288c7b174431a874d0c7912be25786338c6619ec34586850d1e4104822863da092174431e850d0a16141c6628cc10e8a1d44823901d1252207ca1d814110de1cf41ab91708c67000c79d8633287a410488190332ab7595426f913992aa24b4a3a51038c66000c79d943d2082440c8229657227201e40398ed51b7e1394aab513980063cec2b68509204e1ff489c8628a87b18cc0018f3b0a0e331466085210ba218d431e8e5d246222444aa854b2c4a1374272874d0e8a1d448198dbf2092411c80e807309aa)))) (q (q (ReplayFast.packedGroup 6 0xbd4176922f01a55bde107825eadeb1484b79c1d526915bc6077820b032d5bbe1fb83b2addb06fc97156eb8c124a162a09284add306c40c156e7a2ba02cab72c2f1072157de29395f6adc7013425f56d583ea4e82ac8c54500f21b8c26b54ad8a665b529e1c06b225a24dca569140a5df0d449e180bd0036007c97780d6a7870d44283850d27865642b70c5ef034e060aa06c0470a3e5032b6fc1bf0d0217a484556dd837602d2b6dc03909ca12c2b6cc06d2ce74bc493cd2792ce55b5e01f84b0aafb17a44b8912d0d0253ac0fb805d2af95b5649b912d00d659b4064859b0e215b4e1ac83552bb248bc13356d180ca132ab67c32701615b3606a826700ea01dc92156cbabb2099aa28c62528a225fab64c4a509de265a8f9c2b505720b2c8f9463da40202ba2bcc63d016515ce2bc87590ae5584e1f29612ad8f04cc4ca56c5ad2e08caa77c07b29dd53de09280eb0f360feca7b8122ad87147c25d55f183aa57c2b60c7a9111d5aa619a96a8ad7f148494e56bd8bfa14ec33756bb89ca017c296888f112644b4444914101920224666812f08a60afcb5cc3ef23515ade0d787a8ad6b014c26056b380be14b4aedd5db010d5ac60b585e493b327642ed56af80ca1384043406380c6240ab56c029003e049ab55c2e50f8347243e056a984ea0ae297dd2fb0671485e90b80aead4f1c049c5c4a527155a961d28b0a9137017c29693a111363332b50c1a32c695a6e03c853f09a95a4e1ff8494ad1713bc25c568189ca152ab26c3a5154153fe00d94fea38b47141d5563f8a3a1302b17c055024e00a415b560f8a6659b2b04c52d0a95573e0ff93a0ab4b0704057556d80a2536619a80bca98f0ca405a547d8a3a12e29a6caa7155212b4557529b8a42076c05f52578f121efa911ced50d963bd256ccad90a922b5a674c2730a2a012c038802e8c5f4f04315c0590981101e02f95d5011108c61cd83a10461024e070803b24ae061a004c0090126200c315862f080e0992315c6030bfa50d4b49862b06ce33a2203c093080e002428c8511091a2164b3f873d02be0a82688cd25124b137c68848f391e62492905c5b309ee176a674c135046918b601c93fd1999024e203809300121804301850b19d218b4911929b269a02ec00f920b24e94d360498872a447002404996810c06180494d8873080e4a64905c3612cfe057c92151779dfa07fc7d54edb91ea268a708d1190e8133a604980090c8609644394cd3a6ae00ba203c00902e2101c3b6839d0c560d4c1cf8519062e142c67484ef2a7a42546694ce9880e1db41ce862b06ce0d4c1cf8519062e0f34b26805919a7014c19c44078eda1dfc3688406999b139401c8086990b00fc05844078eda0e743158353079a0024203817122ed31462969140880f0e743b6862b06ce0cec1cd86030bfa101c97d805519d12e6602f92232281101e2fe83cf0c060f2c3b6839d0c560d9c11a8353001205c42038b9917e330242728cfa973317f43018009073e14641ce83170eda18ac1a9836702e20cec28a8b9900ba48fc19c804f19d12e66004839d0eda18ac1a985fd079e180c1e58367046a0cec0a38b990ea2101a5cccbf118a2334c6428b99010e226ca6340938012059c0494b99807200dc659440797fa33c462b8d1d191a32dc66682df03fe1b2c5cc40938f661f1400484070c061464288815f01263f8415092cd0bff446439e42a186c20d941ee40938f8a0e742fe86030c560d9c19d8ce88013024c30186010012076c31785ff06de384400485ff0a22180c0ec82a10bfa0cec3a8962f1f65384694c87c5253517fe04987c50bfd1ea6894912d0a6e482a2ffd34d01261db43b285110a32180c300800903b2076c150862f0c5a067c2fe85e70f525a0494d83a325320cec1b288731c2211ac24680a7076609d42c983172ada0c6c14f82a9093658d49f98897111e246c896947d0bfe3b6c7728d75088214a4b07961e8bff14b49948dcd0bfe3652a3ecee120d217fc7c8534d8bfa180c2888601001207640ed82a10c5e024c3cb96811e921e5cb40929b25320cecad2529ba232586c4364093801218b41568092a20f453c14945ffa98e562c44e800528f90ab63dc87b30bbd04fe01f94d88127144428c86030c0200240ed82a1269a5a8418b862b06a60ce404982ad027e099c151836506c218b42ff85fd220e4f049b5850b2a7a5932883c48d0a2a1444368877f0d6a490cb1f93f3220e01ec26d9245827a00ba883c4f713b2178a049d34d0c560d4c00481db0a325a8418b8339063618bc0ec929b0676144430182a1033e024c88382b700624914a6786e30c0617f4b4d86030bfa179c05a888f225a573c898968b0a5a4ca40668d9903fe37aaae7cee70ea23c0a922c33b03b258247f0510786a60d8428c91071fc20f0417f510786a60d84a6792292489024e9a6862b06a600240ed85192d420c5c19c862f03b24a6c88380932b9d5a861cf827b1fc1573e13a804b056d4a6e8e383b707f621ca883c04b0bfe180c28a851100e646bc91f80f3027a441c7f0409385e60b6428885150a161464301800903b2076c150804b269a09d418b831b0c5a1304315836506a60cec317819f0bfa024c3bf94cf26ae1cd4017886f01ba11acae785fd2d423dcc01d80b5112e23e494d888f225a225c47c837d22624182b50c6032d42) (q (ReplayFast.packedGroup 6 0x1b491f957b2fae136c3db86d52d45602626f8ff2b00f265c7015805837a5152c01c5312c896006bea9778afff36346cd955d1be55ff629497fb8bea2412bfcc2d901155fde26e8df509c218cc8655527829a535c005810082eb549c0ba9594afeb17bc2f48fb0ab2b150c0369594afe717d40f78184afe3189431484fb095a152abf7c3a1073a066abf6c6850d1e43ca0c0c187030217d410457eb8d56098a92ec54324b95fa605a891908715f9e179809aa91f1834a47544b862e512c18957e589ba265abf1c54304320362bf0c07701ad5f7e2a180daafbb03ac0ce57db8f4a0ed2becc7670eee1b5aa31d22f28c55f5e3dc814107b90bf61c5838d07fa0bf2bdcc4e52bc15a8e03691e9012e5a8abadc4b3243a5e6aacdc0452b351b6e1f486daaa1714dca8554ed834253b2a2ec03928b9540e0d39502a843010ca1054c580aa53129d9c0ab27654ec605593b0add306c4b74430b8a420c2ab2ac5272ca918b6272862c93ab17d44ea40938352024a9fdd3fb161155a629d9568aac314ecab054258a025092387c5010e1d038e24e80e2872700d41c9574b865e5ee2b36c5332cd95bee0d396faae731a8cb9c56dd90865d6aad2c0432b495b0e01996dcaa8700d4aa15653865e594a004c6a9001158661fa9618a8a701eca295489893652224a5c4a112951ace25086b284e30e5c1384877872e21da2aac0430aa91cfe22d873ead0b14ccb4256b588a25d2ab13c5452c4d539630294e4a5271484949553b80ae54ea2cec2110b394ebe0d693aeabcf1484af354cf80a65b0a584c51f2d692c1e38194ce95e31e849124847960e2bc44238b08a6cb4d9415957d5a43a12caa74c1d329d15f4e2f4865cafa31cb433057cf8e521982be6c7a50da15f2e18d9092af930d4c1c64997894a265ab7bc0492552058c0e593bb26ce5bdabe3c04902c64f1243cc399072e00fc43c963488cf119c39b575180965d42885c6b522155f1634e8640af8713cc8cd54d3807e534cb2457c18936278abdfc51f22c948b6029922c87270e641c9814d020149ee0e9927aaf7b13c49cf57bb80b254f2bdcc3950726071c3fe843eaf6f01946665139a272570abdac52709c65b42a99c5fd2a6555ce0dc9572a7775ed404e93bb013d5ed6038806f22565ece8f480a2af6317a451452a980924aa289bc04b226d4f5e36e93d70ce15ebe19c8312af5b47f49e557abaa5e0282a73c16b29cd47ae03691eaa7f31c1c482527980da011c05d93f90a0e49e2bd4c53b0a355e9e26f9156af4b011c9f757a3832e144406a57a1a25e573a9afc05f26bd5e7e0438453057e04bc884579d821e00babcdc5290cfa152abbcc5292ef14b769e992dcaf33017ca7557978bd218923ffc88313ae1ffa961c4a725855e5629095e703ba013c07586032626048c32387a107f20cd41da555d83425572ab1c1d1246b03acac148b18d16139401c856d029a06e491a888d1162558abc9c1d1260d5e4603294d6ae4b5c94898578f810a5e36006828eaf1701e4b6455978676565aa0ac52d28295e2624e85e90a5e2412bc3c6c10971518602b9460a30718248c157858dba5b42bc1c603039e4e32bc0c5e90c4d5dfe29b957caefb013427884baaa7b1474a9e55c78a5a571cae155f1925624d4896888d22820dd404454358a4257c20c9c1932869566eacd84b2aef751d40aa57798d0a152ab36c4e12cd95dde02985872d855bfe0fb85370d0217a4b7f57758b521772bb9c52d2b855dc629b80c8a82b5054189552b8bd254aabb7c06d26dd53d60fb94f49eff3dfc8c6473f84aa5a4a39cc73f0a261ce2bb6c0eb03294f4e252807d27a55dae2d58670ac3b0d4cb0e4e458fa21ffa71ace351c895da632996c6823b1e9c08e9528aecf0b0c39391f8aecb1e1cbb1c3f10f7d5d861f887c2ae931144ba4575f828208d2baec13102a9103e486840eaeb71e143df575987ea5d5e3d083b4aeab045c0ef5753826a08aaba8c2f105691f363e68814a8f7085410d947aae9f14b49f2d3e527515d369068812ac0f00fcb0391fd2b1944868908290add317bcb74920101655d2e3ea8814aa3b00cc02f951d01115d263ea865510295d0eba1818280cf019c03488d8ae8f0fec1db574587f61e6c1da53c38a664f0a48cc91911295d0e27d80c8823f1e9c08f91c6ae83239c1724947925e251ab9fca0b005d4aae10681cd255602ec011850701a95cf60028182ae7706ec12451f7809247dab9cc823043619d2b9bc7970f915bfeb7f865cae6b22944c4573385960be2b98c40307b9539e02495ad29cd5cbe0de80b281830754060572d86364a02b90c8032e41018e072812f030501860308062ae5701e401757298b5a1b9c1ee572783a245cab92c33b2581573e29b95cea57f129495f57238f024b9c254960ca26b06e489a572190021e02b8fc53f00f2473426a81eb0b361972946c54304324a32b8ec3f90765500e29d9402ae3716a4b5e5719882a0c42b8bc40b26394c269848624ae2b0ccc54e56b9a6520afc02f80c90066021c09784532d715c4e28b802eae230d4406952ef86664bba319c4a50c655c3e03381f101915756aea8086ae1b07acb85c14704c54b8600d92e0ae13009436a84d6ae0f14c4b68570580964e42b81c07309ad5c0635a86e8adff262445280c8adfb0e9457156fb8bde07b40c256f980da) (ReplayFast.packedGroup 6 0x1fcc1048695119a264a58ac3a521212c460db8102961f37d4acd85432b4247cc7c482230c125e4c79b814d2ace40dc34c81d5286a19c42db85bb16222c5411d8b0ea3e756846fa84ab2ada629cbc98faf23e6014401c8fa700ca5aa449989351236223404482d921220c9423987fd037e11041d19286ad533e9c028803909664244360832508e61ff40df9871110e245c22083a32d5161c6032803930e1629e6fa956d21ba559c7b455a19bea5684acd903aab4337d425595a1314e24cc495891b23e617bc0d380ab0936424415d832508e61ff4482843d2e2f1bccb8b58a7895647cc01c90910ffa11cc19284b30d82069c028874726160cd413a9249219a0ae416c8065074602242208917110d56866fa95a121b9625637a8531120961c6c4a8088ae470cd415c55a1ab364a4cab697231e6d566e01c91570d960c8416f89352b362234ad05723829a5c8c49a888d01160b7c81d5723a2ae40ea8f9c54323e5559e01c814d28ea15b40dc9566aac3021c044814705b258baa26c57f314d4f9e708927497f301545fc51999d1e3d36c4589251e9a60b283ac74520f13d363a88f4d30b941963a290729fab1d146e84f4d8ea23f743a898331e9a4c2c01c9871300241da4dcc9b90582054c8cc4f4db0661d449858f4d1faa3f727efc33b0e713f5603c84ab2ac261c424c98410d3e41c43458afe9e9b15147a68fd51f92149c8ab892b125e24dc4ab96452da2166c36e85272d021d3433d8fdf103e4f9a7a6c74d1e9a41d42cd944d0a4e616c832544dae46570c80c905f22ae5134b225075a0ea5e162939062a0eb1d342a297232b865a0480c905f20ea19ec8ab881f287624ac28c89372f0a1cdab91c955125a455c80e4f4d8e9a14849498f4d0d3217f4a1d85a50f72207c2dc8cd52043200440197229e9b40848328f4d0d9601940a6862ca7cf4f9ca1d58af8b4a1e022dcc63f0b7221a2c56c299005d62ae37384dab15303ac11758a781da5392c52c1dd0c81628e3d88662aac31484ab046bfa53a4cdc28692bc84ef09dc35f58a18b3660f2ab0c4a52ac1627e2b1962eb13b1694a1d589b900618fac40c0ab3101626633e8dacb12f102c21e51f380f247cc2d484dab12b0b64924c051066a4922ab0d5612c19624e07b8874aa3f0744a8f589181565ff2c47c981133626e2acec24b01ba5672c46c80b10d5622ec3a906b30ea621ac44c7471ff9621ea5d9276b10b203c3a05883805203740c458818bde1742c3fd4751e4951660559458b0fb1b2cacd587b8d963f42c3cc67d251561de077802eb0eb1d44c39d4bb30b961c6365901cb0df1a2c837586d8d1643bac35c8ab020161a640f869f10e1619e1cd839f0eda1dfc36882b6b0cb0bcc17583dcb0c704d41ee414582b203a40a2586181ae143c2898543005e0c64069819182760642c2fc7032f99487690e9156b0bb1d1483d58418e9a41f296ec04b05e6610293cc36b25952fe60e9927b01d604a410e822125b9249693c892530362fe460084e11a112fe627284df17f1606e29f981a924b49e469287b90f6e137403684d91249616e40f8990b0b3615427098578e8e433299dc54304464cec0ce58558e8e37da93bc74721d1062693b8188b09717bcc25585189be3a1293cd2791a4212ac26f8bf130a2343ac29c6cb1419614603684a5247e011c6204977849e25dc31454178816505aa8dc8bd11be546ca8b578f829a557446188bf11c62224bc7584f8a42077494e401192ea25e4a9588ab0022040ac26c52103aa4a72c25c1a70c4560bec1786a51002200c8f29434b093162cbca5847826a03bc40640c18a4203029fac5e90d0206e42b693f4aadb1484ab6584583aa610e3018646b0830eb4158583f93561c6ac1ec1ef0bea1972a2fc0ab0bea517caae5839837260e2c1dc0eb03a2048ac1cc56d28a960de3018198b05f14840ea86458d4a1912bfdc0ab2ff55f7630497dcace7559428d527989ba59cc283850f0a7e150cc178e8f3056011c976927900da027405e8403066a59d417c80d307ae0f4413c822f031600bac17c4ab30531d448fa567389ba12acc14807909ae60bcb398e8f23e60bec255849920d637d481d86cb05be2b3a8f9c33500a209d494091f30d6a442cc1ac6d10f4a0ac2b39d82f09ba59cc747582f89ba1394c1798338ea2373ac18c1eb259560beb39982d8ea239ba0c8c461032208bac14c4dd30523a3cb39982ba19613846fa582989ba139426f8ded1d0a59ce03680472ce55a560df86812dbe25dc97146458c8a5a54321582783760932a90c6032a4160963468f8188ee093278cc06d009648fa45bc35901b2116c1c642af916e0abc0da81c31f010abe45b8f191e410a76157829ca9370074a4d54a180ba52849704bb397661ca45df58238376071c7fb582183d25f740f2422780ea089ac0fc5ef03621892988c2232622445ac0ec4a509ee28129bec07726f9606e3db87b900f2136ac0ccfe5038e4012c0bc1af0382360ac0ac0b523fa12c2c08c1713021604e1ac821701a5604604b80a2b01f17bc2f48d9eb01b51d445d9436b01741042b68f3aa66b058c99a57adaf5a51d2b51c6690cda177a806c67d0d124032abdd00303863cb2930c7b709b5025eb0b8359239a14fcbb7806d05ea55ec04b84d709aa49840a0911aaaf70bd4b0b835906aa473429f84a52ede))) (q (ReplayFast.packedGroup 6 0x2ac030907f044e08dc0619091251e17bc0d987fd04ea4fc419a81d7017a559c45d850d0086018cc0696ed09f20c5ca2586550e1e51a43f08bc2a51f49bc86e48fb830e1514947418780c2089c10681871f22083447d89478e8e3ed247dc20d191a323c10982170a8a0da4aec874f1f6e0d9c380923b0d56490cb0b802504d20c64a1c961089f3126ca3a81c509f2251a0c3c1eb20fe089c0c3801b009e23ecc068f4324764bd247dd07f030e013c028803100c208640f5822725a6413c47d86a7262d413e24d904ea62f4a6c18d81db0e8e439481e85f521224b8c7b54bfd9256557a0c3c061043207ac83f8227093649bc0c38189301a2ff498b904fa0d2405c8368535209d4c5e2f781eb301a083497a917502ce075c28385090a1a02e484881b30ffa4c5c0688303005e03740c188bf125e455c9f3c74720794c5e97880d7004600943a3812129620c646fb903d07ee106416f87e1166d2ff6b9188bba5ea3d0a0c4c8fb20cd061e030907f044e0d9c5fe8039030e17bc0f5980d06d2151410b80d70046009498b959b261657640c481d7024604842b193e7117612c20c4cf4303123cdaacdc7b70f6a31cc3a0850d22e94c5e1cd8c6f02ce441e0eb812097fb061c0f5980d06ce17bc1b485450426085c97880d717fa30046c680232bb2075c091812102ca158c9f38dbd2b1a22ee1349091126219ec0d987fd2515061e1b4926f042e419c68d8d172bb252ec6f88367007249bc68b83691a36086486d85450426085c06b8023030e3d940eb8123024202e40b2856307460c6c81b84b10d960b7c88341878a8a035c012926f0bea03849859275206e42442059157035622ec0c352e381c206ac1d2818325c622fc0a3986aa4c7150c10c80da8313455c19082df30fa24ac0099129031141fe747822780c260b411384dd09ca1d4483f80471b9d41fe8f58dcea0eb55c4b2f94369b87011c8f5422780c260b41138dc2a09f02ac2fa86f524c5089eacd8751044e006c028804f2b42574c83a904f0cfa1d147cc901f1e965aa48ab504f807241fc28086f51f3241cc80f8f4b25361a9c0ed915701c20c6c498904f115a0e940d5931725c541fe83a85290e8a41fab1dc5632db541fe24d8f99203e5fec4959156844f1d44acd8039255649bc113852920fe1d14b1d572383ae4fc2b1dc5e90cfa14a424d8f99209e02ac3fe81b30c4a25d44bc8905125e58ea83fc49b20e63e4c37a97fb1256455c25990190d824fc419a82752492075c05e82b907ee14341db8cdf8ece512a113c7512b361d141134cdb83ae02e2113ccdb19be41e42a182192ba6089cbf18077266e05cc956874d20fd5bb6a3a96a9a67e55c2b43c59b03d65f4aad0c01b003a08340e697a2ab374b4c91d8079004a4aac1b496270a8a0d9c7bf55718bde15b40d68622a55b1aac95652df875a04926e1c061305a1d44c2e854529764b7c6e58dc30036013c06a8d8703d60834c068d949b8752ec9558d950bde4c2c1b38db52fc6370c8ab8dcd0ffa06ccc3c8930aacf02f428392ab04321a84ae98025017a142c2868675062e1f9ca254f7fa4ea44647bf54198f721ed433953e786d2589c2a2839b07ea518a971c1ab01c2098413481eb08d6060c46188bf123622ac22081090fda158c32152dfa4de4b4e00d923aa5a30d9cbf15263928e455a8f9c96f11725dea8ccc36704ea4f9a8cac1d90245346610c8d18a2db1ff40d98624a2a30d9c10681cf2702036a7a6d11925311cd626d87350ce5346640f85a90ce5345642c9194961f083405249938a22141c08e8af10c7d25f608e83b70f42190a0b7c04b02de5f9a4b1d7d7124b1ecc2f1488baeae0492030c92531163d3403091988d7f00e40a683a5036e264c8a8440d834a05341d292d280c301848354209896645b438d406180c23fea0f9c6f52a55054e23a8ffe80c337d410480392b3601840f9903921220c942398153206e5b7c0df87fd2d2a25f4ab881ef1236158c7c494190881054e8488473009e162c0ee98491f12054c443888b117a235458741f380c2013c07a8df5041200e484891f3110e4a5c45e892d096212cc2b186c70d86613c0f996df1a36346468a8d17081a3ebc07581d12626048c1d6815b0d7d10360d295172fe610340738962961f07bc0d28b0f2a2d47ce6fa820900c242442398325009e00e4c2781f323e6498c0a392d12dbe06fc3fe957112fa25e42b1891b125e110425983a30d825ab4b9152d19f5e4a1e0e893f0a4c711cc043805d00ca3c747d790c701d612949314f1d8d025b7c0df8f1ca3e742440f79695261623ee3a390de83e74c2c3a390e482a711cc0f785f5034a4b440a3812502460e8c06e8183118644a448d88cf08824b8c3f6968680c337d4104959b2076424494391f300c2221c94b96df21b901868f98473064a566c01c956718da31c47b286812dbe06fc3fe897d12fe55c448d88d70ad6110421e96ed049e113c0f98153075623ec03092df1205559e8f9957321b94a1e871928726164bd63a38f6aa5a307bc04382490016234445e9516a50f01448488473029a06dc46695751f6547ce86d95671ecd2c3e12480dd25a1264e0098100919b07bc97a955c84132c3c6fa82092b363f2a104cb0f0e8e4c2c7fe4063a8ea24c48ad88ad125644a42b681ad01c217bcc0693af0206188c3138063089e) (q (ReplayFast.packedGroup 6 0x352e24795172b3a352c1968dbf09ca4bd26a5d59d2a2e0dbcad0959b007e272c6a555a1807e02c4449892f0956568426e84e509be2fc46068dbf1bda5634355853d0ac60d4c380873b0e7a1b9c41095d90bba17942d6969cab4300fc0588891111e14b41b7849b139621ec9938cc3197e36fc00185e701965a9c819559daa2e567419795a109ca376aad0c32f091e4bd46ed559daa2e587413e803f06de352cacdc4e52acf1d147044d4b8162224c444888f225a14b43a28d471c12352c02f932901925e7c0445517aabe545c4e58ed4aac3052436d555fac3a52f2a8bc4e51af952f63a28f14a8731b0438d53fd80ba265a8c8c16323214fe619896e4a7cf07ac9c15327814e14b49fc52f580be0c6c01f920506760e2416c80890e2a4ff2902c03f0a5a4ca438a9204a5a7158cad452ab86b6208439c526383d60cec0635109825e114c1a19108a3cb0cec8f24735807e1cd28f2c3310711475e365871aa32b16248f2514580f21352827c1bd15af1fcc9934947928e07bcace49e9835202ba4cdc03f09665b5c360989e92d744648b049498352057ca3648b58d025e5a0b7c06d02de52f243bc1d30c85133608794c483130b641d182b280c30624030906a88eb073cc1b42dd8ada17a4b3240618e8e062487492e500c107ce07498a883031a9c2c5864280c306248658475129208dc030803f2d9e224c444888f064e029c24d84e100ca13fc43d968d010e0b8c16e86c70d86060407a82bb126e5b44b22854d0262055445988b51332465c8eb86e1132a07cc2ba418180c20c9c23a84e110f61b0c01f96cf1126222427f82dd228a223c0c0874700c21384b46803f00ca021c49b8189014e126c7b594210ad20524138887712d6266c37084cc931b0764321494980c206049558189129261644e593e692934aac0308189030237d4865803f2d9e224c444889712360c9c270806510f65a3436085631292558484883a331120c9c0dd8473209d2526270803f25ea5b3c449888900ca021c0a6988891974b4c7b441818302018419392ab03124c5a102c1670d4e076432182632eb204920c0c061007e5b3c23a888f126e060402a8ad702ce151419392ab03120d9c3809291057660ac8658065040911d695581891be911b60b3858b23290816b4684cb0ac61b749e28e1083034aac0c492631bea3da41b3806100ba09f456b82370e3a4aac0c480c32522102c84882bb3056029c24d81c110f200fcb6788931112223c4b89129112e246c193887b2d1a496cbd680870d8615a4a1082e305ba052407b80fd04e210e421f89e91196263423a846d0e1a1fc440981810d2e236c4828949040a628a27fc4e109fd498e1b38061064e2b5c2a2818924c6036c0f5820d27455086c498086a7473da487193a31f652b5e030818925560c9c56b9317b0564c0683f887a95af06249558ad6a55f015495752e38a5e5fea56bc061007e5b3c4498889112e246c0568327095660ac27b887b2d1a2b5c8658ffb1bea4b4c360856300ca3da4ab083a321224c540dd847326014b4e8658ffb2b7a37d2955c189310d4a3e96c92caa4cb064418c463d834618f44a351518736049a866d12304d65eba83fc6cb2075413e38984409f931a7cadf4dc389ba028a37dc6fb0be6241268cc6030339251e0d1951689a316ac26848fb844610620c4c18909ca1d44c3a8dce918750f431248bf93c2204a387c4df09ca37b227cc16b0b161792183c22303bd062603098750ea21c3c6e7985d139613e40c4830689f314a4bc2984109f241da183d68d0ac600fc058888f2c3e1c1c2a28745014e126c8ac921b120a19ec309906300f20c1c83b90712ffa45447cb470f8ea261d4030870f30b922ee197904c8e1f4b944e5803f0e1e1c54259892f125a255cb968db51f924054b2a95f68e6b149c8ac470fa0c600fc058871d0a4e45646e7430780f20c1a292c705062513e63558d18860f08642d4873524c50c0e1fa83dc844f1d943b987b30b32178210bd5bb2ef1062618d92812039018e360887a80c3089c835818900c241fc0c38227128e0624030806309ba41fc6e18227060e085c028804f30b247340f58747207a437c7b586cb0bde508210bc4dd1b860c1cc2a84e109f2615c25280790a7e606c26b91cd2c2e48fc16981eb042e57643a39091064a00e481e90df0d960b7c2f781b328423dac0eb80b9060600bc06e8183118622fc471892f2566563227cc18704ea0cd405e92650a0e1424286918f263a512c1b1839d0ede1de4a3183c709f201e4c2b430789ba370c937929b0a4245ac35381db00620084028831b2122616429f91cd2c2e07ac183851b0bce4bd497193e689f3014413a93f1005e075c0794189844e018c03084dd20fe370c1b396173055061ead092aa82bf14d4bfd4063844e018483f818700c6057c00d95a101aa3e442a2894682bf018c030907f044e4aac7c888fb128d018e030907f030e473411382370936030c27c801b0062011c028804f2ba6034c06a85250a8a413c0af818925ea018cc0696ed28ea194c49589372ff6615437a96452199057e35381db04c21d1c0b9815f1a4e34a499b44f98156018483f8187239a089c93788fb09f206242f7870f212206cc3fe8747207a455c498915b0c4e18942b6867b26423daa387c49b202e41b482e9157312a24aa27cc8fb02f2) (ReplayFast.packedGroup 6 0xfc2969205236a02c21bfc53917310d26255837f06921374a0d9617135a01b4954981301a6084c479817127ee47a43dc87650ee61ecc2f085e30d4e16624d6c37f2836585c1a4870f8e1e60aa479cd2109be343a1a4c37f069201b4a5b837f069201b4a0d80d304264bc4289981311e6123c1c7848f2dda47a43d989b30d5223b2479c37f069201b4a0d80d3041a07acbb794bf262e00fc95988f32bee12cc6a890ff1f8e24acb7c85f522524cd4a168f7c91e734c43a28d5291db1d943b787b531190d261bf83490fcf4dbc0129355041a0d7493a89910fce10621a4d3172d3a506c880848f06920cc41c6434989560dfca0d961709ee5a7498b80c3046e0dbc24c89ad20962f142478bd3088e23cc5d8830117b20b0c1a488ed123e11fc1f083ed179a5d145ed48f3888e0afc1f4834911e611fabc2c9372c895a76a0d837f2c2e4ddc25584f7007e1264b4e8bc509661d144958df521961c9c49b9706addb0e741cf8318ad57071c0d78faead3b1d1483f55f78e8a5c8a0b2c1cb02c9506e1a8837ea62f1d341bf93172ede506a98bc74d2bee5a3c1bf835d2c2e587498b55f78e9a545aae9d0fb2b535f8c1ac86a104325064ae980770a8656a2afac3f12d5556a6aec9463091257d2104c6cb04115686379835127314ffe1a897e2a64f382c27090d8a5671b2c82451fda79647f42aa4a9584224e0a4d6c6cb208d23be29b890486ff5a74b0e837f152a43ac47795f705b22a5483f84ab09325a74b76932709ba0dfc01f95a102e24244bc293ff135226b4470892f11320a3c149958d016a09ac1d2819f038e4acc7b290930d4e0e1413453ffa1221fd416c871b0a0256a405a8897112a238c8ad828f052609ac1d290931ed20e148c993feab5334846929091035e56a4b7b8fb2af0b2a5481d55f7a64e137447793f72b432a546fa48ef952a41fc25584992d3a1c74b76932706fe0dbc01f808120763c0c8758d231a3e568402f926d112e223c44988e3225a24bcac68563212257dc38d84fd0dee1be499480c903d6114c477964b040a202458148ef8ad215c41d28981052623bc16d8346a7ff43ac86e880927fe2f5254ad32706fe137c54a977b8e9a436254ad6ed007e02c4449892f112e238c2558499264e139426e837f0c921b2cac6977b02e24e5c0518a9505b20a4c3a680fd1ef55dee3a68e0aae531d34706569d86fe5a72b91c74321d55c16012801f01395bb619796ed212154a63d29528addb0cbc196932709be1394813908d1bb601cca5b56e580e61362b54c2f12e094c9e993837f2c3a5a76b4791010e8a43aab47c74d28371d0c8744f05a97a3c12606d41b28e930266068c0907b95846a7785b109b557de3fa9090abab587478a53aba6ce4eaaaddc1d9030156e60e09096a3bb47747b755a9a12207047b4549580be5752993c37f264e56a29fcc7b50e714d3e2f48620a64f272c32453018cf65822825c9cb2095222e0b381d90b16222c0c052f586620e2a6ecc5e91bb105960758164a4370cc418b4b15807e2c528f2c1d9269d46462d582150ce54566075846c9a97070405a4b158a6645623aad26d2682536a2fcd10924d90dfe3aa85f906fe0cb419784dd02e2028c178902686ff17e43aa837f02e2123c26e93f9007e028c16c82ed05ea1aac4d9826927c2067c05a8897111e224c471912d126e24bc58a81eb09ba00fc8c884b50ac617742cd8d4b20763484865828f2fae14cc035968f099e09acb4b872721d1352e26f8d4b20654646365907f178f137c8194b1583d60b6401f9579272e2f1c3658d4b05262c547b44d4b8a5a52540644bc799823cec82289d5270a3e321bfc4ab0eaa17e45e392230932352c26e817101460dfc56d4d4b891e0e3c16c8bc7091e00fc7818ed509be3bf43558171272e09a475a819f016a225c4718293074a3bc25e3c4dd17670bc49fb49b38f661ed443845f98eaa26cc5d985f90d8f0cbc19690268bf3123c4199301046e00fc24d80b10a5a223c4e5887b2d1a486c0018cc3197e1b1c36185630cf64c9c2f3854f0c2641048c886411e76073c7c689d50bf225743494bb393662ecc1968ed4976726cc01f84ab244612cc49a8899016a1d542478ef1038e07047858eb50d5246424d9c755091e4fe23aacd4b25ea2eccad4848f06de1d546fa498dabb217923aac6ab305641fc26e803f0956017c81d832d24da225c4478893135644b449784b50ac61d5486e85552c96059c2ee85a921c614dc06481eb03fe098c0e58fb28eab158c896903b065a1aac83f84ab0932029c24d90910eaa43a437a85390e36241406487ed10e621bc321898d2e8a073c7b48fb322320e940bf8bc68eab158c6918d211a3e3494355907f10661c748f2959d040a1fb47b4871b0ad215c437b86f90eaa26cc4a655a9939640ea884c53900be223c449912d111203248a09109010d2ece97a8d4b1765568601f95b8ab3b14f4439886f0f8e2084a7784d52e52135aacdd4ef132d2ece5d99517865e42428f2c6ab1a4234940f580c90a6e438c40f821b132e21c43e394ee9767123c053849b23ca1374c158df524da017c355888f225a587487486f50a72241499480c9067609d4198939907120c4438182e90dd6500c87194690c9e2eca8f2c48f007e37d4936805f111e224c896888901120b64b0e90e90a7247948a052f59e06))))) (q (q (q (ReplayFast.packedGroup 6 0x5a63a28d25012f089c036976f012e05a41288d00a8271374b8f536d935e42a2109c1d122f905a603681692256084a99ad86b2ab9084e0b4821302d201b4026835130c209ec27a933482d3025c113976f2181025e04b806d02d20946251804d247d05a6113874519e1025e977809704a205a299ad5310a0e504a390c5f503de068c05385350c7a02bc00a888f12e25ff4390866084a30124036981302c64aa499a936d23d25be41288383028a16f41334169812e01b40b4912b89ea47da10bc03d298d05a61138e7d012e01b41a880d30092618413c81692a62150c11391f709ba58c485d8feb205a3e8c01e81a3042d0b5e02684f52775084eb34804d094601b4c09976f06a2034cb7c8213041a026c8958279005e0b5c079877d0dd1025e9778096b0d760f44628988ae23013427a9710ac63089c8584097b0d6025c18d804d00da54c41a8851301a60c542309630812f025caca563189ea58c2b88d52f013956563a2903a812f1d14c35987105ea565404b82ed0dea01b474790cb1ed2438c01e849d12923ecc96c9710b0e3013403684f5013d61ae11387452161616602081b7074a0402811c32f065a408ac2bc3a5052144860e083a5224202d2c2acbc72075089e9778226b0a3137c86b5849a2b65b7a113d76f044e3a7c11387451d1d30866108c1f07b93c160258f04b06f22f44c18660b02f24bc25a5811b0a23a3a725c68b0cfa392ac04d71d01455ece73c81a51c99548e0d48f9aa7c305c435593e09e43123c3548268924f249c0d781c71e411dce3b99654844f018c1a884dd00da47dc11380d72c2e034c2a188f31a2207aca9184df30123d8486981b524621a14447889522522354aae824b1f56051c110821d2f65548e03684dd23ee3da484882271ff606d403680d70a86438c26e95232076585c68888f301a600fc19483a5016a225c447889311c644a4455955d1f66088410e91e90146051c0858101095a5fb60098290afcf1a2cbf656d38d1a436a8d2c1b512c706f47b245838ede4692113c06d30261374255981111e605c49fb82f505da089c353858301a6258cb7c45838706099c4b196d2844f4fdc17682f502e201b495498132e2248bcbeb822681db160c0768122afc7605c6cb81a91b115f0e03997c2af8b017ca6b57af88ee10f2bd1d5ab03354e3e178804b04ea4e3cb54579f869e0bba2b0c57b0ac10bbe17782e907b95c661a79718a40707b490196e0af2f5e7c0da9796af3f3cb40dd8f52af2f07047f157938a4e5892bbac1b10f514d869b0944aa3530fbc02f932901920afc8d4569d8bfa0764be2565b8fee4ad2b0fc6a12ee93afe0f78ebeab2f14ac78853ab82c64eacb2d5517807e02c4449892f096622444aa888f126e44b4b4682432c11479602491e4a35304bc22991a8aa0315d44b08154a2b301548ac54b78a6e5252a50c0eb2837072c090537f83da5b82121c5f9252905660ac93f2847708ec1219494962b44b458a537bacae565c994531780be595c29695972281354ea26878099a707dcac3417586620bc40258f052d5209d415892dd0f4a1b443b884a90eee1adca25831301d60d3c669406381160d2401f8d5300c6424498b8ffa80c7022c031976f1aa600fc9bd89cb01621d146a68d49208e22444aa977902ea43ea9bdc08b00c65dbc1a490ff8e8a403a031cd53011600fc87f806321224c5e0dd80b5112624bc25986c12d5241fa031d0ff1aa6022c01f89cb016221ecb468745111e2244896893712aa018cbbc8ed5208a582494a937ea5e3012404f9501014543fe6a9806321fe354e1979091065a0cbc6a99026a56708944de4fdf8dba3f7a94ad6852c1e561c89882c323f246ecbb4521586620d3c1c5520588ba1cf2031c0630115457e230823293375d14093435786ae266a8a8c3a122a1018e03196a8a1ff0d24c3d887a9e0b0e6c1cf82b097b71c048af4b15867603324cdc35b07b923eebb98773a42a59da382c35125e917e689887272d0913360dd81bd1bad0c0e1cd830283130d4c93a408b831237d40c48349007e3fec4e5903b0ee621ec05886c11126222445585f91e060cc413a835129424e641888bdb0a2e1c1423084cd1ed206d40a6808a899b09d419880552b324e4415c802f099a46322fcc3491ff600fc0588893125e2224447912d112e246cb46856310f61b044e5903b1a3e34946918d2106de02b402f85f90eaa2c54a4694eb24b643a40a390cb1ed2438c16c962f0a7a16a4a26899b07460ec484892e703762ec4875881f0d3e1cdc39e943b2d7a0b4c1ad860903ca26fa3b9d517031306243b987452c3a38223b9c189139636fa39ac69f287506263b981890e6a00fc058889112aa224c444961f0d821d141a4961d066209d49cc900f06221c14bbc8fc721f63c1447d8bda8ee7062439a874506761dccb0e83511e091cd601f80b1112225541b787450e6a587c4e58349208e61ec819874d2ef214f482490452097207c6a84fc7816222444aa888f225a14b43aa823fa74208fcb044d5186a64a520c4cd531aa1022e04581892a4d354eb0e832f2c05354619789cb204d2f6e9cc851306620d44a5080da97b324dc4474bd386a24b2a4cdc3ad02da266a5e6c3a326f52f16296895512a6255c448912d11124ea49d0823929b52ec63fa847708812e66304869f270526b609a81768ee7) (q (ReplayFast.packedGroup 6 0x26240f5805311ae44d463457099882025c26e947d0d0a14a41ce83a103d206540f59701111e22544b888d52b02138ca985701a462577c5f35447873e0e84b4d80790b3600bcbe98031288e260aac0c3cd07960f041e78c08aa635f4c89a859b2d3631aaa3ec097073a0e84a9086030fde06740ea81eb188231ec0cf8685079a0f2c1e083cf007602bc44a88d50496053460452178076485aa04c39f07421294a04533b83aa1fba92ec4a5073e0e840249408a3a7162c5fd51458c124cea83fc06d04a124861f0841b1242253a6ecc1eb25412fee024816b22a12f3603982509623142c0ce494b81c2540a3f7c6032fdd00463a280108df737646eb464f8d0a42ea2f8cc3b186e5b7c61344a189ca018a008c56121962fec0088e8e872706fca9841f384462f4a0afc32f0e35004603c809700225b241c98996802301e429f84a500221c740af80570b1e13bc25f84d72e12519c8b1802f07a207cc965415f802200cc250815f111e029c37a90dd21c642c424d952a82bf00cc0af84a1815e06ec848415f82be1a94b91439389ba022c858415f912e26ac44786f507263ecc87190b10936057a1c9c58b3036074ca9086030c860e7432087ed17f242c4001907f065a1c6a008c7451ed22fec2b090cb1d1e128403c80112d9212ac2b08d2321c60e4c86e44a189423a3a29ac6bb0dd5128600880970e3a05340da9231112a235403c853f2a7a161c277805928fa451426b91630d6a1b4c2d6946725961e5c1e281eb02ee56041254393836a48c444988ab072622548ad888f014e1bd4a959455116a1284007849f0ade1fbca468883127a139a06fd0e10d02439a008c7450021016e0db8e788023158404b864f01be016c8588df51d1e00e483f849b00f214fc25286f50e3a025c053806300221374bfb86112e12135c7b48d1f1a4640ec871802f0dba05340da9231065a14d406e8897111e224c44c895113561bec45586b30e8617c438d9701020615c43ff464fa14260ac8e940df812e37d474780df2162004601986f5012e022cbfb8f6921ba438c0a6801081bf42c47b49091012e022cbfb90e3029a06d4918888f014e1bd424d8535120a225446a864f08d617c4a2f8fb3112622ac44486fb112e26ac03c853f09ba135c36e91450b5a34846918d1f00660cbc3a190eb0d4a11c42378b110026002c06f808505b2252c36084ad179a042a4a5c92f00f214fcc0d84b50e36252c2b887ed0ec621cc48587c7057a4972588cb11020212b4217871a8c9f0924327824ea88b0374a2257018066053419786cb30b2004c89040118ada06e424d8011307103c62d380f0a4bb4b641ee835901b5474e740808b214115869778bff012e36bc5ff856101ea474c92e8531065e3f8a92ecbff1ff5474e5ff8e4c8a6300cc05384e300ca14c424e91d30162223c4498891126e22244aa97b53006021c2a5871f02620fbc48281550aa6193445991970b3d2ffe3a28bff17f517ee48585fa86030c04b8086d505692ffe977874517fd46960dd908497ff46947478561212249740dd80570066029c24e86f5065e02bc44b888f135624dcc4a87430bce43ac86e87fd2f1217bc2c7871b21c63ecc360854304461a7c25f867109ba2ffa92ec1bb0b2a4e9428e86c10066029c24e86f5065e02bc44b888f135662543a1871b0bce43ac3f69512a34b42c4977874509c2025c0458e8e92fb122c43945758ac6533a2b0d2ef0e8a15d474740f181e21582465c3f912f915d63a28bfb0e8a130c04b85753056232a2bac7450aea46947fd8f6900ca42c4a4684dd212946963a28f690066019405387450aea127437a8ffb029a4694a46923109ba42c46928d2121ba223c44998952a56222445585e70bde438c0428fb305b2088c92e85430e8643ac34f86710cea169440d93c0a4bb016433b856302160e8c92e56c3b02e224a92ec2b7004a4972a72c0f129c91fee1978e548aeb1fec25587450ae91fee3fd903b012e36fc72e84e31fa256f479d47fb8e8a3fec3fd8e8eaa9727248bc539383de55742fa98368ff73da4bb797fd272605348d287faa72742442c380651ed20ca4b6188931156225c4718037029a0e949c9985909ba004caa5947caffb1d145fd4b59874a2d62bd7c40b03395dbebb785751cfa3fac27195bd1eb55dbe04b8de0acd3138cade54c789c256f29c9d6c32682535a5ffc59b30052fee04b8df495af088cbee47fba12207a41d28aa12e3a2a3a2bad0b10aea59a236fc32b1cf115d68589393298e4bbc04b86df0ae9185e2f781a715ad15d6365804501ea1bd424e8bff1ac62fec053832d0162225c447889313566254497871b2b1a185c2ba90908dbf13840318e8e8aeb0cb405386cb008a1bd424e81bb016a225c4478893113226acc4a892f0e3656343f887fb0a9e15d44af88830dbe1ace13786b2adf31fd4bd75393a1624e4ca63c0971b52138403194c6acd34bbcb3484e100c63972b34c0971b7d4e4e04b93931b7a138403192ef1cb14e4e97784c3012e5be4b3484e100ca455c9c994d6adf338a46c684e1011547f619691fcacd3358cc15808a930f07a44c3563187e20b92a98c7fd0c51531e9778e468d7f455c49888ad0d960cac35f41698f420ee204bc09726ee05a29dac471276905a604b804b00da0d4413a9860812f025c0b4976f1a99089e02684f523d5) (ReplayFast.packedGroup 6 0x8c41158c5d152222145cd957717d52e6e99d805f029a535c66684dd2eee3222548d33b0a5a44b449b8a9103ee324c2fe8ab917d6017c8a086992706322c27197b5295a1c9c2a08c9695731484abb4a91ab0e4e846458abb17d527d65488c4107960f3c0bc822b157227d255dc04728112ae60d080f503da05e40f18a9893eb07b4296877b0eda0e7c1ce839b0742305c02389f713ea2aec55c802f00ba032444e8c2510162e6c6724c25a52e14b4054868b034e17bc4848c218e12189260bcc1718ea307c5f34c1783da14b40278c2118061a2c0d385ef182e233c4ba824b0c46051c2b19150984334dc60fc52d03da4e8444e929700be02a434581a70bde540c31280150e1224225cdc42315912a461e583cf02f208ac5488c1e8463013c1184a918a422a441cf8333283a579c3a28c80952307b48b2957701ea0f041e7839b02ee2a440a68bf317de0ccc1d2832b1735307e60f8189873e0e740c44c1f8e8a311a60ec59522a1305e89691292405304602684ba98130f2c1e7839d07420654ad597ee97e356bc4474be383d65f72585d4eb03d623424f1c68b0072313c62e97732d66013c4aa8147125a58ec8a84989873a0e840f581ed03ee32249508cf691a30e741d08c91254234ca3ebc77f0eda0e6c13e83a506561b2c36c8bb48463077411845f18662084a117c0330a5a223c449912d11124dea109c2f11e09039e6538cd501ce084c1178d3f2f1617c43eb84e31a1d17c62f887d7931223422f8c5f113c6128c02b923f00ba2c2c1cf8bff0fae311a585c05707360e84019858f024e04a40a3819f290d278e2518057247e01741ce8c2d1a1a00cc56b8c8b03464ea44498889010e051c3b9c58f22a117c668785f117fe01943b98c3b183a311ca6b835d110a24dcbda874d0dba447462647738a4e2ffc1ce95bd2bc231dc6408c7506ba14742c386990bfa190498881de8be3025c6028be317ce23445fb81b50a4e485c33d868f0d16305c60189290bfa0c1c94f422f8426039c66a80970ee608bc2f88b0b0be22fd46158c692b7a33b22f8c5f117ea138c67645f189ca3caa117c22f012e33ec2f88c3717c622c460e45f18be233ea117c09700f2278c11785fd16162fd46158c69161a48c40da814d242e225429588d51a02092c1ae98309617018c620422f845e33da4f1c09717e11dce10980e719aa025c1ce87732a42278c5fa8cf7185632242fe81a32752223c448893712aa2c2c67680792fca33dc2fe8079161a0e7c04b8bf5073a548464481a3275222444aa854b0a565c8c6804b0d8efe0f3433d868f1a0a16a4a1d95689617025c5fa8bff0a4e019427184c91a02152c2cd867b0d1e50ec6824a9389423cac03149e38be20e7c1ce80112e111dce6208cfb012e0f341e583c1079e302424d839f073a139469b868b037a1dccb3b95e113c62254295856311aa2a4cb918d1295270e6c03c8a9306ba4b2c0f5824b028e049469f839d15ae0792549c77f079a55a46a145f1812e2fc4031422f980a128461d4213a5de3352073ccd507960f3c3258213045e17c40739355239a2c2c8b58a9303de325c5ff8c8a961734ec5ff8d0a95274734468809707820f3c0bb8a91029a2a4a073c3cb079e192c1178097073e0e8464a80e71312234458684a500f200c40174989873e1f5e1ce972281cf0e7c1ce80e52e3e4b2c1ae8011188d03962fa81ef0d0a14a401987210c7a068c00a80e701ca4ea44478895112244a44b897fb11aa2554bf9983d0cc21f5c1269779088a210440984e313ce25a42d045f187960f3c325822f0a52025c1cf83a10be24bbc5858989094a01e4965802f06ba015c6088c1f17d65ee46444c11894a0e7c1d08079005e015c0188097034e07bc5868c11185613946124c11894a1a1429495e109ba511a586c68518221c845f14b0ba5de025c1cf839d17fe5dbc5ff8529073e0e7427195e12e112626342852907362fdc6168c8b2bc206f49d484e5111e2254676912911aa015c2c7894691a3025c6088bff17ed17c604b9581012e0f3c1e081770796192c11785f113124d548e6979b12aa255c45e888911a22a4e6408bff18d52346a6b955d00ca322a2f8c097079e0f040bb86110d0a14a41ce839b03c217c4468895513065de426e84e32a6207bc60f8c5d055e0534643824f1616106c58645f1879a0f2c1e083cf112222f4b808c212aba3072109c68519aa025ca3e8d3715265e6c4aa895712b6224494b808d1112235c10997010be24bbc60e81b9006a0534a9388b5049e10bc61345f1812e1dfc3b68be717c655cc0dc8bf528aa014cbdf851f0ac61b4c260421399aa51f469b8a932f3625541099297012e5b7c5f9421399aa51f469b8a932f36255494b85290c965784bfb96df0be2084c67057f799aa51f469b8a930a525784612979b12aa24b41cf839d07365b6c2b193132e3f30b45ff9709ae46311a612d79b12aa24b41cf83a1094a01e4017805700aa013c612915718552a4e04b839f07422a4cb8f84e309ca5c241cd83a119da015c2c79313025230b40cf93a919c6612444a571f9526025c1cf839d2e3e2fdc5ff976f98225c8e1ae9274ae3f0e7c1d09709894a01e4017805717e12a4e97797089313137434285290736138c272898918d633b40a697bf152632d41d28ce2931317a41cf83a1094a01e4b8f91cd005e))) (q (ReplayFast.packedGroup 6 0x207c2d290210b713336b64801b2a79329e81d8ca7203a15043a6904b209132f61118674997715048254cb586722a72659c6a3277932c60b3961e994f1d4481d4c979012125c5774c8b99163b54296903a99234494b974c8b9922322c03c903b0a56411c9b780612d9240b2649d7bd281e5df2645cc8b2065324682285292075322e293903a991306c49d44c878e96411a641c06d2fbd1af616786bd0dd932060f69586920302cc44b88951356456c463d3c70e3507261d481c9118e24021d5c3e501fa0eaa63bc7af0d5e623a5eec1af03823a8a09bc135026e03522e6ce771c4e06b471c413b8b9a2f72089c13b0316044ca204c758e9a427a635c4a30a3a5832634c0d708ca0352633cc672af63932633cc671d2a06d47b74c67837206f47174c6183ae4d2262ec1b1015d08be01984e3045e0c6c7e34c4f89c6149caf04c4d8abe04f40794c4780a2580261dc1d526d130de02f9770985b117422b87ea98570e7c1ce83310621309e3a281891a911dce05b80570ee5305e03c853f09ad30160ec81672971300e45e818297eb01245fa4bf78a3e45d25fac39b0742058ca0d4bf38a5a4ca25f7c04922a52a4e304839d07422a4a5f3c541258d2f361cd83a1009e441a5e2c39f07421294b9547ef839e1fba58ac16322a12c3604b80609617147c571c1cd26911dce0b18772952708440ce4a918cfa5ec204ac6f32c45023e1cf83a1012a023c01749f58d16010c89c856d09f659724f1c5272ab526262398a0291a302f4461c50d26391f5e1e683cb073e0e7418883170e020db23bac4e329ad02de3a880b68463140431340e78efe1db41cf839b066e0144bdf86d1057102de66a80e7194e02dc62d42138b1e533a05bc52d016e08c40f681a32e9e230c46884dd0fae084c3ba92312c6a02bc5f38bf50002001491995031805084e18d839f073a084c4c4807313c60c44128833b19660334897963493c70c6c1cf839d007a02bc4478b15062126261968cb48faf14b405b823103da230c18d83cb079e05e411584c300d6538c4588005006200f4a8187d691a314b405b823103da068c4c488c306365d3c1e583cf02f208ac031977311a2130ca718031007a1f5e3eb821319664dac65d47d7879a0f3c03f87d691a323445fb8bf509de2afa4c4c9552c9e254a468d7792ee62344676957919ed230e1e583cf046205e411580b7034607b429680b3111e224489691290f52255406495872406002c0c185e70eea230c2a580630cf62344676938319ed23465e6936b1a15230e05b8231034602cc3ba852d03da223c89680c9000201740069587112a2354449892f0f52594447183cb079e05e411587d7009a1f5c025804909ba230c4c48cfb11a231ea4c4ccb5132e32f2468c6cb2b1a03f414848c38a92092a3ebc9f7247d1dd611881ed016e068c44791290a5a44b4064800b0306179c02e9587112225543d4974f07960f3c0bc822b17ee3014bf2852d0a96018c55f84ef161908c605b82310eea01ac24e87d7192922c626f80628faf14b4054839d074230240cf80b3111e2254896915b019253ac0f58989033a230c46847758462130c05b831b045e0c6c197832d0eea084c6584775879a0f2c1e0839f0eea0f3c1ce83a100fe2a4c5f78bf506220164251962a845f14b401984e3178a08bc2a5823b275108c664a8231016e30240cf87d7111e44b445895809187179c34588c291630e741d0805f2e9e53ac0f5819d0c1234fa3ebc19f275202cc1978bf2846302dc118888f0fae30240cf80af016600c401e831b2812084c65a47d7ac16320c109831b190e06ec059423184621f5c4588c9513130e741d08d1891630f2c1e7957904651f5e0c487451a2508c6896852d073a0e8411880c929d607ac4f1807304a202dc3eb8988846302dc118805d04a202dc67d87d78a5a02a43eb86cb24ba50240258cbb18c258ccabc85e919791f5e056925d0fae07a460447d79922534c62e423180ba094467688f300c502de3bf876d13ea31041188ae3016e011ca0488b10fae01740358251247e32d436c985319d91f5e0239409225a14b41ce83a1019253ac0f587d713c7322c9508d0c8faf14b489680c903d622c43eb8a9112aa24b464197a727da3222458c33704251f5e1ce83a1033a142cabb40b795c644b411889f50a5a02dc601805f16164e8205bc9f5188208c44f18ae30a5a0e7c1d088b103a2305c02e806b00be2fdc5f38bf3094a00bc0298051016e2fd43eb8bee982f44b41cf839d074203248a081eb06762fae952819c916327d4620823113c60f341e78beb116232242518053247e01fc60b84dd299e163c0f14c178a3e2fac02f977312ae2224a6b953b18b9278e6048c9117d645f464488b1916213944f14ae3846231044fa88cf12a625d45718c171812325260bcd37192a5dcc26e868b033e0e741d081d1182e533c2b186230c52179c0ce81eb04961ff45f9814d18cd305e345852d182e31a4b408be6982f1a2c60b8989226a2fd260bc68b116215b41c98bf295c7254c1188c4113ea1dec3b6804728122a44604819f03a2202c9f68d3715c631acb2a8c6895c71a2c4ba88cf0a5a0e6c60b898919c2092c3fe839301fa2b8a60bc68b2ab615b41c98ce297370104c2b4a91808e50246488c8b2caa322428f917d2892078a118cc4113ea0f2c1e7933b0a42) (q (ReplayFast.packedGroup 6 0x5812901c4ef02ce163cb0f520180a654f28e6c60904464a128dfc05702ce163c9e251a98bfa58828bbd12d126e4a528b4c167009e4f128a9c1cd2f49454607581d10c1207ac0cb513989e647da892c52d00be572cb40511d83ae013c9f751098ca6426a4f4c06b103e1504095c73d0e6e0cec36e812a8c73138c29785f513d218e444786532f09441e29b80a9225a241400794eaa097028c6df94b1053e0482824d55d0d0a06840a692f2a08f1234a495045893a6252820c1b10a7207b49d8888f2bba00040029502a077089420a97dc99070d9c1118c82a067137ca8b502daf7a5b8c28394049a0b25546828952a04f22f4a1b501d806e0b7c044414988a60fbc15f814922d13f4629081db25393f1e0eb94429f1b00cc7e34ea38a8a3a8a79dd36f06d257b2795c52709c6576a790c77d0da508c69cf804d0d8212ec38d856304613c1636694569dab15f425d4ea3a4761c041b38025004e146c06c819324e9203613a936081df01ec07784d50282203272ec04d09ea027271cc7f30ffa427a6dfc01d283d352656e871315b5343e9dc87369a03071c10b4ce3a3f6583a662d47f2795330e8bb90d2994f0074011809e99171bd4a854c87804a007c04f4bd79076210441b8bd6984300fcb6180b48007000c81d4c118372553a5e3c5952f292bde0ff9437224e561a548c0892352536a4a3c60303a61902324d805037a55244bf80011132577231cc03b285a48044f4457b836a46fc91840038c9236fc4a38f8d1522000cb7a8e5c800719246df89471f1a2a44a748f3b194e41142bd8fd10d0a4dac81686031916000c6628cc1161a3b540fb81b52462485c44a8d0f09ba1d1446a807301e21d34823824d20924bac29e938b08d61a943e284d70e6621c22bdc6491b7e2a449b5902d128e3e343018003198a33049a586a7039e397432085630b12162c2bd8f3b15ee224c4979641178e4bac82383490c712bde35380030c06073c320858b1e764dac816934b1cba56948134a91928e3e343248dbf194e41146458003208219f45489449205a2bdc72e803f18223f44be393970ac640ccc2a96392c49304600186491b7e2a44a24902d15ee397401f80a70936329c82290410cfa17a464595dd037a223c44a890522b6308257bc0030c9236fc54889471f1a07449a44a91994e4114820867d0bd2251c7c686491b7e322c0018cc519822a4472e804719c63044311897522b625643a2904715c65e6c7e884dd15ee40b45e3853d2db255f476a4c118006067c9a44af78c9236fca06858d00064e7c3a290470da61d4435c941d20392a4679d8ca7208a410433e8c8b00062a440e192170ac6602c26e8c112059251e3248dbf194e41140018af71cba251c8208c87009a13d4a2484bb1e76158c5484c87994e41144a3904115ee39740d886491b7e40b4b1b888f0f522c3476a494795ee397468089471fa219246df936b205a2bdc72e8ca7208a17d4b1a888f22521ea476a809700da40740c08f3b285a07ac06a8545190d06068c981d9180a5d640c0494795ee39743248dbf26d640b465390450bea322c34281ef0346276cb1a8f3b111e2254448804902d6162c894897111aa25544a3983d2ef25d142cd84dd0bc12bde3248dbf000655dcb164649994e411464580030c9225544a988bd225a24dc4b88af71fa21a146618f8d015617d4072955d03de54fc72e8f3b0cc23b544078cbf205a54ec819849d09c65b4497198950dba1bcc823854525d1330e57b8fd10c92255c4448955125a4a5c4488cc31cba38e481684e5007212c42b18d4920825e5479d94d700be32fc76a4d49a52e352271cc0531a924104bbb85872a7a1374bca90332f223cea6a4cca7208a5b7c8134af78c92255494b889115ee3e346618e5d2c5a409c0e68ca7208a000c8ba8c3b1e7645f4820902d05bb071416e4cc38066590a57bc64912a644b44aa9297194e41142fa8af71cba573c76a8cbf205a45f48bf819f2082409c33e908a997f4bbc0304af78c9225544489653204d28ae01a94208c93192465f84e5205a000c27190332a763cec6539045198639743a290470a7a2bdc82096490bd219f40e18a2a95ef1394816800309c640cca9d8f3b09ba329c82286a50b0e54f425c801b09ae1ad4369880315ee18fc0cf85e70c064ea47c6888f01c21ea489481831daa07ac8e64cc3997e139481684dd194e4114bbb94cf222a41042c685e90cfa138c81984dd194e411464587450da6411c35a86b72b2214f439d873709a63b5419d880f0b36017c8a097350cb532fe653904519165e6cbbc854b20823f4433d8683209232fc72e81db0e8a1d44823901d091e49bc7908265003600c40a381eb26de525476a4cbf8066590c65390451916152c34190492ef23f443a28751197e411c80e805d00be4dbc76a4cbf8066224c444808905b2223c8968ca7208a322c65f8cc30e8a1d44823901d1a863b5461b932904060804b2c4d4386ba4f3269fc5fd0b0e549269dc04d273e12ec3d18ce49a671ad4a2b4d138a821cea687d03b206622444aa8893125e223c49b912d1916010cc2a96252c82090c2594d0db0424b3a685c609094a5ea2682c8bd225a480a680c1af204d33de44e89390bf133b6447912d27d24422672c7030da5329e6539595208d338e2b1980b281a40b2670c211014916e634d85fd2876) (ReplayFast.packedGroup 6 0x1464304918f2d3a311c1a8838300ba4e443608b2716fe19ec4328c3d18aa308c61c8c29183607dc3fe8b2498ab315465094f518b1315662a94f51933477c64c4c5598aa477e19787fd168530f6593909b187a34d473bc32f19cf1ff44804b7f988e2c9c3da87b916f32c746a04b27964e308c61c81bf18512c9e5938ce703763282593c1bd038e3262018c16700611fa61ec83b10736460428a87e90c162c9cb4e878105560b545834b278a2a1464b4e82d1231d2c7658e8b2716f219645c34b278caa194c5bf4b1d963e2c743288b26923301dc1aa80d28063096412e840b023a11ac1d188cb23aa4fc4018831b066239dc73a8439038e07047a287511ec910e621c8919016539de73b8e749e13384c5568619155139de7168e8b0ea239aa73ad04d1ccb1d448484e2d8ffa384e5598afd0c362c026fdcdfb20b61d148294dfb8ea21d1c8594d4980460b540cb85110c121ceca344ce980ee034a5d1c13306ff0fc48ef403184b2115c1fc83b70ece4fc43b283032c361e943b591d504ba232c12a811d07365b0c018949b058e463c286862f1a9209645d1904d064e39e2018c25504b20fe41db87a508ae1d9418187672c365b0c9f8879b0ed6475412e88cb04ea04740a3839b032e144428c85e719d21824a86918f264a0cec16382d3266e0d8416882b500625b742ed84db09ba0dfc5d1904d064e39dc73a8e731c26389c73d9475015241144954ba3865e0c947358e251cca2cf63fe81c50ada2dd21bfcba321360dfc59e81c7038a38b259ecb3d1686186459d437fa1e237ec1bf8f08adbb170c26b85b2ad870ba41a6949b231e14640cb56b987f20edc0bb87a52ea15ac622b827504aa08cc0c8849100ee025c017805502ed4c9622b83f507361ed4a34830304f20a84992429d853a5f6ab4ec11b2f3956ae16495aa8aeb13742ba565d807214dca8e9489015e59664498889111e44b4b5c539582e213d4051530d80e605c49ca504b814636fc986904a8c4317a433e856d28ea24ac498978922b61c24310564f82e201cc2799102ac8707dc2f4852d0d1622744c197cf019958ee0dc9548ac731c2445a52b58fe64ad2b19c4d309aa1ad416a878128ce183437f938aac5b17f40ed938ca6f3014c290937880cf14b424d93931022019a90bc4e3242d48ee29b923aac4b017cb7f4711815244b448280c90bce1c42a5bc1f7296d588689794eaa96700fca5994eaac0b14ccb0789e90b361464a1d56018b2a62928f9c71f2da13cae293803909c20194bc98f2b12aa254c4ab892d126e222425896450112159409883ef23e6167aafcc0631cf152d601c94b524d904ae0358533025557beaef81bd25fd31a600f941c984b14b40f6950301920054612889c826f15140368369013a027c63481372e6157b6296892b125e44b449b89572b0e583c329854aab97572c84855dbac3a421aae5d085211a22c473c55bd86a64c6aad7c29f08f956ae162802eab4b1e1c3df55998e5220ec22a87bf13c2205a468c33511a156562c796b098431b2c610557dafda04221b6c2c706d955ee02c827527320cc4292850d0e0650669e0862f0f021e9c15c51c38d3217f42d4899727065af403d91c289a305c49fb82f505da134410d82152fae24948f444d1a7ee05c4a0c826726ce120c04e84d123d118de28695ee852718dc404428d806e0212003c293000e0a32ab4c7e92895165e2cb8b08a3131d9c8c449a78efa1ddc30748c7a52e269c4635565ac32049a945d157041224c4280928a841301141045185a30a0e3aaa9c1f703da3ef2682c52d1a0a5dca71bd7c1027e224471b9552aab7561cae49792aaa72554bc952bf8a764afaa98c58b2d39549e39e873705a61bb2a92c70118d5524e49695f8a88f166c29b81bd2475457e0ec944681df49eca9081d301de457aa43c1a3290d1c86342803f0e41521e3d4888f2d4151f6035941ea88f059c60286a7232609841fa845b0925449ea5791272b9d51063049382952b1a843048a94a85b202458051ef80ca3caa3e9d4ad0e5b14649e1406783da14b407081a10d0a55743d4945f2726562c46088cf0fa6115439688a1049658a4a75814f00ce279a88bc0a70bd214dcb194c21865a308271bc88f126e44b41214a298d0228a25e4c0a3013e01c4a9740f9802603e21b5c36b222d2efe0f5943696af1e8c2cc877d22f5120671b921088fb0fdcbab443787360fdc1ee4433853e5d12218c481077611f2212c425084210cc2188b64884b10945ab843717911096213842516b92eee8f78e62977311ec8e78e6297472e745dc8b9f0cb22efa5cecbbb173a19445d14bbb8ca619545dd510b80e613c4026943f013e16ec88596e4a84353ac896895309ba5de2a0fd7792b9253aaa0dc3332bcd501628f9348a28700dc16f9142a8030134278807301414fee16f8002a7b71b2c001504983de4122823c6ab208d2ffe11b8bfea5c7127497153cd8ea249da102c58b04094f1e3a8985ca77b1d44c20500d8d164032185c02706154ee60e893fa81c717a407151a98d3a46a29d8c0eb2aa50eae3c983aa962b012458a40f18c1603c290dc275243505160378144a6f70fc4b6e4c9b816e326a065c53301954dd60559400a62301049ba52f38a824f6a974c0552b314b1e28c9564a5431f8c28d525d8fd24c727a8cf512c6948eeabe96ff111e)))) (q (q (ReplayFast.packedGroup 6 0x2dac3d2879b0f421d9c3b28031023a0e6c1aa848510d213345b6976d18722b5c79d95fc899b2dac3d2811d0f420aa4b8e811b022e085c25f934d216e38b48424355897e5a4c1aa83332d2611742358147223633ac86184cd168d0d5622e84bf0172446c9a69088842f0aa4b8e811702364fbc154800304ba19ec5b587a5023a5c7408d84bf08d6051c1aa90b7210a39f47f581c725fe085a1aac2a904ba2dac3d2811d2e3a046c25f8117021e1d9401884cd0fd2116418182cd06aa0b442cb8c392d3a31648e48a248fd3097408e8031021e045c9a6911b1c6a0c0c0cd8c390a225f82266c09723025db48e4934c85532dac3d283f907625b945b587650f421e6c3d283b107360fe40188d1928865c0408e86770ece1dac1b78b7f0906095424782ef0552526c0798ca707024b3c41684cd0fd242dc73e81c31eb51fa61a48e951cf22cf471744cd84fa2cb4675964b213e5c2486142a987360fe408e803116d61d943d087a507625c045bf848306060bbc68c86772e3e0d3489b827328860e2c15493d3005e4df43f48a25099a29bab8fc3f900622dac3b287a507622dfc241830305a25ac2b84cb3d21ed5c0601883f90736346446596e584ba2dfa68cc25902ee0bc40258bc9194e44dc22d92e1066e34625b5c3f916d65b760b383b6ad8700c4b58537d85d24f4c1c58c59055612fa63acc7521212dae5b583f900620ed49be86a52d265ae622c96b186624aea9bec11d244a2dac1fc8031076a18dc90d5215adca135429e86d4a3bf219c32151c9a3925ecc71f51c9a3923e740dd8f82a39306bc0d18fe2a1731ecc3da8868a113202485c91c90fea42228e4cb9110762e5285cc809213e42e48ef8e7e99d733ac4248837170d33ae5c8884d17092dae6758b6a96db2db47f18f9d034e425a5b6d6b11f0606cc8014b6b87f24df4b49921507692d1e80890f71c163a84af7868b21d52cb65968b4716d62db415f883b23914df6b49845900620fe41da8385257533ae1fc83b5023a11ac1cd848526fa33ac177537d823a11ac9be8ceb9a7233ac65587b30f72051c2ed869f1e3a35029bec3f9073612141db92f107f20edc087922526fa0ed408d839b22e24f4c08e96b9055619dc62c8aa6a3932dac5969761239258c262cc70f18b2429c27190b0ad7309cc1c582b505a227cc14e537d87f20ed41cd9171090a0edc087922500624df2b58c1bf034a3ee29bed4431c6a066c61c93658a224df28c0c45b23014cde3398b1d21354c963da845d0605482e1fc83b70eca0e6c39f825522e209ccb5c51db88b21edc1698302a30330e4115511b88b6120cbb68e349eb3096408b81769aa748ac0bb4d49822e07a268cc1e91a32077a69ecd3d1a9238840d98e2a9a9306ac8ed4d3d8382249a650c3b70ed603ca64cc1c703823d6262ac1c51c621d247144c4b96be2d8c41e8b6698735e8c0ca4a73859e30e221cc02d063100c622b80312e3a0fe41da8765060609e42cb843902ce12422cbc3f907361294a77969c899b187c30e8a728873115c1fc8031076a1d94181876704f20d34b0d971d02365d64ba297db023a11ac1d181672d26312c21c85970a6208cc2664c3985aa5a72298c279187113361a6827908ae059c266831302d6045c08d8147230249ec28a969d1a9221a433d8530899b045c28b8519099a5a72298c279069a3154a9b846b063614c461cc07730c114c607a8233184646042888d51187257bc7fd900f0a623fca61cce1b1c9a3a640fb8c3898ab143429183330625165e0b3811709465184b4e850b099b01dc11991808873059c0b5876b081631542cb93a51ad2000c6d78ddb0652133421c4c5582d6315462cc70f1bc131560b3816b24161a9433d80031b5e376c6fe8de1037e0cac3fe928a9897115c018971d02ce5a4c1fc83b50eca0c0c3b3961b022e4c1c3048c4b23011d560198754989707acb8e81172eb2047434f864302d6046c1fc97db028e000c6258dfd1e16434401b8533292a137427084bf216d312e00181eb0d3e5c7413c834d2eb25d141fc83b52fb6047423588690cda176c26e816702d6043c08d814709ee128c2cb969d2b5601741c5831b189635a470d8e4d2b8e3a3a625c03d0162224c44a888911aa021c6d7973b1bb530e66b48e7d1c36393474798112b8d308e86e8e951bfa400c785822f21a1306e30f861d15f11fa686e8e9521a222c485b47058e8a43d20c9c3f12b3100c61fc84570062124413a83310326160c1a6852483270fe422b8031092209d419896b90762306c3f4811d0736308c15281930e0a08ca0c9c45700625a4c61c869f032530f669c8c4523be33aa61cc3f908ae00c4248827506625ae41d88c1b0fd20e6c18192c3069a5ac49cc87031aa5064e08e845700620fe42488c1b0fd2064c61e827518725a4a61ed3810c6e499c9cc8351046530e63d983312d721ed41d8880b10d1308e24883312c3a5a4c9b2838305d2446c177944327325f5c3d987b50a2614343158c2310d230a631b880a98475a4c43285d50d4a1a7c2698b270466308c6148c99194130a66118b270022572c8ef8d3c9847308c0088c4a98370fe491281170f4a2dfeb5481768fd32dfc1fc84570062124413a8331069a5ae429287e92c352dfe1fc845700621244b498275028e0c0c2c187652c360edc912927b23020cc408d85150a16) (q (ReplayFast.packedGroup 6 0x9ce92a975681a302641fc80d0842f02641fc845901a3124418187652db9026601882170552026458880d10a0e142c56b810f0b861cfc3ab86710f821164139932516f20c0a139cb110f820e0432c845901a2142c10b85c315ae141c0188099021e1cfc3ab867105a2176428482a909ba0fe41ec82cd2c565a744b384b723aa123c8d08ceb04e51f06068850b042e170c56b850700622c4404c810f0e7e1d5c338850907f20b442ec850d0f820f44b61971d076a5d64b4e81670ece5a4c434915510611f0601880d10a1a1f041c283148f834c94068850700622c4404c810f0e7e1d5c10b85c315ae0aa458e850b0ce2142416885d907360e2c6a091710606120c4b382992eb21f024b3c3f92d3a00bcb8e804b02ed1cfe06882d10a0e44fa168c0d10a1a00c490d83f9076a1d9416887672e3a059cbac82170bb2170c04c810f15ae0344286850b0a0e2c44018873f07a20b5403b96930e761d5c434867110611cfe1fc83b50eca5d6410b85d90b862b5c068850b0a0e2c44154839b264a45c43378ceb0e7e2c7487e42d188b20b44181410f87f2043c65047c199d643f23abc25523011c6641a8b868d5f0d3413c97130631165e03e853d3155034638c83f901a20ed43b286af090a0e6c8b8821702d60474bed93c904f2165c27b46af8e320344bac974516220aa410b873f0baa170c0b3969308ba33ac58e867321f90a7686180631d4109ce58e86731d3a018c85f40d1853a1c64068827d16220aa41b78031023a1abc13982752d391abe1c196b0853b1c640b382170baa03443dd83b1162200c408e83f92d8611641689693264a160c4348c29243509ce50e8a2704e61e248ed95f5058228ba139ca1f143a1f0451340d18e322c441548217006204742ea85c302ce17645c18b7b16e62d8c13993251726194406887570f222e241528b352d725a4c18188330f6e5ad45c789e70e4a0b044ce86e081a300c4b5c82a900622c4410b85d916c609cc9928b930faa17545c185c316f619441ca811d16e615343d88a3102ce043c1fc9693060620cc3db96b5171e27944f3898112d21abcbb48b89164655fc14e82a5230203441c54273855200c458882170bb22d8c518811d16e6170c5bd85d51706059c08780f507a209ccb49969d106601dc8c08b2302665da4329896d13d65ad45c9885917221e3c30c89668e332c44154821706de00c408e83f907365c741db91d504fa1d943c1879b0f4a2c9c2ea81770906123caec82ef057a28945948b9116821c645c44b29abea2cac59b8b291662109c422909e964f0fe41db87a52d525c72588c09904b2045c0f181df2e3a264e29091648133085c0188993164e02645969225022e1e94b8e833722ca482ca4d8b10965b2dfca21850b2a3e5c72593c99300620fe45398b7f0a16547c0cc825502ed29ce1fc8f5893270aa410b8031023a0fe44c9810f022e5db4a90819b0e7e09548c085110a2a142c305860d012e170c539839b09ee4f243d297db2afe18bc4058c3c94e70e6cc0d8079165a136a4c9c21709ba04741fc971d076e47543d28a731aa605dc2ea85c3009602442798b2703d2264c301863f0a12329c338818b315a482a653cb6b194e018c7f590b1217651f48534ca79c9a3a3c74c947d1d092dae04b8e1b168f018c77a4b2787f229cc10b8177013204741db87a50f365c741548031144a482c5a34a2584fa0dbc1c08a2494e70fe41db87a50f361d9c3b291d52e3a0aa410b84dd006204741cd825d0906095412c848f08ea0bbc9678199105a2d1c2e1950d06362c7467590f31d3a3ddcbd690be8553085c01883f90736067c1548ca71a3229ccb8e83b724162dac63387650f4a120c1778b4694e73464653819f042e00c408e83f90736043cbb69521033609548c085110a2a142c593809725b2170c5398077053a136c9e484f69a330aa40cf8658994f0aa40cf8659239209740b38c3899334aecbed4c559c7e39e40d98e949873067c46585cc96d717544654b47aeda0654a4d971c8cb3510c05c811b2e390aa60cf865904ba2d1c154816711952d1ea2181672e390aa6018821709ba0e0432c848304aa123c154892782ce173669e85cd124e070ca9145cd9a7a1732154c19f023a11d40cc976d259e1444285851926725c745bf873d055618ac1548b4716d60714848909f0e9239ea5b5ce8b0e9a3a5a5a3ce271c56315471942a980c632641544659833e085c018811d07f219642858b470336043cb8e91d502ee510c155922b0baa190c2914b47968e0ccc71a4b478cb214848e44659833e2d1c32c8b7f16d638d25bfd44322e65c725b5cb47033e085c08e85d50c8519660cf811d3086067c32c971d2886319a32cc19f00620fe41cd810f22e6446c593865906052d1e0cf80310f4247540878b472a42066c306880a968f067c1fc975728864722596ca7322e12b5e2ea8216944b2a6c5548a9f15621f0615f963107e21e243e047e9835e071c7dc4659aeda066c12a9365230115ce7a98e790386425a154d0831ce6070c7a74217806204745b587a10f361e94154971d0236045c25f82172a4245ac32c87e90ae60e1454e8aa3084e2aca2b9c61101ea2a6c554934d15622acc9bd91d90ae51fa69a690848cb3190c12e91c8899b1964b6343558e2a1c4c5a1421785525c740b3821705525c7408b810f0236) (ReplayFast.packedGroup 6 0x124412a8ac9023607ec1ca844f15a202641fc80d107a212440b3803101320fe406883d10922095412c825d023a190c11b8493057a5c741db87830f4a06549f88c38832b186c41981950332007401185110a16035405d8b03160a5d943d5829907e22714481820105a2385a166cf932eda06540cc82cd003a142c05d41fb823a2bf41fc809901a20f44248825904ba04743218af902360fe404c80d107a2124c419849104b20954018811d0c3a07ec5d28bd1089e05ec21487d124223e6c489976d13be0edc3c182f683f7046c30e83f9013203441e884931066124412a8031023a1e140fd88330c3a1e14bb189c712e62b9417bc4291c8907ee5cb8bad089e05ec21487d10902391208dc3f9013203441e8849104b2047455483f9013203441e8849104b209740fd87ed0236124c4198255046e0c4455682f7156218643de89cf131e1a5c54c85490ca62a9c2e18aaa85ef1fb41888833046e186455882998f7a0a5697e869283f7046c04c80d100620fe41e8849104aa124c12c825d023a2acc42c8aad05ee219a08dc3f9013203441e88491022f1e6cb6e410fa5fa1a52068c09903f6475414a80d10532045c08d810f023a0bde554878915610a564318764842f01b406940d1813207ec14a82170532045c08d810f01a2116c9928031155a1f7441c8aa2852b09744328496842f043c14c811702362e0c08780d108b60a6408b811b264a00c45b18b231726195442241fb823a00c499280d108b6043c14c811702360fe41aa957f052a1f340fd8b6116422e345b88b891702195418887c083f71f3414a8299022e046c08780d108b64c94018811d042e07ec625883505ee1c645c141fb823a043c14c811702361f340fd82178f0e1e445b941fb823a00c404c932501a2110c22d810f0532045c08d8355052a085c1fc957f0eae1f340fd886795461f74422cab110731f0455a41fb87f22dbc5af8b850f2207ec14f82f883f72c7c5c18b3103f62e1a41acb95143e2e143e08b908f9b0a541fc83552afe0a6408b811b021e034422d9325023a5d142ec85c50cee19cc58e934d21751d5e5a48b17168a2d545a98b4f169a1e4432a88390f9a1f044f38b5112d25da42e28b4a852b0d5414c81170236043c0688217264a0264018825d092e20cc4338a9f07f20474221957f0eae20d45c68b711712489c188829483f71f441ca81fa906b0fe4221957f0e261d5e5b28b9516a62e2c5c887d50e5220d440943558532045c08d810f06aa1d5a3e0c83d0f8120d6aa589e68f5b2acc55a883515611d960b384968eaf0a6408b811b021e085c01883f919322aba188c7890f1e2e4214ac9e10f79046e12c9754822f046c2908295244a045c53987a52e3a012c3ab429582360c4412e82948623046c04c811d092e0c4443191de8623046c10b810f0a42026424b883313b2579c188811d01a2110c99280310d4a190c5af8b872b5e1f543b24311823619ec14ad16b1195064e1f892568237043c068845b0886085c9928031023a0fe408d87a115e25d5c13e8809101620cc43288630f960c443b2829503262c6c5a48b7716e62cbcba482bf07e20dd4ba089e68ecb2e1c5a68b6f17062cc43c48729117e5d8a188c3f92eae014457895af0171064e08d880910c62194068810f08b6085c9928192852b2c645b38b630caa20544f389c922f25d845b082a51655064e1fc975715e2014405c95af15621e2454f8ab50fba064c54d411b821e034422d93250132046c24b8259023a2aa424b825904ba0fe40b3971d076e01443cd80bb05522ab45598619052a0bde422883917250a563ee90f28237230c0b5811a83f70afc3d683f12ec62714486920d1206104c0fd87cc82370fe410b80990062046c17b8273852a0a7c188411b873603441ea924307f2230c08d811d0532259c3b2810f08b64c9423589eb143a09cc33985c510d128968488dd309c64202139c3f9023a259c3b2827324925d1250fcb85164a19545ca4273828e09cc2e19337163a43bc3fe8b91164a2cdc5be8ba316e9287623581470baa1a7c139d34d04e527ae1fc957f0171230e14c839b01a20f54921896700625c7446189d9a53a5c724b3c11703c50a66068845b013200c408e82990a1a14640cc819d04b22bc49128117003a125c3d2971d2a2635243abc96724910a6610b80310eae045c14c49818d0219f47eb4967853e02f2468ceb50ada3c2a3eecaad1532195455a47c18f7a2784b5a4757842e00c4068845b2eda0a6692a971c84e742147f590bb1e3a42da087c0d108b6085c018819f021e5db40cc971d0a324952087c099021e097424b86a516d9043e0cf80d108b6085c018811d07f21d5c087976d053238d4321863704e51d96584957f24590a660cf811d0532190c01880d108b6043cbb6875716d90a6608783f92eae613c1fc97570f4200c440587dd2639043e3ab80d108b6085c99280312e3a0fe40bb804b033e232c08792cf055202ec2e6410fae3a0fe40bb804b033e0edc3cd876b023a1d9405d80b90a12142c14c8199021e259c048807313b11d960cf876518711d5e0cf80d108b6085c01881670eae1d960ca819900524a923abc19f11965c742e6873f80a2234232cc19f1836384a25bd04d1e8a06ac7c943d9a12207140d98f1e85a33ac40e08eee859b41347a281c11cd50aa6283850b0ce9))) (q (ReplayFast.packedGroup 6 0x38dcb1a4b93894a43625c6c47d024d0a765c6907d0a120084a9a90eb17262e3483e84a305392e5e2528e890a2a143caf689d71d392e5683e8509004254d25c9c4a3094a2e4c99390ab09c637925c9c021004e513a5c8c4a3094a2e3e62c981c971b1d448754acd83562b325c5c4a321852b360218acc97131e743684b7580260034894912d16e92e1e0248b8383a202e236fc003065a1b7a5c0c50d1a752dfe28e85872d152df61a98f7e96f708449674b79aa263a825bbd59323352dd60f6974296e72dccadc8f6e96e7070c8ee4b7185a646b439b4b6f9d1e43747b494d321612d9eb31855496cb07047ad4b638f66176a5b0d09f064641f25a3cb471dcd1bbe69b8c7b1882522467d46bb8dda1bbc35d88270a821cf25afc3d110421baa555c07305aa1bb217ac35115550bb65a982f505da4d5cb884b55ac4248c25a9c04d09ea2f225a8c0631ab920163ed879510aa20125a7c63b100d2d361bd82e5077a11fa5a5c7e110152d263cb86d0968b01bcc3b4b418c12150c65e496188b6116406c478f825e1124481454d8a9a1e3c4b08576966f0afc481484590c62112207c40f13892cd631d9186965f01248254b2d84b24ada595c3fd070a1242594c45907021242593c3ed08fe473cad24b2589ea493a3acc3f3107a04c4bae88b31172465c4e8859f0eb21efa3c5c78b107a2eea26dd4ef09b525b63d883bf12da168a591d50f01b52c864e48e6285a71cdc169873c8dab354436a4b1f807a0ca40584b1daa8a4c3a58dc6bd0dda12a40174b19888e0afc1f494fc924b1ee44924b17ac3a0182588c63323852c3e01f96ce8c0318043ef8646960b13cc371970295fb3f84b3944d38f721edc2694af9ad9e44bc8a541a9835207047ce4aeb8ea21962574d70d019107261e383c3046503fe07f861b0391100e20184050bc5259619a827512ca4922573c517005a115c22c831895cb453c0034ad78f420eda566c0e10bde15b4a3a892b126244a4456915b2ccd2b1e29384e32b852ac63ef927e8e5f0b0c39791f88ebb48348cb88130eba1682555cb0f041a008c0694aa3926a2234495912d262d2a7e35e8e10953713d4268c6a109a105ee178817b190e028c15887a524491cb62a0892b0e5a275a549c5632f0d29ce0e9860324f64ec41194a2f8642413250fc05f0a5a00e427295f0943b03ac0e8804f292527ae20a834f17d5278642e882a93bf50c4ae749ddab9e07fc2fa80e1180622724ecc4172639275e26f892b125e52b44ab867b2f2525ce8b18c1692cf1ea44ba4965a8e20ae24b1d1151e0a533a489cc4d235d23be03e86e709ad232e03984f3226d230e196926c916f446493a40d78ffa514203ac0d700ea0e2c45b82ee90cf02a447744cd8f1213344b287be908b10048f6483988ca618a1d5c3ab2362584a41ac04d2b56493a3eec6070cdd1f4642c84928f9b1e6cba34143828649123d5c86309251e3e09881568f0f04c42a680fd0b4246cc0ab4773803a065a3b2c1e502451c662478cb2896f1384b68444f89ba018a1cfd12d2f31094637a853912a106266188abb1a0d02461aa8773096e113c1aa80970122345c02680a7007a094464681b10bde0624a048d271a0e0cb438c425198ae024468b804d073a2fd4a048c9b1a0e5774447912d04a2561c5f18d1c81230134251839f07360e849198595183a04a4048810c86ab0d54026844f012e1d94986936b184e315c6378d171a0e34740e19649111e2254896915b2b0e07ac9f08d2d2cb642421aac44f012e1d940b88e5d00ba013498684f527ee2ecc9b586a11526325462d8355111e582c6604355a25a0d542968cc101920cb40f58ad9070a099a1aad12d014e345c68385ef093a14cc898835512091d969b5839d074202dc64d8c5718de345c01d95dd111e44b41288d1d2af2341ca7195871bb23232128d12d04a253aa3abc20d26a91c66822946c8daf17a433e94508d2744bc61b465999aa309c690462da25a573a30fc50b0979187640f92c48be31a7c92944ff90224e4a1e6d5410aea550a17fc3cd07820bfcc3344b78be232da240d1b524d9113e9f68c40860f0c1c06d44298d025f4a208c03301624d0427f425180ba09421ddc39b07422fba1aac6f306765bb2188c05f0a5a02c47c69659292d0bde02f862c85a301c404f42cd9fb626047ec42af894612a436b4299807e481c25a42738fd64b0a10bc2af042e38f471581a11c91095602880b8842f085c8e08e22842f06e40d38e2083f7011c05c4099807602620ccc45b08b2085a0cac4e100c505ee178817a832707fc83a417b80964b8404f411792c63ca2068c6591e1102660e1964929a2042a018c03101320fe406883d10922045c163816704e65c7208bc3f9013203441e88491022e059c8ea411b93fa0dd44fc411787f2026406883d10922045c1fc809901a20f44248825904ba0474321803103f605ec575803115d2046c0188acd07f2026406883d1092209740188ae7006202641fc80d107a2124c248823704aa187c41982590326273c4c786970ea20b340bc8167096d05ee0fd83f9013203441e884910236124c4198255032a187c3c784290fa20bdc4ee89d7139224340cc817b01320fe406883d1092209545634199889e10420bdc19324ae0eec908817b156d06561fc809901a20f44248825d16020fe404c80d107a2) (q (ReplayFast.packedGroup 6 0x1bc625484a50de1111e4fe8377088e145c254850f094a284460183ed0f0a095c41994691402107caf5479993fa280c1bb86591426095c3da84a9094e210c40f881b0f021a7c12eca0306ee095c14185150a1200b40108027005621ccb9f825d0f32283c31f8a070e4e1864839484393fa280c1bb850f0506145c12e873b28d2280420f904c8f7f145c0168c268f1b0f9c8e28e628917129c25281410b65091e0168021004e00ac501973f048e27ba207ca1114020fb43df8445083e103a141cb9105060bc42458a128e2f1c5c4fd448b894612641c0c71314190a0e141848b14210a16010802707010a0e509828304ae27e41b787bb0f0a21ac3c682848507122c1418a10891700840138b9107032fac04f428384ae122c41989f906de1e14bb189cd11d20a0c1c089fd057e0a168e5808117210a0e4fc802d004212944fd8283000658c415a82bd058246b4507428384fa0a0c14289ff2fb628323c6c4a9094a0afc16089fd2222283a36cc4a909461e0c3c687850db22a0a417c04110850eee1dd93aa879f0f3c4174a5383462dd2528c0392d5d292e22e87d08f570fec3d5453180e648521afc35f0a6128ee27a9594947300fc259444d8a7a2c12213c4270899286634c911e93eb013cc1d429390ca0a4a422c795108923be29e88ee93d3117468a42578fda095a065c033019527860198cec929326ccace48ed806a5e3a466c0392d7521e629989e8909300ec4a4484386524482417c3c72c211fae24d88788f3714349634787837227d2008c23700211abe198938e8ba71ecc47645cdb0a243a2206c037081916fe0d088cc8b074cecc174495837e609221ccbf52ded09ce3f795f284bb12a425291f084af210c50882730b92097420087b304ae1fac61e8bc9092a0f2c22e92c30f2e174c5384395a3721cea139c25704ba100414e87eb14d2117424a425d872a0a7412e8a67072a09cc52584390ba6296a21cc3950b7e297c2e48a5d187a12b45319737185a28ec2eb83e31432020c3c3438583fe3e0a139d1b714cd09764248a6084af095c12dc3951405095e52885150a1209cc2e4825b0c8e096c015802104ba048c28480bb0a2a095c0cb867b0b9a286a139ca510fd61454253850f094a0e141e983cb08ba116c22b82731502296451c86750f3616cc5298a7b084644221c2c38514a210042494385870a0a743f58a69090629442008021004e00ac21c89e1105e29b4357858294db14542878a57842a5daa21cc51718960e0421c8385853a1fac5348c3d0a2a128c0168021004e00ac25291192356118c67082112126065c1c282590136295c27b8a6c94d321245404a578fea42443f984df09ca37a2528ca111087210c14e4a3d858627f250dca1b04b627ca50dc02d0042009c015973e9097115c8e847eb853a1fac425490387ea115c24a42738a2e14541ea845704e5212e41d883715151fae407829d1096240c2e48a570fd629d45288c3d094a16fc2e985d714f229bc50d84ad07ca2a14b9b91b9147a29a454447eb8b920e6c3f54a75906e0a72534c083098a1e1a52bc83714e9240e41b883f14fd1fae3d985170a2a008401585d70f364b0c3f584572c32321a425c395053a20dc5344395853a0e544078bac872b2e2c64c8a8d053a12a425384a514ee5cdc3cb91b9147a4674544884b07d20dec1608a570f5e16fc2eb8395088a29e450d81311206239417385d3172529de64c8c3d053a2a1442585d314de12b42e48a7494e329c454384ad14ed2e2e5c5829c9097212c4298a7e99431d3c32c4b498952128c5a44c9990960a72533ca6705393256c1a82b4990f048c3e64c7b8a2e143c62dc4592409312e016909298831d343a190b2987b0a742518c398e9a42c25c7c4a30042009c252945b171d30b6534829d094a299c8dc884914ca298426285bf14bd2e4e5c98a6e98532b9c2494c2788ae0c625f7c7b50fb64b0a5f5c5d901352f2628b8515080230b424a4a6d94da21245374bad9082212c5464b938106286a533cb8b14d2210c5334b8b909e212c5454a7d909e29f214ec29d094a2e4c5f78bad17152e560fb94e097272e545c98ea0972f1c24bc44b93a0fa0c9c5e489fa853b2e4c5ca84a3184e39fc58690eb09462e546138e7f053a2f2428b802d1c3e01ac5cb8e97185259525cbcb95184e2e5c71990eb1c3e128c73f84df053a01aca0f8e9d1792145c284802d29d2162c9b09532972f2e5461390eb1c3e128c73f84df053a2fac83e8b97179200b402184b30d825d44bd38e609853254c8969414984f2e2c14e90eb09be018c5f5907c853b427c5ca829d1ca2309c0d781c11f0a3cc40e394e9200d309e5ca829d1ca243ac2518fef17462c347654c1d8f46281a2fcd12d126e17e260dc06b2965300e8f8873a8de30b2c3784be3941e1c9450a4bc9894a43648758be306362f245f5907d0946430c5ca88b11d412f265ca829d094612947288ff51fde2f24a8b8ec897c70a7480890eb17de0a7484f81bb18062f8c83e4c03863602cc44789370a2e128c28784a5012e300c8558de517fe5ed486286dd26e1300e2528bac97df2e547504beba13e0a741b78be388e6125c5014b95972a43aa5e8c89d2926227a520c41d083629025cac75117292f2614e84a3094a3fd426f8fee9777280c509842f13fd2eb69938062974b004c1454ba389be) (ReplayFast.packedGroup 6 0x29ac52a84510826243c4f288130e3a1c948878a64823b280422284131222243c47f89e5023a27fc1f0841b074d047606a803115e256bc1238a1504ba3f644c088148233096c06a80310f76047414e811919360a4e5f78870823b1eec426811c823300c407f80d5048e04645788a0b140620cc01883ed0482281c4ff925713ee1e244e3967911fa280420d83a901ea07a212dc0310f2a096c5088a0b053a03544288a0284b703fc12d828980621e844ff425b806207a43ca8a1101ea00c4419879d0f060354731878d07ce271c13e88fd06720ea412d8a450856298a12dc28913f503fe06a80310946008401580ff048e09a412d883305261e0c3cf879d0f2a1e84a618c67142e289c5168a31144203f479386cb0f190a4e12d80d501fe091c1348c9b006214542878bef141627cc50a829302ba499c65142938952129c149878084b7282c087829c84a70354501411d81aa29f4530410f81aa214c50140ff81aa00c428a802d0042009c015810f02f25fbca528a0313e65cfc122811d13fe0f84216811f0f061e7c07f8a06823f00b40158021004e5cfc01885150952129c2878bef0f022854933815d21350476016802b0042009cb9f80310a2a12a4253850f023a1e845038bef0f02186c50a926702ba34d2087c10f124e27ca087ce3513e5035612980d5006200b401080270056281c12d8237023e04748ea83f5149627bc07a8a1515ce1eac2498a11106621941f9973f02ba1d6450485b7140a152408787c2823f096c01880d5140e1e7c08f8253004200b4013802b055e18c4b9f829506da0f0c6144295805a00ac010802700620354503811f0f3e096c15786312e7e18444ff82371066216450a815d052a0dea1b6c03101aa281c3cf8253053a124c1e0840117de284441e8a14855f128c01084a70056478c2cc425b80620354503879f023e27cc1298509004202ec25484a7092e0a4c14287810782096a142c3c907aa1242129c5090042047c05d80d50062145c28a84a9005a129c013850f00560dbc129885910ca123c32c8a072e7e28544f9879f02ba0a4c3c087b72cc2499c14242938a2a00ac3f08801033638d2129c29304a60a7441f8a0a85270dbc32c803106fe1e7c5f78a1484b31ecc50842538062202406a80310c62281a08fc0310526282c1c0825904a600c41bf811f0f3e0db41c18863055e284407a89ef13fe28044fd83f308421e2a157c03106fe1e7c253880f04a619ec28b84a9005a0e743f08781055e0c4a1c1c83f0539096601880d504b1094e01880d504a60966503811982320962129c2530c320ff45958b290f7d0e0601880d5142a21643ed8b4f140d0dfe06a8a0684b31e7c1b6425384a6096411b8031033e03545038a1b13de27dc08f879f06da04bc4ff80f507ca055445c89d106f620cc41f8b4f0fb628521bdc031053a398c4318a1086db128c253863b0b310ade25484a506f61ba206ac031095200b401084a7004e00ac15b829d06da1ed43ed845d01aa5cfc1c0884d0f021e5450840d580620db408a89f70cca2824099845d056e569c32587db0f6a035425484a707021e043ca837f14210e061e0865906de124a1b6c2b7053a00c450a883b108a284215bc0d5006212a40168021094e009c015885910ca218c50a973f14220fc43c4815d2b321f044fe8a01073a1f8418289fb055e1e043ce871514190abe50a802d00560084013973f02ba145c28a850f24ce598425484a5221e0a165f18d4482bb05741c040d5806212a4251802d0042009c01589f9050a27a43788a1517c60abc419886510c65cfc50887890f7a27144cc920d01aa2e2450640d58de2283c01889e9142a009c287872f23f227f41de838308b20db440b815d01a90abe018829d1076469c508428593f20dec63d828507fa1f4401842858a2e12a428784a50706300a141d3c724ee41aa12dc3cb0921095e6ed87fd1bf90576325865109162822018cb910062096c12b8021004e027c04d82850ba9046e15582ae8063057408d83f5050612441e980310ca9057612b811b17220084013809b02ba00c2143c0611dd1046e12b811b005a008415b82870005046e21a825704ba00840138b9101360ffc5c782830922116408d44358506413432a8691142627fc21a89f28bab17544394691850641342528bbb165a0f4463d907b235a2cb422e8be28cab095c30cc021004e103e04d8b90850f095c4fc89ff050e28321c0c65513ed0dee28b8021004e143c01584a505a62c6c39b425d93f20dec50142579426095c12e871714250976151838084af095c12e82c70506532a12bca1304ae2d241c04257881e284c36c8256881f097450983050e2d095e12b8833081e280a223c0611bf5109e45f8e6284bb143c28b825d0e7a1bc45098a1513fa283c41b922713ce26744e49767141a2d245088e6313fe0a94157c7a5055d0976213845d04b6208c12e885b1426111c501425d8f6a109c1e584a9094e117412d881d0f022084509825d13f9109e1418a1304ae1e6442f885d04ae20cc3da8027005a008401589fd2e7e28443c288310de2109c507864b10361c9c3de89c5139e26644c79767141a4f1c12b88330952129c69386910f02186460e48318a2e12a428784a51805109e3c282571066128c418946914021bc450787bd138a26644869767141a109c4fd82a32fb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17043ce886888a31144bd345d780ca17f4494869b0bae50ea30cc03700ca12744a98397094b254c25289370f5e5ed22ebc1eb0b3603248fd96448bab1edc9fc45c98a42580228bc6532011145638e852709c632a46529003094a152cbcd8689201221e4808450f8a8217f434c94ac8a1300dc4aa895312ae24b444484b3096202241408a2a899b013c0ee9536896b06ac4ee44a98ca65912253c4e30bf2254a213c427201d1296054803700ca149c271849d12aa254c4ab912d126e222489895872f6a591404482c308a604cc17088d9121623244d186e10d622424b4185ef040d128eaf690008927000c2228491ac3a43fa245d2ef088911fe032912d126e31447ef97b488f7207c5b844618bfa16e42a0926680eb0cdc1ae854500e9116628c928488a31cb4224d5ed201111163a88fdc886b17f4af4415590fe0552218c4b30bf224aa216c1c7211510ae2f283f10bc5109e2b08ff2884315046a8441d804203ac02b802e8733072cbb64397872e0e6443a441b859646b2207d411273d100639c86d50a7a1af21fac1ff0a6e06c4a7043f38c1a4baa1f8c7a326310fb62f789da87d30774af3860302150f9e01c84b487cb158cb7143e1a0ae0f2e0308ee482170084075804f032e4ec4119939b28650416085800502090f0603585332a060014a7142d587ee0a94bed42cf80420b3c16a802e877b008499c92a110590ea61f5878f136d0e9e271914287071e5c2c696e287033824a928e0286ff068c1bdd47319010de61bc81a324250de67218f8286db14ccb879587226207d49a9430580e614f427984d4857b4dac83842b78e024f0c39d83671dcd0abe9fd9076853b5ed45ec926c852b1d4482c4293865628ba144c1bb065e02ca12ec1bd1729096e01e94e084b31ee45b142538e8a4302123c64f1fd509165758cf082bb19f4aad411f80d65bfa08ed0e521e23c448058d051f7d046e1e39304822b19643a88d20821f118418c40ffa1a643ec83b8f0f1d320c9c1a080d5807e5332018d09109be4232016cff309be3fea015c74530a1009e9e3906c804300b414e802701aa00c4010802b021e280c4ff80ff109e045450889f70b921e542eb8a0717de27bc09383cb01fa08f4ad386a118bd043e018839b0f422fbc07fc02d053a03545018841142900b601380310a2e12a4253850f1066215c129802d0dba1cdc08e83ed023e0e6c3d0810f142a2f8c22580ff08f635343c087cb0fc2204c50089e7083a27244fd95a5023503fe49189c904a603fc08e410f823e094c01880d5021d047e013803110ae285408e802d0dba094c013803110ae20cc225811f06da0a243ea89ff17c6109a08fc11d1066047c4ff815d1642279a0aec253089604741f6802d0dba009c018885710662f8c50088131cc62ee43ad89c5085626644fd86e1060a28f208fc2530896047441989ff07da106c5dc411d804e00c44308a10821f0974ad7836c81ff0fb441987c2805b009c0188857056e283a013c0d5140600b4010802700565cfc08780ff0062047431d8a070952129c14e8803100205744ff83e1023e106c500839d2cf246743c089f7142a1ee43d98a09099a284208fc03101fe2004401811e823b03fc01885150a1227cc320879f023a0a74400815d13fe10b408fc11f1cca19620aec03101fe200440184a9094e0e6c3c083c915ae05742c582ac82bb14542848af123c1046603088d081ff03fc08c802d00560084013973f01aa280c28480bd017600c4429829d136605744ff8af12b5e103a0aec0d5140600c412382450f2a0572123c0210a1202f4144841b1cc9057606a8a03006212a42538659209a1e0420d87e11401046606a8a030062142407f836f22ca0964ba28809100a1e544ff8833142a2d2c405844b14021f2c08c40ff81aa00c425484a701fe0dbc50182590f661e5408e829d10aa285432c844b0f021f2c3f08a01023227fc1fd83b5048e057208dc11b1419091e1788b9082bb129c01882590f2a047414e87b309520dbc32c8855142a035450187810f96112c3f08a01023227fc1fd83b504fa00b40158021004e5cfc0ae881513da22044f388e713f20e3c1f4911308fe0b944fb8247057a20e212cc02d00560084013973f01aa280c1b780311422214414e824513fe0e6c3d08292848b03545018a1107da21440188e6313a22204889894f13ee2804b3c89f3048a10b421841198836253c848891f0e8a5d3207fc0d5140639d407f8259023a046411b825b051200c450087e12cf22d2c99e89f70f2a28342248b2714210a26500830506ee27f212dc41b051200c440587db023a00c407f8259067209f420d8119046e00b4010802700565cfc50a815d13fe5ad457895af13ce27b44f789f911ce22041f58b4c84b300c41b682590f422d2c157425986da0474018904d023208dc07f8a4104b21e545a48b4b052a290a12cc36d01aa0a740188659209a29044388bef0f3a096414a8a4504b61124593429588561c54526425b948659e451a4259949e10ac5234119823204760878a0a8233046412d80310952129c08e839d0fc209643c0411d852a047412982af06db0de44fd42afa09a27ec20e8a00852b035432c80b719362624848411d81aa0a744d980ff04b6282c0f480f503ca05e40188517095200b42538bef0f021f2c19c827d0632035425484a5023a) (q (ReplayFast.packedGroup 6 0x47c08e890d10bf217c001490d8e8a14844868751050e45ac4879577197e35fa487d7a7126a223426f806529ae32fc75b490d997e3b5a485c1d50bfa1a64a1a9445032d10c602284df086123fe161899523761b8247ec1dd29cd11e623c907d08ee4132473c5fd0a86146a468c74b1b9d20ee701936b21751456704936b2181140e6be936b1de9047e08e85150a06047c41d88d111ce39e443f8e9891d30e945ae48e786a61c045f388d98e9a3a82468c11f3059210e19587fd037e231a41dc11f0aeb1d1474f4515823e047428180031c3614546b480973059145670d8ac71076254c73789370ac25ed474f86dd0a29140e74a811f823a047c28188430a3e23442ba87512aee413443f90770f564f1a2bac11d0aea147c3a895771f2d2346421811f0a3e1d44abb98731dcd210e281811f023a000c42188d11dea1d4482c908510fe42ec3a68745218632ec86048d1812e61d20a2c5ab028921967678097202515d63458d050aea3204aa3984a8a07047c08e85030006217c85b851f0ea255dc838485f8ea21d14035852709be5e9ca0f892b225a24dcac391312e1e5a14b0781f505864434afd88f08a07047c7858097098b1d44838423980262e6a08fc11d0006217c281806b0472210c6128de11b42147c0298ddb06561d446e795372ace0ccc03587ab283a56f470186bd031a07dc08f941f098a2e82281c0030a0635f4977983290874f6c4214503823a12742718065158e20ec01b895512a6255c496893711125ed404497a7117e1d1428f92970d16234419587fd037e219446385030bda17ac364839718ed23467788ea3213922fe82c92ef1de9217e0018527023a37f42718065117e3c2c42c941f0e8a152c3a690ef21ea19ec87b88790a3250ec42f9284917f1d449779070917312ac9ed849909ee2bd243fccd32a8e5b7a11ccac712a644b489889372f6a0b0c3d784e30a4e59144ab888912aa4a5cae381f103ea01aca0f80a90d16127401b965729b60e5c17082392a0d17561ae85d490cb1ff493e44c78f5e1ec4263486190121fdc580485f8b3607acb2291fb2b0d21762a0967f24cd2166271806b283e00dc0548527093a254c4ab912d126e0e5c44491312e1e5b54bda96452cae1ebc16182e11216268c4b7859f0ec2154c82286e090a30534a5b484f89be019401c91ef2f6a02244dc84b2874f5b6c25983a722ee2212426c0610ea23b8a422c01d2b59210e26f9655008a5f5223cc47308f1210634f8aac907f53cc24a483d8a8259848a6851a90772b1cae083a6826f011c09b4815837e069c6cb43f993ea4c4c1fc97568c9f02acadb449389ea207c94282a90c0e1814a82449189ea013440a44458a821e3208ecff3088a124408e445988b22f9a08ec4450926025c08e864f1c9a3b2427a8b8126d643fc0019003007a582c447912d22620cec41c8c670e9a20b48088be7201120e627a94490b1e141c9158bdb0d6a2aac20d919a906b06ac7c147d38a82149c0589219111e19ec3e9482d814e20b2418c7fd0dad20b65cb86d6903b0e943fe881b956605a455048178a821eea40ac58f02d648ac0518dbf054a049a409c4f502d636fc92347e183d60cec979402180422d12300c0210c011f7e0108b1c8fab008457e47d180422ac23e5c02128651f0e0108834828700840a147c1804256aa3dfc0212d39023e010808e8f7b008478c47bb80424a223d5c02129a91e66010923e8f2f00843ef478f804258323c6c0212a891e2e01094fa8f0b00848a4475b80425312153c021054d146e010851a821b0084086402f804200ba327c64f0eb6193c7f587850f130c9c7ee478580c240cc3a88ec48eb722c47f54759a01a401a348d6ef3011193e08e8e4c891709d4abb850d06662e1c3278021008e4fc419a873f04ea02f496e850d231e512c22f87670eee4d5c36892e888a3194c264411d823a111422885212aee36ba224d4312909047608e93ed088904767f98feb09261a44222811d091602a426f875906665874abb8b870a0e142c3ad878508925e9a3c2c4df1e4a18847e7475b89be1cbc4eb987e8eb3124c222811d066650741a987012aee56f42838a9e89471af43a0448b9fd2122cb0e8fcc8917137cbd3872f0945047624984450d22122c7f98feb023a0cccabb8b870eb61d6417886af07211d6e285850709be5e9c3a295ed13ae402a3acc7451fa5047626f87591f0605743a2811d0eb2137c7c187451fca2b3479795770a0e142c4eb97a702ea3f4a3acc74520091916322969f10024654320472f89be1cb4bd347258e0221e238bd1870bc91bc64a9912d2e491ba62b686228db35724bcd46d582d627d2348c48b1d91199689694848cab1fdc34493092c11194643c907c82bb07fc0ae464f8ede512a18bd569062d18c6a1793d08c37147c75145178bd219f431244939b5e11467f9852709c6111424980370e8a403c2288e4d065a582c14e9219111e1b743a6912d126e4044b22861b1d9211fcac3881f0a2d186e80785158a8a2f6a228cff309261d14807844500ca149c271849d09163b243a6901108a23fac28a85d720121a942c394351f0608b4a42950b113e44b4385893b12a659142a583330b362e742e0d1192b791456054900f195609f429384e3016e400c28a86190a321bf437f854b2f3619ec8049457103e50ec58494cf0da6) (ReplayFast.packedGroup 6 0xba475a8c7f2b6a3de21c5d5cd07163ae41ae8f7c82bb149c01c849d02ba2a8c79596db09662794383864e85631d1432a8051025627b419b89f305e2516c01292e105621e948e3839093e758746c849ed825623263a88f488cab08dc293849d09861954a3a892b125e44b449b89570e8a1d44bcd87750e5a081c76080971171081eac391312d0a583c22982c30266081cafd88c88e5b018475d8f990e5a3e523bac56d015617bc60681ad0e121c1c5b34655825627b4791865502561dd232ac7450bde0dbc095815d13e63ce479a87451e7a17bc0d9865519763cfa4f9c0ab0a4e1274bd3892b225a24dc482958722625a1437b81fd058627be8868edb0dc127b609589ef13da1d4478d49ef80c21d4475349ed8e8a04ac0ae875113d33ccc7a5872f1e8d279e76195a91f81279644e893904851126035844893a32b34826412b825614840ee89d1009e49bc09549e393c64a746da49e38e8a5e9c6e895ed0e5e37324e8d29d1391273e29082049393130c445c0ad00890816a9882052442222a4e3c1cd25ad0e9e39695ed1b9904ae05684c3009e04ac26e802103ae0e9c0b18b2f01710e9e26e84c304263162095c9c7074e04ac05684c3004227240eb9175137e147c27b8ef5210a2a9c0c381b31f45271e09580ad0986271c01049cd86a656f488c8738874f0e9c4e4c12b015a130c0108bf7216d0e9e09580ad098600841d389bf138f2fdc14a43a7815a130c01081d7009e4fbc05684c3004204ac1d380030ea2075ca9c9058874f075c027875119aa335c82c851f28c21d141d3907b20ee4ef443c858f02ce513497387a502490e9e11b806b01525e6c4a98619225a3784a42858f02ce4f146d0412b874e04ac05684c3137e00821d3c3a70989271619a8002874f0e9c0958b0d015a130c01081d70ea25e9477349bf83ae5e921d3c12b015a130c01081d7074e4fc400143a798c21434283816303ae0e9c4df867b0d1209a41dd848f1a9d26fe293854b12aa24b4bd343a78ea21d14bd3907b278624aa095c0ad0986008426183a7025613124dcd2df137d04ae261812b074f3f1c45c412b80c2243cc1993c703ae08dc1d380030ea204aa1d3c71d01521864bc9979b074e1cbc83b43a78072287c1d3447b8a8211ea4dbc1d7284d265630c979a8ca31d34328498f9aea01846e24989ade205924a7c32503662d0a493cd810b3a35ea491d7a70e5e57b4837412b8e0201ac02792bd253a4c741b285070e9a4f0c095907d110a24ac40c958301d64632378d5ed13ae41e21eac67b26bd008602283d500421d44b0e8e6e80435874493811d129e02dc378806b184a01443a88cd71f2e0cd413a92c100424134150887f25ba41dc49189818a3e1eaa378d31f0de22b1cb2a87511b89253eb0e875126163b9a493c11d124e253cbdf84c492df32047dc494fac3a42dc26f806b283e1d443a6906f0e4a41f2493d30b1e15217e304873487ab01141ea8575023a217c3a287512f7e41ea42fd4bd00d61c14612874510bd248e82c89e31e91217e345806b2182217c7e184df13c6556ca0f8f7903d649cc87d490f8ea23b9a42fd0c11e2a137c4f18d051ef207447e1484f807260021eac045023a0f5474f801130590f561ea851f25de018412943d5a2ca4f1a1e5c3db07aa08ac93543078796356208fc5450f75011608e811f008a217c427852710b2138c03287511cde0c1c70d941f0e9a3a642eb8ea0860f000c4278859006e138c73e85870a4e12742a2835d060e3a64342977923de254c0a3814d126e25c471797b500ae4a0c36e8e3f03de17d4bfd86610de66212183c5450b0e14742fe86992a6631ac94f86fd2a5a4e94b1f801b060d22fe2a282098a3a0822454d0491c5d213e05b884f0cf61a3c3428ea11d32000c39787511c3639bc230835d0a1a2f9a427c4df0e3a5e4c4aa8953125a24dcbd3884f1c1e01aca0f955b2c1e396c0f5859b0bfa150434c8670909f5e4c4ab888912a624dc4aa892d161a01846ae836f109d217e022857490b339f49b58d68808b047c02288588797180c3dd40458a42047402283cb00d6243c42f81d50c0622a402985872c7e4a7c323840da3121032454d0bb283e4d2462c485f80d60474aa99587113e222442f977709ba507c41d97c522d63dca42fc06b0a4242eca0f875118b255dc8fa43cb823a01142908003121e45ac1e5883b0a06151442f805326d65ddc2c3963f1b1e1374bbc8955117a55746d081d50c06191c28d86fd2a59217ea5d8de0879745ac3a888bf00a65ddc2c3963f23121d4404085211caa0f2c0ea8603286a191c206c6a526890f2e01b8751081a0f2c34291ef029a1dd69778eb4879701947de83cb1ee510367a48f97209241da1e5c77511521032104c5fd0f75011642f84df016e45ac00180450d961d44bd39801125e255cbc9867b04120f2c4918ab925de35ea491c75109be0114365980107965e9c49a888d00ca1dd49778eb2841314842fe878f0a82499c23086f30dfa1bfc8ca953318ea1fb41958208923f16cc2ee490f8a422436380878e90b3047c08e890d121e1d1442c490b86560e940db8b3890b3000c28a806b0a4e138c42c8037283e582433d890b0b0e43eca1a92931f8655047bc490ba17a4a4c7bc908729ae55040a681b7110e3e94a4a808d03d6242a487c7450ea241ec9778f14921b))) (q (ReplayFast.packedGroup 6 0x148403a9165030e04aa1c5cc692a6d061e05f80ad0986076c022412b80ea4da405f407580ea111c03a84dd2eee02fa03ac075098604ac08e838b07c104ae095875100ea061c773412b817e148403a81d5253a04aa1c5d84d017d04ae368812b0ea2617438e84c3015a011411b80bf00ea4cec0ea860302f2148435386410e9a158c83e84610de2415c1c5892b2c811bc62b195ed2c824162095c12b0ea23ccc3a289228da302fc03a862183aa45f21a3c1cd288502fe05684c300420d1c05f812b27e20734028833504ea02f428686d08863510c0e68724868f4c7c05fc347086202fc26f90b6886302fc26e94cf0ac644543608347015a130c010812b0c4245f4585819f22ce0c6c7b78fb90006425c0708041272a0e942184621817e0d1c2718dfc868f02b426180bf00420d1c9f6836f0cb2137c26e812b0c42025c0018f5b210a1bc40e68ef51f46134457b90ba8de3071440e462189be138c09584c31b72362c51283a506561ff419987748c3347ac77a4347868e02fc223c4df052910c608482d9115e238c0034347825602fc26e94cf222a1e8c1dc89ed0ea241343fe800323165bf205fc347017e01d405684c30042061c0e684310e8a509c7864347888e10c41a380bf00ea02b42618021039a5e9403a81cd030e1864bd38745126a24bc3a6888d12ae5e4cbcd867b0c42051c52889271afd188613082690422123c789461980ea061c0e68eeb02563aac19581c52e29111e1a380bf00ea04ac05684c30042061c223892f12ae1d143a6979b1dae3b642ce8ed2888f3b3ca3a8ea4886302fc03a80ad098610c40104347815a130c1a380208863061c487434780ea0ac60e6917c817f02b4261802100ea07341588447068e02fc3a297a51bfd02fe03a8347088e08dc0bc8619086204ac15880751ede00d405f46198e8a410a1a3c44700ea0ac411b8179068e000c218874500ea07348be97a51bc50d1e03a81cd22fa08dc0bc812b068e1864218c7450861186601b8075017f149c0e6917d066602fc05c850b003a065c0f5840705b21d143a695cd21890d1e05486190e8a0d1c79e46198e8a40ba223c075039a509c1584431af4e24acaf6838a868f51d4310838b1255081e44e8939040d0ac63a8985d0ea20ac4838871d00ea08dc05480030c321d34bcd907d0b3a41da158c075039a1d441588b0b245a372c18d8fd50256361c03a85270e3a10c42a5895512a644b449b91312b0e5a1422982c3068e23c4826899d0ffa07148fc88c688631a2433e907d0b3a3732158c2b120ca04ac22384310e8a1bc2218cf411e961b2c21846f180ea374482d8ae328ea141c28586f085631c744e482b120a9272638e8075039a04ac223904d0ffa248c40dc3a5038a206a491cf4113d2222eaf697a6888f02a403a812b1e66404c6da94750c422b8c80d85070a16275a1c5d12d126e081a03ac38b00ea1d147e1407580ea587422340758986222c223935b00e9142635e89cc888f1d447cb838b80ea55b41c583e1846e27221c5c0750a42130c08e81db26b201d41c584c322fe04721c5c38b0ea20f842238745050d111e2238edc87c30e2c03a84c3023a1d4432c85210a120f848d4928d0f1e111462986fd232914264f38751209a06ac1c58075098604749a5898f03b614847518edd0a124a74766450980ca03840558527093a5e9c284892b0a9644a449b84a92a290e2e4f38075098604743a8838b124658b483b492381c211240d5904c8717248c6fd892313ce278c01a80e100ea130c08e81db0ea214843a2838b253a407a491c9e313ce038403a84c3023a1d44293904d124606ac224907693c701d4261811d03b64d2c3a8852113c637124f3c075098604740ed852126b227b2491c1db0a4246a42a085d70fa2487a0aec009271901d603a93ed02b91876222861c82bb057426248b98a821eec380831680eb01d40ae90b68cab102cade415d8caa4fb40ae484da5de35da32ac0751f46057403a812b0caa1c968b2850d066e014413a86d1a8961d9c3bb86d112c9195642680971dea19540018041066601ac392484d8caa3784032803506661c9624e85ef0caa03840d6872502561d14843902f06561ff41d2877595a605a456e472586a61c049ba465582563d6a328c6ab0a8a0da4b1395d92d99174e345811c85d301040e2831d074a2e9418e83a5281505764f68075015a130c010875102ba3e5c174851f1dce1d14751907a85d32bdc83b874520f61c949de415d9f1e1d1482d815d1dba1514968836720ae0364bcd81eb204e25520aec74520b61c0457b865120ad039e1dc858d0f4a2c2203ac0ad098600840ae82e90ba619543a291650a1a141c0738f0b21ea598403a465585d2174c8b2850d2886057409587450caa58747dd4655833e195407084490e9a43dc87a887921dd1956b0e8f708ba7057426242e982ba3ee40ae85d305d2130c32a872d9e16025c6fe45d38e8a174a32ac0811171174e095815d05d23dbc02180e106de000c1c5c06b01561274bd3892b225a24dc43a958722625a14137826d03fa27ba174c745109a1d44158d019124641ca0aec2370a4e127432a815d28ea24ac497912d126e255c3a687450ea21dd4bcd86590e5a081c4f3848f0ba63b0403a8fc282bb04ac7918655046e04ac3a282b10ea21964464833702ba0ba43a6838a85d3) (q (ReplayFast.packedGroup 6 0xe0604b8ef0853b00841c084c3023a0dbc264829d0a06376c31f865b9c0600f4058888f225a561c0f5913106761d143a68e0908b2382a31fc1c7007a132c0584503807a02c4447912d2b0e07ac1b786590a4e13d426893e10a06196c84d84f527ee05c431f909e8cb7067c0e188131ea518fe2f4867d09ea22548ad888f12e21b5c31188370ac6196c915859b2e6e1782281c0b10a061d3487e4503838e132e416888e899300f405880210702130c08e836f0cb2149c26484cb0d62140c2718065292e486416c86890e8a18fa358c89112aa5e6c2718dda899700f405884c3023a0084265850309c60194a4b82d90e8a1d3431fc63f2b523c54326ccbb1e2d18fe78790fb1a8643f2281cd7d2b52380a265c1c71122255444a915b004219f4bcd86f10dae138c70587ed091e1aac4398aed2e8a10bc56f44c9912a456c1b78659012e13d42688f0f0cfa17a42168ef0870313241c042d786de196416b438186de1964261811d070201ac01e80b1111e44b4ac381eb053a37f427a84cb09a23ee4a4290ee899734e41b78659009a13d40b893bb1b7e5c144f54381807a1cb478595a921de0e04264c329212d0e0603284e3014e149c0589219292e223c34182d9126e43dcb228d430c9a0adc87a42dba16e00f416d95dd111e44b46278de1012e3bd4898833b19a642ec293806b037a53840f587450e9a430422c90c285b70b6c261811d007a0dbc29380b1111e2244896895507023bd4ac381eb099231644638de0899302c444a915b06de19649f090c30d12486426e84d121761bc4842438186de196404b95a918b25e6c85d4311837a1ff41c983e112010a7627188c68433138c0538527093a33dc44880af0c2a2424391871f226247ecb6841558042130c0aa811d043208bc14e936b2c16223c8968cd32b0e1d3441d81eb1c161d144948514853b00f4a718fa3045e3784035852729d23d6c0da8b5529c207ac85d874d0e8a430c49490c08433149c2618155023a582c44889550e9a224c444888f126e0cb401082190b0e4dac28e80b7007a0c4427180652cd20a74b2280870e8a4864bbc86dd0b36051c33d82ad0bbe0e041a98bdb0e721444402863e87033c548808f7921f61f142fe8543289a1f7a188c4c30a06382c2b083510a2a15143808bdb0f76270c35e949924e90866261811d0a4e3bd404b856118b2430401e832d24321a3c342821921850b6e194908482ab00841c08775065a00841888065007a02c44498889010e149c44789370992132c36e949705b60b8444c836f046e231c90c9783121e05545ed85450a823c3a0aac71d02621b740538527093a19344a886f30d624dcc3708ec1134218e40aa490f80ca149c01e80b1111e24dc264859b00420dbc4639219121e1d1478a923721f5243e0328527126e1324053864d056e3f0c31c81811ef10c46196803d0a4e02c490c888f225a24dc48795872c1e17e4329936b06223822487c51d26d635f43a28ea31c111dd601e8075065a582c3a2888f218230e4896893721861f4c77a8b6b26de350c6f0805d0ee91f4e29392192b0e1f4cb07865321750e06010807509861374271890f065a248c919936b2f06363c6d0874513aa0e02491c51d0a064dac2c384bb00361d149b78e08921f0dbc32c8de1012e4fdc268832d1dea0604b77883b2b963d6c4ea83a503823e8c0e78aa091e30e940e08104918f01ac01e80a7093a02c43aa9497111e17e417082db225a24dc1cb91312b0e5a14229812f0f5e4d4a010c0750ea2008473742b7893a0ada010c0030042137c4e548af81c2112240ec96b132100863a8802130b91f863268904856f241449b91f2855f5e0c0d4402180420a5210cd85b217500860c38021000608649b587511b9e138c77385452c160cb4447829d0dba0ada10cc75120e23b9c001803d0986582c196888f112224dc4aa82191b9e089c08e81bd105a4ef4c2d90768433149c26184e300ca57843a6949724325914bcd811d20fa0abc33d859b043256fa3bac2d9292d00860108294898b4f5c689402180424dac0018187007a149cb05832d111e44b449b87511b9e131427190770bae4ef2392c88f0a8201ac89689372282561c19d81eb0e764f649a844c5ab0e01ac29384c319a6521408e97831b2a138cb22865324310086262818700421d4482c80030e4a41dc27a806b0a4e582c5c0888f225a24dc8a09587067607ac68986dd099e166c7e493bc8e4b19f42f4960b112a456c216904c8de3071cb2d46d18cfa17a401d81c32c9251445cb888e8c830e9421f447fa80e2f9a230c70117cd0f96035912d126e45043f0958687c31b041f243d586722b62188c7d31c0504ae1ba947e817f071c8264021804260cc0cf806b0a4e138c0c3803327521d44a70888f11221d3449b847f12aa41f4b07854b103e194c83b4021b066149c26184e3017e08dc01095e11f1a1d441969018817f138c29384c3023a02fc0c380330ea204ac2719019195e32b47c38311191102fe261811d0e3a02fc8c184c3023a138c29383d5006604ac00143d589c602a403a80030ea239ac4ca8e6c817f130c08e84e30a4e02fc01a81870ea20f54095c32d0256582a1ead019195e32b4b2483119122032a0c3c075305902fe27180bf00661d446318c651e660cb4188412ba43222441ea40bf80ea1d447124075817e) (ReplayFast.packedGroup 6 0x1d600c8119092201d20b7c2891122255444a915b065e1a2cae184dd0621046603a816f00320b3c08c416f80ea006408c82f106de012c0c384c3023a05bcb0e83312d524ae418086cf0f9a0edc1ef9603065e0a243a28bc1111e351c896836d22620b0c15f8baa852b43bc22c90f682df046404b955f003101d603a811902ea006203ac187023222c403a84c302de2d94ae5416f82de04641b78659030e22c400c82f1009601d42618295023a516cae5832f0166223c8969131067633fc9b3838e852b05bc0c3811900320bc402580750986572c144888f225a44c419d939906625aa4c2f92b882df046403a863e82331d4408c8019052a058c15e819f02de0a7482c416f8ea205bc0c388bb20650af60b78751030e2e8c82c82bd0ea2061c0b78ba3209a0cbc059905919ae223c896958703d644c419d889522b60a5466a81190032130c3fe85170e8a41dc83d858f28921a842498541245614341ca8a3a82df1d4414a8cd50032335c773816f278d0a563a884c3023a413414a87510232061c144832f112a456c27a923320e21a2c18842958ea2061c14a904d03762e8c82c463ba0b218660308ee6854b14743d5429d89ea163c923863b24560a944224119830e046414e936b16e50a763a8811909860a7408e86ef1e92149c0c3806b007653840f58cd719aa029c00c936b20e21b443a6907720fa1a8430c46ef89860a7408e87510232089c773429d8ea2335408c81870032149c14e806b0e9a335c7a4907d00762d54a70907703d61a7c30cc493278d0a763a8811926d641c43a88cd50232061c00c8619111e0a748948ee719ae3d2483b93c7277a473434f8f97177e124a30cc1870baf59247a44119830e175c30c81188d63070484245d78bae061c81987511175175e08c81870bae18663a88f41038241322ebc1870aa3137c2eb44478676495208cc1870032149c2618119052a01ac5d1855109ba47d467d8cff1eb61d2c193803b218256cca70888f03d644b4898833b2522111c08e81710c32180c0e780a52de21054c3288448c333e8c88c89d523fe42ea223cb550ea642ec49490c2852b111c0c382950baf01843a88b468233130c08c98290aa3061c5d186b120b243047ad83270bad046600c804b09861cac08e85510d6201d437781188aa3137426f86188233130c395811d030e006408c8cff0aa24302395c447030e149c395811982325f02395d0b71eb600ecaff471f8a1a3b52358c71d278d196e85b81c72109195e2c591e48c7f025c5b584df1de918ee2c7816b024901160de80448baf061c01d95b3111e44b449b87d286470c8c54e455182de3bd2281c04b01d6132e13a802e899316547f0949d2c45064604b806d009609d4a419281005e064498a44a981d64aba253d61d00311296a2b88250fb90b3e27a8bb2830f061c00c961d059d0b8638082e0870319f49a742e18a8a466216dc5ef22d90b3e03a857485030b3c58d42059ad6025c70e41558d7a17bcc41802e825b24a421a81eb0b36338cac340f78d565a22022c1bb213100860b88e5c8033130c0108155008a0b6c001801901ee01d474a8c3f188a138c1b78659046e149cad486a11c361d1474f84a50a961a24750848f103e21e443885190dfe1bf43e298af287503de0aa807500420dbc26180450cb20064ad48e1b05b6138c29387451d3e175c46c401985b6000c271815500ea3a6407b8e7d00323a5490e979a80330b6c04084c301ee13dc2718155008a008403a823700063a6473e80191c3631141b786590d4e2bcc3418ea1091e1d1474f93552c4e0da46a1922f2bb2101482388730c76179207bc15500ea3a6400182db09c6130c022823701ee04b474a979b094e12a2096c15500ea3a6407b82db0986011428e97831c7e030c73c8205096a38ba07bc15500ea130c02280211c361d1474f935526de589c1b48545041a00945be4019815200dc03284e30a4e1274af684b3003244b449b8397070244c4ac396d12c8a5e4c10182010f5e0b0c32b895512ae2424444872b011247e4170899e8033138c01b95ed09665b6c3c880a900ca127444289532f6e0224bc9979b05c20a044f28019025a03dc2a89500895302a42718994870344b449b84a92b0d0b6e0018155004201d416d84ab09be35a45b583811d3201d43a2872f1d3d0e06255802100ea137c4458b6a85b7055403a82db1cfa13d46b442db89860554022807505b639f46b481712e0a00842618155008a01d462282d70e8a3a7c1ad848302e249d4b4b841504be20e40f342db82aa01d442c4155804222c40aa8002853b06f4053888f112a5e248ad9638845f24dc1cb96d10f5e032a0aac32d02aa008416d829d0702132401e80b1111e44b46698021045e196c293803d016222444aa87452b861374345888f225a561c0f591310676334c44a915b0622426c63a84592139132601e80b1111e44b40aa802105b60e04898833b053a334c061823700ea130c61184f521de1d345c090f717ce1c121c0c03d053a00842648c4f09960e046ed44cb80420a7401e84c9099600f4058889112aa149cae184dd189e1a2c44a915b0e8a1d3418887fd1c12382c6be8e03303e47346d044cb807a02c40de84ca899302c44488955111e24dc293872d1e16138cb688bff24325de436e90f50d1e43bc1ae8739103e43da14ec32d0539)))) (q (q (ReplayFast.packedGroup 6 0x1c43e14251815209423f2cc2b2af508d63e582348bb304747f8455d8bb21f1c9f940bf9cce02fc82f45598f6a1f943c0855d0ab217822afc55f13af050c2d949139d0a018c85346d189e61b42341c913270d19fe03984f3233d037e06f86830cfe5b4c7fc49d585ca3afc76343c38a7a01cc4ce84f311de5eaa050c3c3078a012c03992410a7a2674279952f0141274623288270cf11d6601c8043007e355a347c53d11de134c14b40df8eb2037c7ff467f8d0e19fc7fb46838d1e40343419000939b438c7d98f031ed237d48938e8e9393171c26a42b3a36e1f24159499f933e43aa166c2cd0d0a61ba14bd4ef2b0a0f72050c53d00e6267402580a1270e0a5c0a19864932b2654848490f91de243a2b9c57316e638bc0e28e949387234484849bda16a321474949a18a7a119493c499fa186139470543bd88d20ef21b5c03f3029059602a80eb27a60592110c22106d526763dc92608cdb5f5cbaf866d05a51fa662a87e91f3a06c484b4551a0e239bc82c85511dcd0c06180909088cb11a4232873c93331e7c8d14995932a3a2c0e28e28932b071c0e08f6486035aac1808e8a931f523c0cb496ba9de13744779511270d24e63558948924f207c351887091a323446ed49239d42382c25090c2908f2f5c423490fafae53bc9c34759afce1d62468c4e5210923268248f9e918f3ab48248ebc917706e430048b1829a017c608488ba1a63eac8248f6090f33dbc0a6900290b315b47a4483b838a1802249c4932f3520e602f941e906f06fc0e28d84905b086c4138672904b41c482681c51e911f863459898875308f41d447df9e061ea487147dd80f24dba3e9c7f7092a11dc0f597af08791f360fb81bb06e11dd67cb95cf1dcd1d8624797ea8c7314b431c4753a01232ec808474b85b2021239cc05f04b91cbe26e979a8e57504cbcd46ef9d1e3ecca4390e28cbb14b40fb86850cb91ba629486852ef260f426e859b270d1b4635289488cab002ca70415982b20f72328c073227118fe024822e8c735774aff888f09ba5dfa318c1f70af518561b2959e8c03155499f86e88b7b15b45b345b99e06438c7d981ff2745167e10a94528aa33e5c83b81b12d8258da271cfc50f5243f2194c32909c5149e9ab822e89c70c7c82644c989e250fc9db88ef2275129e2a283692c4e518c3289465208d124e4aa92970701051610a814487bf06a45ee8ea8876f1f0417c43a7836626ea1cac4dd27ed0e1675d8ee313a23a9a0acc04902b10dc63438f8086db3feca7590e2847714cc035823a862300f401d8f36860306cc71d42e98a22578a172c1f707090b0e01d8d4a858331cc6378780857b16441d78126856f03ac0e594b0855f086c4de4289807606d4a3594ea84e73174aee8f82847707b4318422f81d600ba10cc08d11be0ba20c3c0dd255d054e0a99090823304646fa415388f2054c7eb412b8caa061208cd3fb20d5021e00c8f0280eb0f448d684668033130c2938019030e021c08c84e3006604ac3a8865904e601d414493a9045e152c11d811d040e1c142618019010e061c08c87510cb209cc29384e300ea0a249d48033045e152c11d811d040e04ac10c407584e6021c0c381190ea2196401984e30032149c26182b7040e047415780750e8a48646a68f150d0a542487d4075856e021c261827300ea48cc28e81870ea21fea15bc2af02561c12157c4a70ea261741398087030e04643a886590032130c15785930a3a48cc2ca93a5040e1b3408e8cd71dce54242a29077099203942de89471f2d0abe3a8812b20e109ce0c38119055e09cc144926d065e1d14253909c84e70abc15b818702321d4432c803300ca138c29384c3057a523408e84a70e9a1d146a691011e2a1aa413981a91f86485c31c95d2857b0b0400c961d055f0adc26182bd023a23249e38087030e0abc043851d030e04643a886590066149c90b8cd7277a16e4bc190770c723e5a15ec18702321d44b348f48856f1d4409580190e8a43d410cd61d20e1081e0ec816700b214742ca80ed0d4e0ab49c086010c5d04ae0c381190066138c0538527093a578415b8289025649b41178c5d0a965e6c10c86150e16081a15bc527030e04642718751056e071c26195e1023a006415e93771de10b063a28f78840f2424103413183d60cec22c4119823201d4ab34119894e01d4c19408b865e0c9c82640878232061c04587510066019427180a7003209f4293849d111e224c448893711122554b2296d124b6021c3a2854b07de0b0409882e511ca26648cb86e10ec21bdc3f0859e8233061c045875102320064936832f0e8a576c82642bd8ea24132144c1870066019427180a7003209f4293849d111e224c448912d126e0e5c4449131098e496c1ba80ca845f061c936803300ca138c053801904fa149c24e895312ae44b449b83971112131c1b84119830e022c019806509c6029c00c827d0a4e12743a8811920661c5451c892b125a08ba08cc18711621542045c11900ea061c458808b11a21d446e8408b830e022c45884df00ea40cc3a88715074e28e2045c18709be01d404582888257138c0c393a9056e04aca8e42b7830e00cc03284e3014e006413e85272752223c4498891126e22244aa96452da2496c043979b05820fbc09882e511ca26648cb859f0ec217ac15b86e085131d444c741199bc2) (q (ReplayFast.packedGroup 6 0x456c38697808ab313bca6791150f4615f4973851f25d649749e0453f80661ce2298c01921a1139e00c888a895f3d8c0758fac894f006474243778c061474b5342e9ad365a1c9654219a762262203ac75100e9080e93697e3016505762778059097a12ec367813a828701cc2ad85570a6200ba04ac5f10bc901d614b807502860574875931f1bea349469093cd1d1e0c9c9ce8897111e225444c891b22b60ba486582030a3a164c10385872f0618ac2dc8fb30d9a15149718fe10129080e8658e8f064e029c9e6805921ba5e2437c86f70e1242440e397810ac6080c0b393c51f6608643ef4203a1ba3a3c84881c7219644b468f8d251a4634847b480e30ade247448884a71e061f7cac3913104060ddc209843c85d337d49e682e90a3a27ba174d3cd0a7a3a3c9ce88931112223c89680331a4a348402c90dd095e1c041748f030a6e017c99483f5186e0cec1ba8fb303d61cec04281cb01d61b8c0a394c3131d12be86e84c31d1e4e7444a915b111e44b444b89ab064e347c69193cd09563da427781c321221ff4bc085630ade159c33b86c10e3613f437c86f7110624f427382e91e064ca41ba951c85d314f403c89fe8277606c5e2813a84334a044c89119262905760a18075052e0bec08c93cd21d612bc30d8f030432076c0ae4219a1ba42443fe8701043213bc29f4219a12243740018df52196086426e853e843314dc029851f006e595c2038887110a07ac0ff821927863ecc1748f688a7f44548c58ad0895f000c190811907fb0bec19c8aca844f40dc1d28f64828701d414b90eb044e050c98f8e8e82874f3469090eb009a050c33f82f313f9050e0a190ea851b071c146414384ea349469084f526d605c435590dd0bd2050c2ee85630b1e3da40e19649112a42448ad9664828713d4380804d0abe275c0a1802f0efa15f455584bb0bca141c3e382a10e75089e9e6822722fa2fdc585861b033e3da47d984371e06038422490ca844f349469093cd009a13d49b5822702e21aac5c090dd1e0614fc86580730cfe14f49c3844d13fa49342d385ad080a0ff4257894910e21f6ca2b453f9d1e000c01e96cf111e44b405383212f1244c438384c986760dd4866428dadce10b209bc76b1e410286201973280eb028403a80530a3e0a5c09b84ef2a7a54ec88a94cf0b1a43ac6908d251ff637d486e8f69027605340dc8f0300be553a09dc53f00f25a6c60b813b0b6a16ec35a8559085504de0508075052e3fec865828d1bea432c0328d251a4243ac029977726f2161c35284dd0d8204dc2c986cd21223f8423985c9099104dea1a8fb31bea04640018137064200dc80e81dd110e42440d2951a851b37d40328ffb21ba17a4340931f1bea046400185bf0ac6163c7b4814d03720a344bd86228b7f2c24a6786c109ba40744438843212113268758d251bea3da42c1814d0b7e3eca09bcdf51ed2000c7d9832111d9028603a8297279a3fec6928d2109ea4daca068213083604dc05044378a3e5df4bde9167276e10dc885441b8a3e5df42be84f104265ef455d8053089a27e4207411389ea4454a06916722fa014c03692ed1cba0a8c89d96750f82044c67440a18ac6028210bc1f72d29028686590dd1ed2085c7814075852e01d40508e8f279a3fec6fa939d111e44b4bcc92e51e050286747807526d613c4039804d052e0c9c9e690eb1ff6437429e93870bd2106c0de86812e5e166c2b1888f112a48ecbbe84bf12e2456c781850d0c4a26843f684f100e64e1c2cd853d249a348402680a107861a3c9df83fd10d6203ca4181eb0cbd10de15184c880eb3a3c03a8297086e14747fd8df5273a223c89697991e061d1c75190e8886f10dc74745799ff643746fa8f032f3244bcb9744379ff643746fa81bd0d0217a40198a0d28a1085e035963a80eb01d49b582970b1e158c86e82171d1d106e2f481bd0d0215e210bc5e91ff628a47b44075a6d613d40268297245612ec283850b0a1a282c9e680752cc20b4439d82170f32027cb3a82eb2e21085e011807100de08cc10b8bfb02d64bc421b8126842f085c0f4819685a346b420d82d0941b1ff48484a0b80da13d402684bb0a1a141c93b836726661cec35e9265050128260db96a4940f0c948484a05a26252ac267421793aa078410b8a9894070134bbe84bf0a0e4efc9264a0186420c9c72c4297852e41da4ffd28113220d9c99793151032524420c49fd89ea14f4380844d0d1e49345af923c93f74454a678c170d6a503a4fcd3c100e61e8c9c383f313ef01cc2dd8c4d054e50024b9c97316fd27cec369008852f1d4487140a180e613d49c385ad0b4e14f426980a10b1a16ec973940113426192050c4f50a7a134c477977d2456143405089a1052d1f8e11c98588ab31e5c2da88690fc6156428d49ef8a7a00243dd48a5914a09424f6c80b230e1b3c26049eb8a7254fa4f4c1f72f3253cc1b847cd8f9a06ec7a846938d2649b24f3c0a7225a2414391932893cb1a7cc4e4999b0364a3a11dc1a70475213e272884e91731eac45c4379815a0de2022c0453031157e00e855e8be31ed44cc45198a7617c214ec16b05390fc63dc83f0862f146418b43cf8a760f3a3f5c0a70fd50e0e27a838293c70164a0c40678d0a019a3b2c0550ec90dce1b98b1882f7012c0bd46bbb0362fe21e8c3d10d75259602889648f87) (ReplayFast.packedGroup 6 0x1bc8358e6f209a022c642888f112244b44aa8243003241347738fdd20c607dcbbc868503765e6435284dd1b9e2b0c5568ad9031646bc19c406f812a002483e8297017e39bc2948061209a196403782f3039e090a179c08b190a224401f86a900c23b9c6e782eb89ca4d7a037d04d00de090e773809f1f2d01be00c9063039e022c8268cd7272e3d240e08243009601ba121c4ab06724f6c24c8b3e817f0024835409580120a5c04a80bf027f39bc826813f20e102fe82690671cd23f5c2f4808b0d020a3204ac061001241f414b80bf012a12ac2a8413f8116033e2f4867d051902fe14b8009019e39bc826808b190a2254448915b12aa02fcbcd9070817f13942a48dcb0bd210b204ac0cf0956148c32c80bf012a617205fc019209a02fc733905f007e20c204ac7010a7a4e2cb30860b0c1a01cc355817109e611349c388ef291e16b492187c5258a025443940cf80c2126c82690671cd23b842f487fd038e00fc0458537016a223c44a8899225a44a48ad8251085a0b74313906d0cf63d0c2b1813f1f220e9c0ff81850016102c9b180ce827f059c82681c71996333c11b81cb2f8e53dc6e485e509ba5972052c6a50c890286bd0939c80131d44004409fad6e223cb2940098012156a047c1470d0a18c2043cd7303de35c203ac2e5019100263a8800880df04fc33f40098aca021c03780750a0655b450382970012021c7fd81f71d1e1a4c6fa4087852e01d4037800921d615940508087011e01cc27996bf03ba07543418282811f5afc0cf81dd03aa3da486588af1f65021e050804b010e01cc279809f29e2090c17980f1011e4f3427980730d4a113429e868f270e2674b818b5f0b8a21c422e93a718b5021e0528ffb010e3a3a121c6ef1ff502961938e8e8143018424c93db014a148412180a115764f3414fc0730d4a113429e899d0c89090e0ea822d13aa2b12050c0a10006455c495912d06da432a050d0910a42011c9ed86a509ba23ccc2a8d110c8a1df43b4827b160e275c05088fd07723fec7b481b7074a2d6a052d3db09322804a6f40879836432a004c00900de01d414b90eb010e16fc7e88e8e810f018478180ad212200fc19380b11122223c2df86a900c214dcb5b8087014a27343f781cf0c065bc482382831bea3494150935f252210544b540a58d52076460295bb0b16059c02a9193208e0e6c43193810c6e4a0c13084870e8e177c3368fb4810f00fc19380b1111e24dc896870f09ee21ecb468af30486432a004d0eb001201cc03786a900ea021c02582831a4a3484279867f235e4e1c09f80a5189904fe17586a9039e180cb7898652486083c8f340a584ea0764a748c052b76162c14f863726c1021e26186a92696020411b8611140212649ed8e8f10f60ce45de89410d2d00260308f03052e01bc043804b0d524d2c3a382831d1e34948658d21064e00fcb67806b01aa223c19d8375001244b449b92992b0e521484881eb1f6602940e7927b2de210540118f6930ca027c0e084dd2f8204fc94a8b30810f018426480871ded13269a593db14020a0c74790cb0006035438084c88aaf0dd406a44fd8032429a228c051066a09d439f93f10e0202f40eb81cd0a0e512c88c876716e22592037c75100ea01bc85843e78bca155c2f1406fa1ba018403784fd00ea0a5c1f384511af2140c0288ec70d0217a419a827527e2067c2b585791d5e25e42b6814d0c0222ac96a81048ad7074484889d52d2911461f38451052d0f9e1f3856580c23c0a297c2dd267e51d21f3c29709fa14bc028806f00ea0bfc6fa90911a4a017c29b80a90bd2126c3a390e925820d941b0833b2bb2450444e9297125a242416e8f6903ae26e42b1870707cd14be03780750a07046417d84990b7101be03a806f216111f60e285bc80df4374037806109fa0a5cb27847c80df4374865829700c201bc23ec4511e051176439845d10d1114684882171ff501be27e806f21220c943fe93cd066a1cfc9f892c115ba073430a406f89fa0a5c03a806f207e1b2c71c8809072b1264581406f8a5e0184355849927b62bfc781800300d642443fe8b0300de455c495912d126e1144064406fa122000c6928d2102e213741ca910308fa01c40378ae105f20e942818f688aaf155c4eb44fd8ea213f47474503a55a411c0e5922089fb13f486e436d80d60db227ec55b052e0c9c642850309360184053888f1132172486583270dee1be437a84fd0bd2159414690908acb0c9c64285e9112a456c4478937225a225c48d9091038e1ff4ba586270ad6159478180d500d6561c19e8653099e1ebc9ef45c98bd25e2498189508ab701d485845038ea23a3c14b80750ab6140c85893db00c22804642887b111e13742e493cd21ba3c0c7fd85f18a7a5dfa2e4d3db140221ec26e807325524f6c5b745038ab601d414b90b100c23a3c03990dd064e321444785c91e065dd42818fb28b9317a41938c85112a456c447849b1e06219c7b481c329a615b4a11455f8d56157a2dfc11905f6126485885b9a7b62b3a2bccec730723aba2adc075052e156c2bc45938a6e14fa2bcd0b11d1e018419385788ab701d414b855b02ce43ac8588e8f1bea4374355806100720c9cb678f03111e5dd43498fb303d6157e0e582608ab742c45b78e8f21ba3da424d80610eb215b40e196cf0bd23c0c447889510ce))) (q (ReplayFast.packedGroup 6 0xa202c1cd284d0f960d689dc87ab39f46f0874507aa0f9400190c100661844811960b111e44b4202874d1246421432d8ef5019e017c5f990bb02625382202c52d1de90f9600c83e507cf1f7485343e580324db21ecc547211d0f563a2961d21810ebe2d4885e873b4ecc44743818d160534af7846b2c92224c444888f225a00ec02f8bf3010a0ceca154375a7b61264562436d8ffa0c66365958d060224cc280983e8603598cac642cd88ae116cbee42cb8c12343213fd1af082a313205fc529017d04261d281c1020103167bc8fc3295e43ea055c0e1015604240c1827f018a21f2164c01921450b1e00c8efc858b006486942c183fe50dcb2f8516855f14b42948e1885434dac868413b85421d3409d42a1a0d61d3c09d429f8032435a0a2c0191ec104ee0a2806f02760064abc906284d306c4b7480050ca907ee29694e082c755e425341458ea204ee83590eb027601bc0a286a326964c7c0b884f5272a397488a82c929020be48c59238828b04ec9a5806f028a437435181712bae0f64b2790912162058c3f68f691f6617bc56687470b7a173422893da82c71a8c85c81712bae42440fd886f10e6208c3e3816283f7121c24681639ed234847d99357159a1374881414582e21a8c0239321179a45d48c1814503ae058c10d85070a1a49a4134904724864fcc16382c506324464a60961b265a21a209dc283027601bc38081fb027601bcabc94bf20fa43848678e931e0e0c9c9b585330e4a26f20fdc7010a8255e4a5f881f0b3a2f9c169836503f624a421a81eb0b4a0abc3b6877b0efe341c32c91d318ae30c41608327035202520fdc59d103e1a8474590671a2e431c780830105420c9c15481eb0129065e29983e482bb2794973413b8e0204ec07a861100de15043509579297e05740f3859d2cd6433c7498f0716c2166c29993cb00d6223c89689371409057609d80f50c2226540fd84f5009a01bc2a09579297e065c0ae833b053e433c7498f0716c2331214fc54102ba0d941b090910e021a8440f829f0a160aa4a1d81eb055e0e6c1ce876d0ef6341c62b8c311016109404a42af842a1a8442e85410cda490c3e38926853f1c0423d84bc832f1a840b88609042216740cb82af23ce4ac442241fb80de04ecabc94bf0a82184429187bb0c0a1e34380878501ea079c0ae833b06c20d9414f82a11d262d840fd42a18d42217440f861d091a46441ee429fa12203d4308876d19e216644058b3c827701bc3509579297e04ec7148f431eda3d7c7578327103e16742998f1f03621c0405983e5111d04ee308806f028a0124350885d0a8205c4380813b09ea51242c78a3b0a162c54157829f07ba0a844c282cb0e750a7e02483fb080a2dda09dc06f0a4604ec13a85410f761c048c181450d422174abc94bf062e0c6c0ae833b06c207ec40f861d0e6e490c3bf86ec83f742d48678e9301aa3c1a0aec7010bfe4a6209dc4450e020514350885d0a8255e40b894bf06721f5c45c915504f620f42c896ad075e0f7415083d108cd02fe2969596812b2fc405940718032014ca9e906280df01c40378095001241f405f801920c6147c277815d13f501c6037809500e2002483e8297027607ec00c80532a7a4dacbbb8edf023a371ca1041fb9dc23f5c9b586a50b0e3724a1a916b1f220f347a1413b82760024838413b80123b9c04a806f052e0024038813b03f613bca6785631fba17a4166829f22fa067caa486230e8a017c4ba85f11ba10a7e04a806f00124f1c66b841a83f7006476f811d198e3324066904c827701c40048297199e332c7eb90671dc2033484840958012416414b800900e241ac7ee868503f60a5c004806f00e202541ba906b1fba1964838907d02761a142948f49053e3e5c99a93c70b360c1214fc52103aa0a7c9e3413b89e61a940ee816b2f86579c27c84332971025614b800900e20254835813b209907ee31d81f7224a373a09dc63b0bd23f74b6f897522b64a5c896897112b2590ca75865d2ef201742cd87b109ba03349c38cd8819b14dc34085e92dbe03344ba86f5220d025604a813a819b07dc2f496df037e25d44bf912d12e2441c46b94eb2e1e033433086f9049a01a4b148455276904ee0388009052e3f5c829905d00c23b840fb9587113a4a5cb6f909080e301bc004907d052e07ec029906b00e2090ca9e907080e30dd4835865900e2335c2ac985c80e341ac1ba807100a613bca67851f222a163409d856306da0e0482643a7934e4baa1c0c7fd070225d4896877486db13bca67858d222a147ca9d81cd0c2241341dc87fd209a000c7a4918b104a23a2038cdcf263e01c20fdc00920fa01bc0fd837520d641c429089ef278d07ee14b800900de07ec8359059209a01841d3852f0ffa19f42f4979b092625544ab8563252e24b444482db0c4a0db40cf80392eb64f6c7738f971e92014402f9234874f13946e74375848641aa1b6cd8722d236520fdc00906da01ba0b1c1d702c62cbc0fd436da0d6593c12141078026041a038c437008e1aac0b8939509ea3974b82807129020f9a179c06120b10256004824280df002483e8297209a01bc04a906b003241641ba8e6706da00641798e6686eb022c12182f38d4a0bca1b6c32b2f76394a179c4ef212a0f52121c01920c504fe3db84d8812b04fc835406f801241f414b8061012a) (q (ReplayFast.packedGroup 6 0x3a52103c0770ad614c425380191dfa0b1402f8019040e04745aa941f09ba1d149198f62840f006432c97830e8a3eb4ae79127113a3d8c44882072c1640d22bbc32d065e40922b5c0770e0a15aca5e80c58e8a031487d84ef212a15dc936888f225a5e6480740c58e8a13bc84a93892f0615dc936888f225203122bbc32d065e40a22b5c7050ad61d1470e456b9d3202ee2b5805f27121d1473d8e4f1c621a1405d456ba7125e0c3a28e7b1c6212d4720413f8f7204fa2b2c8931112223c896805f15d2536a2adce4d1c7e22a474c455185ca30da29fc595128d02ee0a681b729e901de03b80bb1b9d140e32c81308733016431793c10b6e12f205dc077048602ec03b905884bf072c0b393dd0732098412f85110d56212ca508125003616d44e440bb80ee02ecbc58500889706fc0d98f82817701dc29f85030aa2156c28f8053089602ea2adc5030a3e1eac28045598db2573a2a8c65902621402225c51f0c22112a29fc07730b9140e2818e6f1dce00cc308852d00be14fc1bc94e11fba07b47cb453f8a5a3f7429f81bd2e9e07ac83b8b992779151e32585008a07140c73785e90cfa0a3482645038cb204c483b45018e9a01ba26cc74d0199132600c8dee87b300646f643d58022356a03bc3d500ee4fb41ec44a58a3e063a1ecc74507b1127eb1c843287b3376c6b4874d1c12124c65d8e0a82630f640984493865e033c701448780ba5b2223fc8371b4e06e46c44467911e0174388408785ca021a03bc74500ed112ea9d81e2862713bc23396c885b703844ef9008843709ec189414b89de3b52098c4ef0a765b242d486a12806134c00d807d28ce1bac25e87770a164e0c337821b1056566caec924a80ef0f54098807702961294243900f2bbe5e2c87d889112aa223c4b8849282970a7c03bc1310fba01da06dc35d05d2582c20d4077826201dc97784a680ef0f540988487023a174c1ae8077023a174c3a6801901b6577c44a915b1f560b6c84640dba1b247348694077abbe00cc0de889511aa22444aa915b111e25c43a680a70a8a14a42f498052ef21b5c2b184dd0ff21c24482849f029607ac06d801b00ee12ec25f850d294d052e2f48529003244d4125824d08fe19842bb814b08961d744af42e98cfa14a4447889112e2255439782e8890f1f9c24344a5a5de3a7a249c5290cfa17a43954487803226bc86b447f8a5219f4be9447b8a3e1e5c59a8425a3162c22098c3d527da04c4212847b1d3e11fc02c80330032017c29690d7090e13bc35092032d92500c7bc807d28ce070c25e94e10a164f9a243d0fb0cfa17a4146909c84c708dc1318147010a1b6c2a48b6888ff017c296829f09de000cb05832d111e1d34896910101921aac0f5847f21f65b24a019383003601f4a33861e88ff033c84e447bac3a121c098801900be14b423d84930006582c196888f225a4ca4064833b03d611fc86980cf2119124e00c977b08f7196429e84ef07b223bc2698003065a124c24786ab08f5124e3a690fd019e427a1ecc54107b213bc269448782624fb400c865911b23a1424786ab136614f427788ef08f725245ed8d510dc61146410881910aa515c4c642c1835a0b02212c3d502624fb42128f14851b0cbc14644258032386c77e80330cb214f427784d307b23c3c2288eb500ae059c2c793c51d8206c421244518386109636b874d0fda3c5c247893887b313bc477853d0d4216a4a01882d0dc65764252961e82634fb41ec8131201e006486b8c1f00be14b474f80330a7e06f4a70874d03d63f0c87d8b9922010e062d4869f0bb504c61ec805f0a5a4fb400c8131023a307c25380330a7e06f4a70874d03d63eac86996eb21b109a6b0e8e56826319649f683d90702017c296845100661094b0e874d00064044b05832d08f6223c7c1912d07ea09a49948131201111ee02f852d0006582c447874d225a03240f58492884b00cc02f852d0a7e307caf095df037a137444794e10e9a44b4994833b2c3a000c19681eb037a1a2c23d84591ee6015c2c784bf0d82339c212447b8a7a134c4778f7b1f8a43f402b953b0b1e500c30485a90a1a12fc9df89d129f21782228ce4d183e30fc621874d08f6114473c43818032121c08e83811d09121e01a805f0a5a121c0e19649070253843a6888f03d644b4994833b2022116480482e52c3a124e0019011065a2e64804848d819e3f8a243c4871c9a017c345814d037253d43a6847a890f307c726447b9c7e3a841d78e9887b33c549f683d91c363b243a680e508b9109684d909f0b523f221ecc4251e2a006423d8e15023a174c75695df037a015c44a915b2c3a3b4419684870ffa0f641c989012bc2158c882448780323bb223dcec11de2386c19780cf0e9a3c5c1d78f0e884b3c5407a86112c3a000c0f48ef10ffa10921d3c53d0a3e13bc88a94cf09a604dc3d1940f08aa0e9a233d40300fa519a22ec64d1e1d115627794cf222a147ca0184451a6511460df89e9019910de21b900e831f0cccade838b031e1eea21bc3330e0256f41c5818f27150f563a283d51bc110ce2f4910687ab0f54860442584fa206a1eac3d5084a0ccca0e95bd06a6100688c8400884b0f5420290c11fd60f549778ef50866017c00c90a721765894a0f859b09ba10949c34433983e3e8c00c90a70b52217c3a690c2884b0094a0e441bac3a) (ReplayFast.packedGroup 6 0x35449ed86e7104212ccaec892b0ec244b40e794851c7d0c4e03883130942386a189c74500e2128418983e7ac3a3a7a189c071007214b43a284a100ee13942558e9f27b612cc3a6892b124644b4aac892880ef01dc977831287bf1b2c42743d58d122f7a1cfc07f045d0c4e18983d5073e1c7403884ab07be0f9caea922287cf00e4272975b1e1d0f7e3a6864c86270e7c038831300ed0f561cf807700e23c2c189c31308350bde296803909ca57940f5889b2742051c44e92d313e908fe29684e50d96455c17b892b125e44b44ab823e85d714b401c84e5125e24b44ab930105d50e7e1cf94bc874f0734ae8439f8e0a01dc03884e500be0e7c1d3874507be402c2ac979b1f0625544ab892d111251d41ea8f2e87bf017c27287871a0a5dcca0f8fbf12aa255c50e8f7487ab013cab143a780e201dc382839f09ca1d148078787183e571c7bc91511f850e7e01c84e50e8a0c4c00183371f8e2a8ca3a8f78862700e4272915706662a8a03bc071094201da134c6cb04d101de03b8071018a3a5401c84e51d325d6cb0e93da818b01dc03884ab197602ee3a68922814b16a433c407780e212842ba4071814a373c0529059014a01c403b92e5048501de03b8071014a090c189961680e3029405d807100ed02ee05280770176006483185790a0102ee0528ee7073e01dc05280190176151c83040bb818a006473380bb1cd90e7e0528077003233348314077814a01dc838430b83aa311a183c30b073d02960528de1014a0f640528077060e014ca9e8dfc860f029403b86591bfa0e9c2df8dfd07aa0c1c6be961d271213bca9e8b7f00361b046d78d8f300e000c5aa800d105e376a183cd550a5a356c29e851d2712355c277953d199a006c6b393870d0a166c99a830687ab14f42cc8dfc879b1d146bf42c3865e0b0a1d3c0a500ee37f43a28514859335541ea8d6a814b01dc05283df074e0f341f383e905911006290878f088a1a6437e919528690fa6290870107161e3c0ea81db023a00647aa88c921490f9e1f482c8879b0f9c1e6840122fe047400c805325de0ccc38080c118d6231c77d43cd87ce147c29897770b0e13749bc83cd0c060754a1a8647188e10321e6d17f023a017ca0f80190e0231ac7b083cd1f51100600c92ef1df10f9e28f83e70a610e9e03b80a507be0e9c85b853d0a420ccc1a9941d031e1004ade43e98a420f9e0ee838a874f1964900851f0a7a063cb0e83a687bf029497780a500ee0f7c1f380190e8a42a21f3c53122fe047400c83e70e8a3bfa1f3c0192eee13742c3805f283e1d1486a92930d323d8ca1a83cd1f590f7e05280770cb24fb485b852126b61d147f68d030e9a431435283df03aa0c2c2c18c4707d242f43b49087205e3d7434283b9036e2d621efcfed0a423e941cf90bd209213347ae430b83aa180c07885210a7616a434c8d0b0616499cab5879a873f148429d85a90bfa0f2c50c82530a36483c23484db04560f5c29a4207809e336a072cf2513ba3f3a052c207003203941f380a4852b587481140e58cb201dc103855b014a1f9c072811d0a62147445f82950b4a139c08e429580324b6c00c82950d0a434a14ad23309ba147401987fb243103963f380e50b6e606c277959111de01e4110835d13320a54bc587e720060e7c34290ee873f400c1ae92cb03d63dbc43c857a852b015c2c794f901d612a425f81270f4a1b4a072c35d2596039428e85b881cb5e2c80190ef01ca3ee2131c51d023d02962ad8019040e01dc05290a71dea098c85b856b1fd5098e00c826318b2244a131cef5216e1714353805f0a5a00cc936888f112633e467e912d11122fcc9d081eb143242ec3a695cf0402248c7d1848f039e49ec2b28f5b0d62098a052c55b0032081c03b865908560a54052811d1dfa0f7c2e2801924da223c1cf90d287bf00642fe8699253e067cba781eb12525dea052c2950a3a10ac29e84ef16fe33349c4953d212a462400d801f09ae1b8c9df86d32a5a1e0c3d280a50e3a0d4c3dd92750c0652640ef91192c360f7c2218aa515422acc55a87ad085e5852052d7cb0a7a134c936888f225a2fcc19d87bb24ea180c0ef91c92232586c052884709c50a562158f0b052a1716196841a852b14b4936888f225a4e840f58bf30676400cbcc874d052910ae2e4842b058e10ac00c85c50a5a49b4447912d27425e0c28e8019121a330a215c6a70a7a13bc5bf842b2a79172629884ef0e9a43dc29e84d311de123c355894917b63544964880516be2064aec87168b8b58742bb455b80ee081c2ad8e7c8b7f14741ae92cb0b7354f400f835d023e49d4b4b94988b6f14742d2c603023d12a62c784a88ab7129c74a851d0a7a169466693892a7a13bc5bf85870036016426b86e32a5a156c301874d16f116d670d8e99107239322d2c6590a7a3a542ccd53d09de2dfc353842b8036016447784d309ae462437193bf08565764b37935c8af3147495f456b8ad64694ba7456b83d607dc50c90ba84a71a64b8d4207840e094a281d3912f9a4ae2162c46b2e15081e16289af040d0c4e2778972840f081c162c0190e8a435a103c077040e0b146668f0a858b333432c82c500b214ec27796c92806134c03e807b062614d49c8979f27310b1602f852d058a1d1482188c3111e44b406481eb0a064014a9f874d1f762e6487c42c5999a))))) (q (q (q (ReplayFast.packedGroup 6 0x64e06d84ab03261c0429187851b5e124c5f28be11ace13646aa419383b61d140df868b1ad659dc19787fd112a2244480915b12aa5fc206dc0190956064c34582570e02151429187850f7609a46af8dd501b6426a134c5e7051a35a212bc19306a2030c1649677035e2f4c1748223002238120d7c0110991064e1a88d5b1b4e04740e38bd3044606ba043c05b003a01dc03881931bfa021c9778019066609a43f0980f04ae0d4c38095bd081644646d78d7d0502365c5f68be909b2367a140d6fb22521cf44ba853d0c4a1ff46ea4257855e20cc0ed83cd0e8a38146ee8c13181e03320edc7451b61021e13481e503b608b454c80871b5a367c0f68d7a83b712ac06181db0e5a270c2498d6883b7030c0318d651ace0b24725852903b506be6ad811d1b5a0ba4b1a419380b6007403b8071032606bc1408257055d0a061998541283a0d4c38095bd0052009400f91190e825f9414042af8e8a5ca212bc1af25de32ec15784df09ba1d146d18def1afe36c44cb805d184906be977833304ae06bc2a095bd047f44646a841af835e1d3411f4257a5de32ec12b426984d2375c6d581a51b3909a622588151b4d095e6fe87451afe368c6828db0835f06bc6ff423f9b6636046828da48327007403b805b00e2079471a810b032632ec40482571565064e0c9880915661d146ff8ddd0fee38320d7c7491c01064e2a488408217018c085415d835e3682085c74502b9007600e807726b6042a00ec07700b601c4085823f1bae007437d909b0cfa064c6cb8347039a36dc365884d0152126c1999427040e37746c485d1125615520c9c84d032644746c4401d80b608fc03b810b04d200746cb426980ee016c085823f1bae01c42f7884d09360ccc1038d89035a15b413480030e7e58742058ddd275a0a1e462825084d317bc24d83012b1a38e44958cbb3102377211fc10b00ee016c0388269047e07341439427055f1d146ff4287839a0d1c1999427040e0a1c33e85e90e8a36446e086cb10750a1e3a28e0484d301dc0858269003b07341089271003a4fba134c05b00e201dc085823f9bfa1ff41998207047e1d146c78da10ada0ccc2f783010c4e25d489493af081656f439f8dc0847f06cc0e28d8283b7152c4aa892d22ae58745a8410b80e2016c085807682bb35ac65d874d1ad9042e1a48d68818335fc3d48e0480ef373c02dc05b3082016c419806f00ee030421a805b0b52090a072c45b10dd030602d985c80ef030403b805b00e241c407285008173013c0e897270172142c08540e589ca03947ee87871e9103962558fdd01ca0bdc31d40e589560394296863a81cb00e4272849b2b86255449684b31f2e4a5c34585ef034e591c32740c18182016c83840c18182016c28040c180b601c4c2e82430d42006432582370072139424d86590b52165c4168619015214b402f80c120fa1a2442e96812d6644944aa895312ae04bc496912d072e222425884b318a2595c2b186cb057e114c1f783ab12da57642ef91b7179d030629680a90072139424d8fc90e6a07ac2f393a12c7a227203bc05b00ee01c473780c120e103161bc9634818301842728fdd11f63b9a03bc05b0a02016c838805b00ee41f434486a120fa2184826407780b6006405d807720c502ee419806e80ef01c402d806100ee00e42728a95070a079c17584b110b241c203bd18301ea01c402d823700c241343a280390b5201dc7e48ee703d614b402f8e6f0fd2538203bc28719b2337473888cd065e321202dc0bb25de02ec03880c501ca016c00c84a100223a0c7438269109d016e03880770176031407284e50cb21284008815d01825de43428e9f12b638bc1ae88d7029a4b2c0f5805b049505760ae80c1109e2c5c9ed415d8022128401c84e509363a6c42797790d9625544a98e5f125a568425898910ac61aec72040e5935e047425087450fce3a7a060c4a11d3102ee05d833300e201dc05d815d01820394af381db1d6a053402884e504ea3c3c42797790d82255c15a88892ff1076eaf380e503b6039411f884f0956488a11fc4e51da61afc84d41db9d660f7c75240e586664a6c76440c182ba02ec03b807101ca0ccc02f84e5283e579c0ed8051018208fcaa08fbc847f017c272941f1ee5076e02f84e5283e00e40ed814d2f8a5504b5988870cf624b42588563286a08fc7c541db80be1394a0f823f1e71039605d833300ee02ec0ae85212bce4a6c79680e500a2311c060819f05b63e0a072c07100ee02ecaf3929b1e5a057494d811d2bce14842728745086e00e424d8f8301c2076c442892b29b612c48ab80fb01c9076e02f80a9225a21d42a8826b283a402a0aec15d0cb201dc05d935b0bfa14840ed8019055e1eec1838efe855f150429d8efe83b74d6c38e8307058d057605d833300e201dc05d87450cb217f429095e7102e00649ad852109ca0c1c08e8f63047e550481a830b1f5903f629081db243e46a43cf869d0bfa15043c7926702ba1f4205dc07109ca018c70d831300e213942da801900e21394255891300e201dc18982af0e8a3a7c25586591d3202ec01c8c3f188608dc02f80a909ca126c41983e903d6226c9d08407113a0fbc48b892d096212cc8ab87910d861c4cb4c87150e0e542c48495f91c7e153c2f991590ec638bc44088eb01fa03ec5a6844087d3311429e961d17b6) (q (ReplayFast.packedGroup 6 0x5c69ed801d0ffa0cac0df83192516158c2b684dd09be3d840b58dbf01462e3458140bd803a033c24c93db008e05c435095d700060c0419980bd040e141c285850d24d2085471c880907aa427a10ac17106de1964268848f27c25ce410a947b23d200949ab855d0812337c1dc430186560ccc56d42f7803a55e403b853085d70d6c1e892aa85d34874ae1429f8d420074067827502ea095c3578211264501de2fe829f0a8201dc0b1429f8e8a0074abc829e85b70074abc82c9819e13f20b1c16300390b1e2c4989a8543167c1ee4257803a0bc402580cf2d520cc428187770d6e512a0fdc2f100965aa4198952925710766a0e8a9f2b79033e0678501003a55e40fd41438a7a4934371807309e204fc9c3804d028505be15481d88287147c88a94cf0d9e050c1f883f302dd08163808c6b21a107ee00c8751019e418a0b7c21313ed043e4109476819f0b1c00e81fb04ae025cb0e80cf1de2043c0e387fd112a456c28b874d08b9033e12b81fb05425874001803d058e14f43a68205019e3f8c84f86390591033e10282c704ae00740fd961d015a1b7c3a6852d02de033c3a94205840a0a82163c2a1003a4dac3a690f7003a07ec1a9870109e201cc09f93870a7a0244026873d10420abe2d682ae8543095c00c81fb2c3a15dc15082c721190b2665d909a858f095c0fd80cf21a632ecbbd42a180320a8400e42afa3d20f0a12bd3ed1cf2007404b8257055e3a542539579187e310c7268e1b09b23a62157c01d28f24fb4253426987061f2212bd36b003907ee00e936b03f508fe2a196d8821f3bc46808002804301340b884f500422494b828b8127764d9c1a7810f264507ee3a2829f03f60816a3c801c83f7076c280870503f6076c3a2900f1a8e0abc00e84f100e653c4102823f04d20b1a102c01d04ae020474d82051c9e312426c8e7a855f0abc80786c7058f06f4b97888f112a456c87d849f1e290abe00e82571d3d09a618d82f100e6013413a92b90f7e54a212bc4f1222a442ca67423f80e613c481641fb803a025c0f9c50103b755e400e41d98cea19cc3028607073106be30289e482db147c0aec54104ea0cd43dd87ab062d042e7dc8f6f096a425a060c891273900763a8801c817f00fc053849b037a57742f486d7287a223a043c1d50c061dccaba40298d4e07648c9858b02ce060402a812304c24a0c014845b046901de29087ba80e3017426540678b16016e30181d301d601549d893d32b464a0cc2383dc803b021c00e852100ee019c0ea838b04ad007600c807700b601c413480bf00ce021c00e807700b601c425580c103b5036e40f8252818314f4301961d06a61c043dd8daf1ad212ac24c81bb27b61d345578e0b0c6a2f9c57f86851c0502fe02d83d900b6376c02d8d6900e2016c0608077003a36bc06d83cd017e06ecb1a888f112a44b446a970f0e8a304c6078e050d0a07dca7598272d2201a4238846f26a5036e0088e088183019c043801d00ee016c03886590182036c0f98d7d02ba1d640858a1903d635a403181fb09ba4ff20aec53b03a603ac81d94a504a61a6407885a90b161ed44158643100621543c085df02da53e437284da821706ec0db8d5681b714ec24d8d5b1b62369c01f852b03e635cc03186f5065e137405886990b52119c4cb406780ee016c06d8067003237b429e83530e020ccc11f831481cb17f42a083cb0d3610d4494881f0b6216bc115902101c9019e038805b00ee007404380db0032019c0858dec80cf019c060c7451bb9019e6d092ef017e08b424d83332bce057403386a50e8a35fc6c88e0503da1a14a2f870b173d019e0d280bf00ce35fc70280c11c1a07b4467837080cf06bc15787491c0e305460c8066855f1d246c941af9ade35ec6c0868509fd057605f849b1ae636c46d68d8505ca06ac07094590e46562a085c65900ee007404380db25de0c1a06dc01d00b601c408580db02ba369c6cb8d5f1aee521c84d415d9ad20574b1a888f035e36846be94871c05036e00c807700b601c4134807100b601dc00e808701b635a2140c5252d62586c1c341af9ae63e0c3d48dac8217006400e807700b601c40d7810b1bda12ac14081db91a2076a140c0791ad20574b1a888f112225c44aa8daf1c061ba46d0410b8032042c134cd610e1e018a085c0792fca042a0edc0631abd06be00e807700b601c40d7801903b6132408e8d991ac21c846f541db8186126c16481db0022368c70296a100c614a4342888f09ba25c4c50969a83b7029c6d88da71f0636b429586f50bea52a4b2941af803a01dc02d81db035e04720edc07700b6030c00e82c9010e01c406dc06309ba2c42043c05b1bfa036c043801d00ee016c038825703b61f84977961d026a11fc1348d890df636dc365860084d336bc6be874d1c06302c60380cc83b701c402d8077003a021c06d82570cb236bc2558cbb101209a40ed961d0ffa12ac9ed839484d30ccc1a9931b082a507413c801f005215043808309197620246d795e503a2087c1ee95a318ea0744af2941d004a0cccb0e868b0a8200640df87fd16862e1419586670b8e13546dd4135809e03ac0e895370a16578c9d881c9046604d4ac487ca84af016cab341db9b1223443c340db80b6036c6fe41938ffa5fc448040db810e007403b805b00e212ac06d81931b4e357c6bb88d111f5) (ReplayFast.packedGroup 6 0x3f9a221c0191ead10de00c8cf4885f0064638442b80323d9a20dc0191ed5103600c8f64881300646c64407803238a21f9c0191ed90fc600c8c7287d3006479443e7803231b21f1c0191e850f7e00c90b287b300646fb43d58032437a1e8c01921d90f3600c9068879700647eb43c380323eca1dfc0191ffd0ece00c8ff6875700647d0439980323c7a1cac0191f690e1e00c8f88870b0064646438380323ec21bcc0191f5d0db600c8fb686b700646cd431980323e9a18ac0191f210c4e00c906a861700646fa43098032438a183c0191ff50c0600c90ea85ef006468f42f380323492174c01921910b9e00c8f5e85b700646f342c9803240c2160c0192195095e00c8e80849f0064863424780324172121c0191a1108ce00c8df0842b00646fc4207803236a20f9c0191b91076e00c902a8383006481c41938032405a0bdc019207d05d600c8dbc82e300647e54163803240da0a2c0191e6d04fe00c8e58823b006481e4105803232da067c019197102fe00c8e68816f0064747409d803230d2047c0191e0501de97c850280630bc432b402d803204ec7eb401d83820072015c1ed29c100761d2803f020a04042568013105d00663a88031028a00b404780b7003a2c3401580cf0102006403980772af213cc09f94f1028e05ac75a9231036a225446a915b0c763c3c34298390e9a1d14127872d1e2e3c54235809c80ef007400c807300620514016808f016e2c3401580cf010201dc26e813f0c7655e43a28f0f1e2a14a418288ef0b5a1d3405f8f17023a1cb203bc031005a00ac03189cb00ed006600c802d003a2c340158efc828b0074018802d011e2c340158ec8811f0074034c349027500b63a880cf003a00b404b82f2805b033c77a802b8ea200c400e802b00e600b4034813b1fba55e4279865120ee53c40478f48823b45c404e4069803a00b4178804b00560cc4b5491af257213ccbe19529108900b601581f3005600c4016806309ba14b41a4803f003a196400c808127b6000c3a2832d2c16225c44788951122238c896897122b6255408e970f0e9a076c0a294b303ee1a1400680692d22448c14883e305ce23948cb875f0cc619842a985a0828b0074039806309ba04fc87e90fb0a7a0c144778d510b5a20848b882af0a92027402490ef21362dcc0c9411d865a1d1400e8073027e403c18288ef2af216b4804874d202245c404e848d2005027618285a7089a5c84368402d805a00c404e8237003214b4067801d0102000cb05888f112a224489688d512aa5c3c67c8cfd2176421412381f729d65de40dd824d00d213a42378471128a0efa04ec031003a1964015802d019e01cc279813f0e9a3fac85d908521864fdc04f93e1270a3e8a016c01d2af200ae121802d00625874164802b00c500b60188019019e00b480a905123ea272a016c031003214b40a2809d0592018c1a48531005a02fc869409d803214b4067801d013a047485390d300064f6ca4381f7065a3eacb2894b329d2238c006908d17363d820a2c74500321d3486b8cbb21b1027600c80cf0692429a03bc0cf003a21945868ecc80eb3e0c0d580e10f5226ec46e88c1173622840068074806300c40bd82150a020074586814500ee4594290809d1fc63bc40b180b9017a425c7ce84dd1a09058e04e8fe3003a459429080191196081c868409d813a00748b2852106de196406780bd09ba058c245825682c7007429788cb0a61027600e80191196434a03bc145003a2c34067849927b6027403b816302e23f8c7a980b91de208b40fb8ac482e33f8c34290970bd222ea0b1c01d161a05140678499013a01dc0018047010208cc12b80b902ea08b40b182c10e5a19440b842c1819e07dc1ba416382c6007212bcf2d1ede31e475a8c7d09b108ce00193db003a03d414f83a50a622b842798690813b000c9ed80cf0932051400e8047161a4024787852d0032434c039823321de27cc1748aff09ba02748fb85cb1ee615b457d4233828a402400e8b0d1e1e033cb7a822d2aa60dd20bac01d0d0a058e328811c828b08cc12b801d26964f6c0a290970bd219f40b189bf1ea5058e0b18600828b00744df8003003a011c9868175053e05120bac74d003a4d2c382817521ed0a7e195856d038a0db212bc34704ea095a119c7450e9a43ec0ba90fc842b1d4473782150e8a0f9a10ac215003a05ec58680310e9a3a6461f8e1b18863a541198e4d019a39e2119c0311d3219f446c817b2d32033c24c9428842b00740bd9699019e12645868031042a1d1428088d91d3e386c352829f094e393429e83050d0a07dc2d68ba704661c04232429f8006033c24c801d005203dc9f08e791c5e073c91083a507662b8210ac0311d3105ee3a88031042a033c14f9059003a025c16080cf05b633e467e817b1fd50b0600e80cf02760b6c84290b70582454c7d142c18ffa033c00e813b012e3bd416089bf1eb50b6e06790ba853f033c03b9058842b033c73e417b9dea42dc26c908482eb123c19997c882c7067cbd240bda8860cdc0bd407795720072018c01d006255e43a88242806301dc0b182db006200740678175017a0074abc829f023a081e19b9443003200740bd84dd0f0e3d8205ec01d2af214c2018c2db003a058c0238077019e1264abc82f7017a04742e9800302e200c400e809722ae24bc4ab97731de1))) (q (ReplayFast.packedGroup 6 0x152a1abc0c32aea1054116849702a62af203ac4fd003e0c4c18480b726b614dc01c835710a201d21abc52101023164183853d2f32227445e955d031e0f0a03ac5212c3a0e2c0b8854b03aa1b2c1958074803f007c18542d3903e150439e82d306ae45c43e3986888b311cc30e43e1adfe553c9a39548803f007c22d411b8f560eaa00fc4fd0236007c25083e102760c1c16080ad0a4600fc03594e316aa0f0c3d5830887c30d241f083b3038615b4610862287c30b04918889522b6223c89681b52262561c19d81eb099611e42b6845907c1128608d801f094204ec18382c12462223c01f806b29c62d541e183090c06150434c87010605128608d801f06920c1c16084a10d3217f42a09231111e24dc896853300d6561c0f586710b36131626786dd17b51286160847980d60df65aa830886e71b2c1d2844106e6001a181c06b0a6644b449b9587226207ac19d84c48237128405b84f309fa04ec00f811b060605c432283b28607046c181824f0c8a0b22181c11b027614cc035854b036e1c04265856d053e1ff40c9894b2a9211cc1c381c1050a182442f8541103e11e42cd889f1276343a142c54b1012125c31c8aee823704ec18382c102760cd4960833b06ca0d841899131114623e42a5832508e60df456a82d9050a046c18192a288f3561c0f592851012125c23c8aee8b4f085c2a544f3816e148448684498c760c4a0d0c0e103421122250c6472c3a152c2df84ca86eb1ab406f8b0084ff0c242659573060d05ee24c811905f62b3a00fc30b08b609fc24c801f02f64f6c0568375065a537a1bac0ad03260c9ca6f417b84fe007c27e836f0cb20d2418285ad0b4e113427993db0a7a01cc4ce817b008e0dd40b891fd07650dd6abc93db2462223ca69912d02c612a4a75800d105e152a0bdc349060e55e49ed9231112e225448d88d502f6152c19681b5105e0e940068bb116aa12820bdc1b52af207040bd81f706e2152a023c8ef0d4a45c4b908948803f09fc185845b0932011c18285ad09e623bcabc8073003e13f409d853d06ea187c25481c10c8b0a7c2a5461f82761696183853d0c8a132a1bac0c30a421c0430f822d06ea1056aa985a4852706dc41a4189864a0a4c0c9401fa7b604ec06184a70a0644f40fb801f2d8a2b12023c4fd060a14f4039899d09860624323854b0c9a011c19997a5055e56f420a964f03c5193609f829f0999191e55c80b684ff587418595790c760c1403984f329e223bc29e899d19aa09fca974645aefe4fd213fc70106ca09fc92a462d8c5a24aa31fc5210f1d18ee3a7806e8c731fd43fe84c88c6b4f6c22d46078e32123c49387950b3a00cc2a587e91016162437f8607111e2f9c4e0912d24c518c609d81f28c5f04ec249462b865e152a312c701032e223a049c03b01c2024ca0b8874818334048ae842c811300e402f80890182221a1e7c5fd0a82499cb5e8671104e1ccc1e7822a8c4758740b8461f8c06146a30ec7fd312d186e02780eb059a074499843f9a30e0fe2232c7010f561e3c0f28e35154910d619a880d15b90dfe0d1837885d70eac1bf8470851302dc184832705110506ac3831881cb150421a8929028208ac23282eb0a1a03921d4c7970751161628686ff0dfa161426046198a3e078c1c5461581ba1d92306c9db09f65382305c03329c50f86ab78300872739dc1f083928c0b45ac1194601834e06f428045ff83ee02522f9c1b5022d17c6b10960a8bb70f0ca4383088ba70b042e8c37f078517365ec95dc8aef4e6419885768b9707ac20582ca8a4f0bc402a833104ea0564b8c92dd0a4d1726327889d2b891716019935e80131d3c004459f8b3e14522dfc4fd053e000a055c04101550ea602c89ec825f04bc1d44401a67610020a1cabb02850b1e35282c680130dbc0044113812e044a13cc279299114fe28e853e879f0f4c1e745b9837e1f4a2dac4d32c6508660e58218856b0ad4a3782b88b631d1c1f1439d83620e7462e45af8e8e07ca209d51908250b960f5927b05c91696172849e8b43017c461830907861994447423991e22a4c11c459f8692123211cc239021300f408445998692116a2c4c32f0169160e239831d06f915ee0ea854b141215e629083b90f421e9cc2245778e0609d464a4077866201da2bac2df293d0a0631f971926ad056613a833125ba0a041a7834d02b10a0613a83310501089e19587e2820f0cac1d281070521006600c82268233006408c431180320c420a9c01902a515ae00c97f4831300640c441178032045a2b2c0193045157600c97fe8ab700647794559803243a22aac0191a45154e00c8c008aa30064647454f8032346a2a5c0192121152600c8c2e8a8f00647484535803230ca298c0191a0d14be00c8ffc8a5b0064696452b803231ba294c0191939149600c8d2a8a2f006469745158032358a281c0191c8d140600c8e3a89ff006474944fd80323da2278c0191a6113b600c8d2889d7006464f44e980321a52273c01909d5139600c84ec89c7006482944df8032419a26dc019199d136600c8cca89af006466844cd80323a2a265c01921b9132600c90e08953006486d44a780323a32250c01921cd127e00c8ff8892700646f9448d8032377a245c01919dd11fe00c8cf288e30064850446f803242b2233c019215d117600c90b488b70064858444b8032) (q (ReplayFast.packedGroup 6 0x31640318c3908b9031601f96cf0189057624b815308c9048e0b580490d32162c4cd84f881db02b420a91c929c101fe0618533260501ce039807f033602dc076854b003e4a4c0eb813b2306126422d82fb02324f6c26581d9166503b600f8167179a075c02786a123061504380815d066a4b0413a931d0a1649a41b2836128964464337867513721ddcbeb917b075a0ae203fc073033602dc22d801f03ae013c09d8167018601fc07681a70276007c0b384cb0612152c0fe812301ba0f0c0d989de83fb18ec0f941a78a96007c0eb813b09961ff43808335258209d4406833b06c20d94a25876f1372158c0d381fd0706253c1e641fd80be15ac3fe85372282227494b862703b306cc1e141a78ffa07cc4a7835a81db059c5e681d7009e3014353858b2bce14844e7846d01da0ec49c082ad0c6e0aac3ea80e904ee1b8c27b891e8247007c09181210ac60e8c0d380030d96563419082df15c9069e0c983150c5a563203fc01f02ce27d42bf804f03ae03aca618bcd0276030c0d382b7078e0f241e294a50f0209ec117847900fd069e00f816703ae2f3438092c1253a0d84283850b2cc208620cdc01f00e626dc05b40ab8396059c1dd8439279e5f1a039c45b00e602ac05b81a7033602040bd41a7803e152c949928703fa0c4a0cdc1a702f655e40d3819b003e4a4c0c4881f060e152c9ed8499003e013c2a084cb0ffa1c040619527078609ec96481ed026a2ea20d3c19b003e069c0f986050a960c940ec41a78336007cabc9293060e152c24d81a703fb0c9426581d98ffa1c0421a41a7862a091c26f853300d608ecb8b85c88337007c0d38499033605ee9ed817a8337182407581d10336013c949816b2986048430d8b4b2e8a07f49ed81d883fb1a7c40f886c83b3152c0a9863917a9069e943801e8313054c14241498312152a09ad6970f9608aa055c073016e02ac09a814882a332ec4044135860e007caf281eb01d607440279293026a0b042d4885f0996152c40481bf0ffa2aca09ac05f09c22f44ac340ab816e01cc05581350615052621083330b8104d62a0957901fb1c041a9833303b102ae05b801f03a25e941854073860e02dc03980ab0612007c8b59799113a4a5c2a596df01f902e617d8119156d02ae00f854b06125e6444e929728365b7c26540738156007c05b80b900e6081c24986050b4e07ca039c307061201cc2a58b6d01fa085cb6f8967062903f631d84de80e701cc31d802c80e70c2400f86d50ac607440b5804f01d604842a580fd2f8601cc3ad812b87ee0eda07ec4cb01f706fc10b954900d6091a05cc01f0172081c249823303ee03ec1ad854b034e17a4b6f897522520ccc09540fb818604d205cc01f0ca2030c00f80b901970ccc284941c8157007c04cd16b016d007e00f845a80eb30ec1c583aa803f13f400f80ab00ea150404c823706921a8406580fb058252242d48597105a03f207dc6a1069208dc01c805f01960c4c26582c12d9e2a5450c888f03520f0c0f5912d2252482204cc64b0072017c38e830704ca03eca46814d24620b042b694d309ba026444986c127b6265c1d188890e9653fa07dc64b0e3a132c18382650bfa1a640a681b524620b049c1889501b607ac46a83010496214c12440d5ac3a1262055c0750a82007c06a80ab0b52165c07d86a1152a20b407e94751262456c2b683c30bde06b4c06862703d61fcc7e4830081fb2a5435085a90c2213742698997022a0f0caec94ef0bde06b42ee85e308062d5c3e383fb060253fc3f993db0b7903ee2d4856d060e05340dc95430786217c18087f30d1a25dc23b854a8157007c03a80d50102316407d86a10582555c2a080aa81f7555c18340d581aa03ec26580b7022a03f207dc4cb018602dc2a086990bfa499c2d4863f08020f3a06ac08118b2035407d828904ad03ee26586a10a8200e413f80b681ab020462c854100be03548969129099617f434c80fb24ce176412b94ed08020c6207dc08118b2143a06ac8852f8a0c1a065c4e101aa02ac4e584db09b2137c06585fd112224b4a5696352dae221407d8a5081571384a3a892b126e59b42cd8533098e24d44468931115a00e402f80a909360e5c894912d0ada192ca56958722622944b2b81490e22179c0fe81f9057e054407081ad0dee02ac46d827128b90a2629880fd049d09fe2fe91a9295a2ff20a4d5872262536c0a4965684cb13842998039029a5f14a4a8887110a07c4496912d126e12cc25891312cda12dc36188fe826718a431384e90bda17ac4ae407589fa04cc03a8309222e132a099c13309f9098694b8183adbe152a099c133061105ce14f81c0826704cc03a801f02e602dc26585e903060f941e141838ada07342a581c5064a1ff423e85bf0d82014419a8275056a2cea0b9c13300ea0c4c29b849b016e132c2f48405078603840d681ff28b250940c14133861201d400f827f010213742d2870e80eb13f403a80ad003e00e402f837d2d9e0c9c44880d5058204541448309060e14dc89386930d4e0f0c0f581cf08ea1714130826508ae13740b9868e81ab00e4b6788931112223c49b912d064e017c054853301aa561cb36833f067a04cc01c849b072e24dc19384e129161044a5a968d098e28ac171925886fb0df4183834906250df602f837c88f31b8c24c8b0680eb002403a438b896a) (ReplayFast.packedGroup 6 0x7dc29b805b27ca08ca000c10f011602b400f936b02220004300837e8003007c9b5808103ee03d425580890d02192407d8129111e233c4ba82730496093445a800107d61fe406d4129a25a5dd40a0408983ee0de42fa87a90112223c127967d2c165f0c26f82f102c5044600f810f0b1e48ac27a816b00ae03ac09382d50145043e183808b021e044420a81290856124c1c1803b036a017c30641298a6e04a41cc840903464f92094c1b524624f9444791290ab90446184808b00b607dc29b808b021e0444204811baf2e4f92088c1f70a6e007c0da8b5527ca01ac119837705b5043e08883e90116007c9b583b30386326c275849f09ea0134b248897111e22544d5915b256a0efc08d85d90a7a0c142a5832f0ffa08c4286806f021e0aba08dc49f126e44b42f48537003e02a403595872f1244c4379833b0a960cbc3fe842d0462194c28394dc8223022c077830900b71a042f4805a81f7007c02684f50c92158c25d8507288e0c12077c01f01334dac265408b803e022c04c858f016e147ca06953b060e132c184854b2dbe25d4896979910fe0b6a06dc54d2dfd02660458099060e152c2658309019706fc45889e9085e0f9c06640998116007c04c853d09de032c28a82072b02124c119840900a6147ca679115037214dc0fb814b0ac61634a2a8975225225c42ae84290b3616d2065c01f089a032c28f81431925032e182859b0116129c28184cd0a6e07dc2148261130502660458099040e124c11982db10fe152a04cc08b0132032c00f940d01b60c1a074c9d912c5036e2b1854b099603ec18440cb803e13d488a851f009a0d54bdf854b081e462c168877105da4aac31c83748133007c27a808b080e095c03580990a0613340dc84a707c202e605d86ac8133101c12b806b094e022c2668503003e13d402696ff2c7630442cd8563028e12ec2ee85e10a0e1ab442d8d508117026400f808b09de5ddc05b408b803e14749b580c30116014c310822d082a032ca6c80b881ab0fa425a849e81430b6c103835b09260684204408b8b0e14749b584070a0614542538035029a5e64428889d09ba023446f9095097204fc36082270a950226ac3889d117a538c0d1973c80e720fcac3401f803e116a02dc28d0a95007e039801f0112016c04580a10d4216a441685972af2460c0b380ad069205ec02a82ff01aa132c1898b0f0786224c17981b1125e036c26e8a392f825474360856305b258bc4dc8111075a0a8206dd57900aa0bfc2d486a102ce32c4a0185e32b3616448de92290f8e0fec97d82b281ab036c8af40a1aaf20c2a045c30900e60354074805b0186007c01480890116028402f803f07ea0f0a050c4a909be02841bc408b84be07ac0458693052d03a6039859900b5035602d808900e602b400f80c301aa18c4317813b2b02154c0148b0f0466223cbba835b04be083c105816502f503569cb859e818b04d47e4405b88b601cc09680c30112007c02d80d509ba018c08d805501de03a406284cb111e0c4c894832706160f0c3aa8147060e02b40de97c10ac618549bf40e98b52162c34c80db04a6286441397530456177c07491b7024d035602d812d00e602b4044853d003e134c06a852302525134a0189970dc6006c22281a702f60bfc3c08591033605720d3d44d007e0dbc03184cb0cb209cc3c088950b22456c0cd899f0786185c183419b8f8a0e02094c05b00e603be2ed830681ab016c096808900e62c4420a80d501de081c24f819b079503be03980891622176a06ac0c300b60224588822d082a2afc00f858b158212b406a8ac480b701cc096808900b613740318313161e223c183830b225a1d3cbcc8301075e0c2202dc073015a030c00f8089025a016c291853d09a623bc07786090b52342ca01899710be1ccc00d807b0cf208940948ca10a5904a6a2680eb0f160f74a7c82bc81df0c1c03980c3003e0224096805b0a7a132cb3b888f2efe0c2202dc0eb007e162c0e995211812102c07784dd00c605ec02a805b0252152c04584eb09ae0e8c0dd84732fd103be0e986032762302493d858b0a7a134c47780ef121e53e412996a307f652e2096c0890ca2007a090c1bb2df10396941815b14e502260728cfb0242039432c836f0111048603980e507360e8400f804902d62fec0908563033e091447997c081cb116c072812d0111066e1938692811301cc62c82c106160c4c04483270aad04b6072813b025a039403980ad0a46022c18383130e9e174c3d5806e825b007c03982c129d206ca08dc9cb000503960398599034e039408d807318b2066c2258471091a1a7c09680332c0a1734237411b81ca069c03980ad089611c40eb852308de0f0408d41d780e6007ca74829505d50396061801f00e6069c072854b065e075c16041d98b560b4a0ebc03f0aca02d444a88d5112e246c0d98095060e132c075860903d616e49428300836700fc18394e30785039603184dd0d32162c62c804902d653a427c80e5236e36fc09341a7834e01cc2a585650366112c2388467065e17fa0d9c56500fe00fc19780b5036622542ec82e93092093a0d9c03f00d60c24183825d0995069e039801f034e316403f854b00c6112c233848d03760b949f241a7815a53a42a584152392069c238832f0129069e20a803f0b12223c89695870bb20ba4a4383188337)))) (q (q (ReplayFast.packedGroup 6 0x10241d280e1286e110408081eb0589024609d80911535015e0b3858f00ae13d49ca922b1b7e02ce16a8126813b00141e1408b859e04ea03fc01f2a4a01ce00d80050a960f0c04f83088037007c0008073016e58b400d851f088a04ec265807f02320bec2a587fd025a2b4203fc073016e05b400f40738892006e00f93ed016d0016000808b0d421504304859d152a006c039801f237e0274002807f111e1c0418182c0813b04ec318874f0429022e039844880ff4e742eb407380e6150400086a12cd6166c54a801b00fe017c2a0862b24da223c49b82c10a66131203fc0730a82000410886a10c1249ac00f80fb05ae0c2a039c01f00e613bc03f84f500360004bc191bf01520c2c265961d0c5649b42408897111e225444c891b225a456c04e93a080e7007c000808b0d56123c4d9836f0cb25e0c039853d11de25246a892c908a101ce00d961d0c56007c000808b0d56123c4d98073237e0014185805f00fe0c4405480b10902225c44788951132246c896915b01920276229817906120b042aa82f709fa000cbc481c301c61bdc37c854b0ffa0e94bc0843f0ade104a039c36f0cb201ca045d61d003e006c0009783237e0c4405684cb0a9615cc2c4889522b60c0495a830880e74e549c293228037000400f82b1016d001600f80012f06132a000c307013a022c05980db0186000400f8005064e01cc3a7972f111e44b48948301018e5b242d4801b004a0312063c701103e150416d831903da5bec063840b0676128c93a407381b6001404e808b0166000400f8135022205440f6967d0066048444784fb225a44a40ab80c6800b036c04e808b016601cc000801f062a091c0f681a3199a050426f83e3000a54ec2fb907c813b022c059807301b6027419385d0813b0c5430581f281170c1c04580010c1202cc03980db01fa0c4c3a783272e5e223c896830110be4a142d481eb05b6031c19d846081170c1c06d808b037a1844000860900e60274193809503d64a142a58153092e2024995409d81b6022c0de86110a66000430480b300e607cc9f281eb250a41f43f98153192d022e04e80010166036c00f870118d608cc9ce8897111e246c896808b2b0d02760398001013a137a059c0db00e6000400f957909ea4dac07780b30bb2093c123831926860c9c0f6869f07da5ba417380dd02d6124451d87c32902028a059c0ef003e4dac27a80012af2013406d807301521274035810f07660f2c7c18327036217bc059888f0e0244b4898833b01260fa42c7922b05a2344a087c0ef003e4dac03980db0002043c1e083150e9e0c9c1b6972f0d3e207c312410f89be0de4088832706f503be000957905820c1c07780db0002007c27a81290a95022e0f5808a81b70c1c039810f01b618440008541003e02dc8be814305f604642a5847b0ffa2b420a1d31f003d043e00095790582043c00f84f501b6050c00f821300d614cc0ae814b0a56252c1c2415d8aa2252c1f8414b803e533c2c6857d0ac6000428f8445222a1504a2b92e70d6a146c68985e7067601ac2999141113a4a5c308854b16da59920a1c06b0a66043c00f80db0c2214044a5840703ca204a087c0b70002260400f40fb8c124aca06dc0db099501ce1838073015a000407d854b2392050c056861103ca4724087854a8287007c19780b3111e44b48948143029604d40f6815127ca031c27d8157867606142058205254e5b220a8c233199a0b6a0a5d12d19020f0a0a1d57926d625bc12740058bde06f434687f3209e51444ba800522524dfa0a0c03b13b613ec090413586f2333418c4111833e068c1bc851d1a7d03ee000854b00e603f40de8611015a0cbcb978897112a246c46a8135000203ec3dc885f09e103ee03980fd003e00042a5832f2e5e225c4d587fd037a1844056836f0cb203ec0f480570602044437994390b0904d6b7c85cb092904a60de8611015a0cbc3fe972f012a225c44a81eb1236456c165840b087a09041c94121a7ca538424382da8117152c1978609015a0b2c942808a81fb0004265809d854a007a045c4c908160482039c01f00020dbc32c854100e613ac2818455013a03f2039c01f00021504045861100e604a428f86192a7603f2096d187084904a6039808b0c220004300854b03ca043e3fe80fb82a22aca039c00100e6007c04ec51f0a82063a039c08b003e000403980570b1e32ec2a587fd037e03ac30884ff10121a3423b8b0115662bbc16696932ac901ce0398515013a022c308801f06de19640008407037205340f4854b151e1ff4559880910be06bc08885c30b764b9c286879d097101ce0458611003e0dbc32c800101020134abc84f501f603d42c780eb289205ac109922b024e1434923854b0a6a152404e825707460b54088819f0ffa14cc03584ff101211dc03981eb03ea07c4bee840b120610ec5898baf122a0fbc896815722822cdc45940fb803e4fb40458001003e0dbc32c809d021e143408884ff0fe6101c0dc80fa8223076442f410f89ea01343c284bb088a553207dc61103d22024559408b803e0dbc32c80010a82022c06d84cd0a9e115407e40db80021504104801e8117007c000854101161294266408b803e188405b4001860e0c24045810f015a007c0fb800100b647242a580898a6e027c9f2835a80b7163c02b80c301ca016c2b2854a80b7) (q (ReplayFast.packedGroup 6 0x7c83d4045805a12ac00f900f005a027c02480b3018a01c4255801f0186011406640718956007c0069487183652cc257807120690116062802d190a223c89688971236027c01f84ab003e435c83d94e32b0e3f0c0f594e92fba43d402284592139033605680fe818b194404f40b3805a1b2c04f816b009200b4255801f0166031464282992246225c447856314a6238c00383a3024e03ac7e140c5805a12ac00f852e81670b6404f816b005a3214449892f1b8628e204fc02d0956007c00685b1083500b622d802d052e4dac09d80b3001a55e404f83e907c617cc1739251113a2244b3d40b38002003420d83df225601240b584f50b1e008c05180b3245500b632580090059027e0b58049092244ac27a858f0046028c0958126805b14dc006802d07c6138c0fb84912256204c0c9805d033e096a033c33104ea486c20b89e280b700cc02f800d110e227454840298612016c01495cf113a2244b29854a80530f0c014830880ab1b2c00e402980b6025429c80c300ce00a404f858b05ca039461b8055113a22442a593e5163e06ec0b8409f80ce00a402d80950a7200341f481f7023500a600680c3005213f2044c00d09f9019e265805b0b26152c183800d00b6164c0e38033015e22548ad86f100ce0fcc2928517237e11744cf965c80cf003402d8593012a14e40e393e503d600cc057888f225a4fa444a915b0de2019ca5182010bd202240e584fc8113123c01980af11262224447853927ca07ac02f800d0ec2051c0b38085085e0f9c36d8a2313cd019e1f183cb20fa059c2af405bab02003420485530926025429c80c3013e081c0fb854b0112016c0dd848d007e1f3401594e1042a08cc03586a50b1649ec53981d305b6190c0e4815b024a019c40183b480b70034204809f040e124c02d8089813e081c2a581bb092607dc044409f801a102424980c5091a46fc1ad809f0a950316062834903e503161b785af012900aeaee802b111d01fe2f585ed129901a6aa884d4807726ac0af402b92e244b429c80c4803b1bd41979146802f1d1c04a400d812a1d1c0008559001a005c183400d80d2116c03f849b2462225c4498899135624bc00e800d00d6094401d831300c6000c18584dd00ba03d4015403b8dea0cb4b0386cb22ae139c2b68571105e1c6c49f87430f9e45ba015c1fb29e1007629c9231111e44b48a08343007606d4a7081f516aa1fac015970f112624bc45588971236238c4d58899093601fc0348251019a155400e40cd86760c2c189800300960bc42bb401d8dea0cb4b0386cb22ae15b42b485710e361c9c00e87430f9e1acc3ff407f819a0c4c02f80d1111e44b4000807e81a3033400b926d24621e22066c0cd00d2116a066c49b00be005c01d80a9019a0cb446196070d96225c447889311c622244558307036a053404280f92621033600b8307000215640a6805f007648c44498889010a0b64447912d0a724ca419d92f50005007619781b518420a7c00e83730ad2053c3f885fa818b1a042f481f708665f44ad8402b836a00ec01540698002156403481c30c22005c07a80ad018a59244478899225a07a4048830a818b13d437a80170a961d0c17b8555060e410406683c3061255e409482c08123152c3fe85390c224ca4559872913e2202455a825110ae1f6c55691870c262aa2034c0170a96132c183936b0a3a0b0c44988ab1112225c471832f00d20c2c001814d2f8a137411c4069a6d6425426e97c5061500862be94e4802f00042ac80d1018a0cec010834105ee0bcc2aa83130122005c4f0800309ba01649cc871f0fc9005e01080d1012222548ad88931156225c48d88e31356226437a80c50aaa0bdc1a28237007603d4056832d01ae05e4bc1854b0ae6132c3a187fd074a110438d843f0d921b14034856708261f641288017002a0a2cab0810881af0cb429c802101a20244447912d2742225c48d80c50682196405481a90b420f0c09882c1208a17bc0bf84cb0a3a161ca99854b0fda1902068c02100be00ec063c0010b32156457c8312818b008404a85392652227444880918586152a045c01f07bd01fe8a5855880d35e040994021812a1c7403f80690616116c9b584cb01220c242f481c301160dbc32c803b004219ec04ec0d70a950256000855880d301a4185409382760f6203fc13b00e716bc1ec401b8a0600442a3400585be00dc44488e12f1a4072000c0050002007c00d80ad00fe01cc35080910a960cbc049858f02ce480c04e83c309961ff4185809502320ff204ac54b065e49b444b891b111e00cc02f80ad0fd20d4c16087010152127404a8197223249d413596ad10ea0e8c0be843e813b007c03980010126480c00d854b065e001405680910d420c2c936888f2c3a0b04380912d2262065c19d8f4c8127006c2a5832f000a02b403f87e9003e000403980910d4202a40f38203112e223c449891b225222ac04e831109960f0c3fe85ef018a017c65a860706a62024519809309f90276002801b003e000403980910a960cbc101889522b6223c894912d00fe02b40f387e90d42150404e84cb0ffa17bc3138563018e017c38080d110120ea440f850b0a320aa40cb81eb24120b9a063c09d000a006c00f800100e602442a5832f040601fc4479129099644b4ac0840902624ebc38082db0816111c89840c582ea) (ReplayFast.packedGroup 6 0xf240bb82ac802b002c265400f85be160a005c00d016e152c0058017001e007404a86f5001600b429c80a9006244743fe842b028a17a400a400f805a002c88e854b003a003c04a86f5005a002c05487fd27da076c1958017007e54ac4d286350e350076016800b2f7e3f1c218400f805a002c061849b27da005c0078051066e0d1c8b2854b075614343fe855b2436203413a918f08be08d451b400f805a002c88e802d27da126c0ed854b06561ff422183a5066629240b48a3e80170c1c04a800b078600ec007854b060e00b430887fd003a011400f80210612025429c80a9019600a42044021888600842464045812a1bd401f85e92dbe25d4433849b08b500fe23381730855007627e87fd005a184400e845b0b7e007ebd282f1003d0076185845b012a555c26e801d0e1d00c614f81c1005317a424d86f5005100864588466801f003c18340158936241c022400f812a002c1e1802d01ea0082005c00b001e14e400a800b8bde1bd429c85c904a2002c462937e8053141416e4015802a540a00fc73f24924a8c0c687a52a52471c5a58a9715de08f4564401d803e00a4010802b0666152c3a386590dea14e43048001132e500c03e802500ba01ecb8c83dd003a07ac01880c8803b18245cc89b5003900c645088d5114626c4a0186dd0b5207ac24a8031101e19a492f87310bc6100c19d83ff071100c62d4853b2af2146433782150cf644d2014c7b72806090a010c02b066613f40278b82803f130c00f84fd00560ccc261801f03a2095401583330a9606fc3fe861100421dbc1f880cf07f207441958b42804300ac19987470cb2182406184fd009e5794a8f8b870042087c186834d073d00861998609289a013ca8f80eb03a24ec420b9537007e1434a61827929f1007e2a587470cb21ff437a802b0c2200c400f9115299e1b042b1802122ce0cd40144021a99e163401091150a3e152c19982f325ee01243bb80672311012607a91872782039c00183a500830cac5db403fa5ee086c3c0401f803e0c2a018c6f5006200fc24c80f50a961a4431a8af515c20e94c2a81da807f02f418940318cb24fb488a94cf0042135c36085630b1a4bdc074802983260104018401faaaa116a00bc0170626447404a802900021a8400f803f091e1d0c1b6403f8d42000400f8029007e005c32c83990a960a7c1c391650a0e142c52b850d066e15448c7834f05de0e42022c32b23ad00a688e84fd007e005c32c854b159a137426880290912120c387853b09a6566a014c03f002e1964350856d0086152c56684dd09a206b407080f50bde08dc325802904ce051c08188a7115644a44bc93af286e55c431381f9083e108c3fb84e9131625a4387864b098616a49c185a30a162f2c8b2971c805300fc2f78095093607ac1439436803f08440e6802916f6007c23182a8807f116c00680b700774fb4016c02d012900c62a581490ffa07141d2871b135222ac470957c8057003405b4029891e0e9a00fc1cd2ce2271a00ec53b0149003600e830b012a007c00e8029001a1bd4044803308b61a642c585fd0a3a4e9494f95330d82067c3f680af0a9600ec44b401f803a00a400680170cb2022401580310e1e007a018c6990b1609642fe85a9132e4e0c12985dd00fa11a4a7c402b89ba007e0318312801b025400f805f00662be40068312803f003404a801d0b5d0036265800d003a0c2a006c08906de003432c8349003a00a404a80330152460c00f81310056223c01885ef208a0b02018c045063100ae05687e9015d007e00e8029230608dc04a86f5006614e438e80a90756122c23f85ef18ba0e744478891081644b4822805b265211c426e833b0a7616a49668068801b025400680ad003e0fa408b95df111e226489681e90121007e04a8033003e09cc447912d078627ac183401f803a00cc02f80950a7200a4006854b0aca1ff4197858927ca120444b889303d60cec1a1891b11125f74ba5840b087a11ac1c782d9010a08f4294812e803b02540448651003e000c01884cb058201ac01e8049007e00ac063801d0d96112a024c03f0112007c018858f00ae48ac36080490582007601f803100d600742f883b2803b00fc05485e9208a269400e854a8093058c16481710bd2127403588a529d500fe01f801f000500fe01f8031099500fe044803f093a1944160403f807e55e4184403f858202042aa803f0a95011682285ef078500fe680806b015200f44478397112e26ac44c801d04a2015436486c500fe250c27285f8803f003427e800d003e00c401f804500920bc45d9836f0cb2152c0e380710aa20562038c0ab03965f1c3b787b30f6a03dc2e3880719d613c2024c40d06f2153c0554045807e00c400f800d008a10341bc854f06de196419882750091011601f801f06de1964006833104ea01141f484eb1f06012696e8280808b007cb5486c10a960cbc648801c807f003427e801f06de1964293801f066205e413a82f1062e012c3b7944b0a261434a24807680630114044801f0a72012401f844f003e00c4a74816b23ee36fc02e812301d9012602280890ca2007c01894e926d614e423883ab0896076c03581a303da096a022c08902d6007c9b5836f0cb20bc405184dd00c610dc29340318062060200fc01f005b1d1c189401f805a12ac00f808101260114193802d0956))) (q (q (ReplayFast.packedGroup 6 0x12400c801b0c060034131845a801b0c1c05b802d003212ac00d836f0cb2025c00680630a8a0d7426e8c59007256440788046804f02dc00d8603009e116c3528045060e009c00c807906de196400880630ab21374110868e808b006c301804f08b60114183404f8b0e1474a8940458032006c352804f012e0c2c05b8045298e0b02022c04505cd013e2c58876808b006404b8195061500e600c83c707a60874591401b8032013c01480450036274c05b8019012e0c2c22d8039060e132c18481bd0d02014200dc019012e00f4111869f239a006c22d40458032013c0148097008a116c02982230d3e473400dd4410036015662c8062808b00641b78659041a123c3558919008a26ccb654053899602dc001830908b60d2418385e90d0203042a5404f803200a404b830b009e01348e68307099602dc18481bd0d0200cc028c5e90139013e00c836f0cb2083424786ab123226cc13395d906b201141c6838f01b2016415185070982173c25e404d860e012e014800d801a0062024c00d084d00b600c802d0ac2175427640458032025c1ac8485230900d611180d906ba00d2021c019007a261a020c11f003100fe111854327a900ae308803d033e1804983802a807b006496893ff050500ee4c886090cd6207201ad14508c62d02018c49d006e1bd405b80a7226500be2a1801880534bbc00c40278f8e25f2004c54b061600640048029004d00b6c0d824280532c342c3845a804f002400c8031003201b40168237004e1ef4025827506be61841b1802905e65c42013c019012e064c2398163028a06e408280cf046e009c0f4813f154a0c8c00c809703324adc18d8b2b16a6028c22d84dd2f5900b61858019005e4dac01640318b1e00b2017c30b046e009c01780b6804f0064013811308b500be1858019012e00bc018803b006a132a01dc0090ac60064036912b23ee116c26e836a806b00242b18d01112a456cc0288931156006404b802f006209f40f4803508b60dac26e86912c9a13f201ac0090ac60064036804d20fe13d472e814711e20fc411f842a806306ec0df84cc805f0ca418e80be800300041a5402d961a116a014c02708b5002600c8b0d0011009e58680188013116c00c8097027601b4026936b005200b400494051612459ca41829b054600bc04d818b021a078a004c019005a00a4013936b009a025c09d806d032209d41b3948319064a6401784190ef200240794029a81a00a4016c019012e0a0a014c0b709ea006404b813b060e000c01e804d097e04dc3608019290607ac04c81bd2bba225446a802d0c961a041258147005100b600c806d007a57744479129290607ac3808367009a025c01883cd005a5b240aa8d1280630064a4181eb00420c7c00c806d2dd20fb4009912305b2466c27e402d8032025c1e68223062900ae2f981b9080d00a627a802726d600a42ee85e5140616ca014c019012e04ec05c4027804e0f5c1e38019012e01b40b082f91649009e00c907f00da025c27a8161164a009c2ee85e104d220cc34f806e804f04e409e83db07a60f1c02684bf054e2612010c30904460f0a00fc74f06250066000808e802b1c9c007400d80221562005d15b0305002613a931f00da0a7420e81e4800302543a3800900020c22004c313001257dc04a4009802a00ac4c98003001600542fe802b0a420b1c94983b9001213f2005c02b002a1b049bc86348013152c1d2832b005600541998bb50932462467286d30d721884a2540018042003405b80150626506c00584cb003e00ac290801909fa000401480090a5e1bd42a596f3007d0026014802b0c9600040168ab90012009a016c4fd005600a400f849b0a6e1bd4a2f8ab92dea00d2014c01f093600ac290801909fa14dc000802d00620f6410386f528be0d6c0ea8c47005205d2018c4fd0032000401d852f029a5e6444e88a1011a22f446f88d52aba00c201dc03b00320c1a01fc49b0a6e192c20a8f830526516201dc6f509fa007c24d8537029a5e64a2f889d1142023446f88d50063152c0fb84fd003e010c255802b0a4206dc125867b07860754a1a8c470ac618d40838002805b00ac00c864b005a0004039802b00a2006427e801f0086000402f8031004e14bc08e814d0aea5e62018c05f003e126c37a950b006200d63a38314806300ac0288019018613f43258087039226b43a383cb032605342bd401f803200ac325801f062600c43a3808a8063014c016c0bb06ad007e00c802b0c96007c0168ab9091900b6029936b2a7a1884050401f89fa00d401585210032192c00f88512f32137444e9777117a55741d581d5188e076c014c3330a9615e4485401f8896152c31080d51f05006601584fd003e00a40168019062645fc03a40198056007c014802d00be0064000849b0062009c6458314806300ac9ad8028805b4d2c9ad81f28053006401584fd0a6e000400583d506f21bd40ff80290466593c2a5824f03561274a2c402980160064085401f8e8e00041b7801909fa024c1c583948033192c00f8019001200a200cc02b003e192c000800b18760d1c1ea84c902c6204401680190ece0ccc414854b10120cac5e1402d987618e42a540198016058c199854b10120ee400c8040805341f40008743004d00863258008803f192c015883300de002c61d84ca803b11cc2a5401787b6) (ReplayFast.packedGroup 5 0x1446988f7178e130c2a5802d08e6003cb6886e1134623d40008453049206941e14011abce0c6c01593a50d820174183800924661374032901d110a24dc00288f72e0e00542a5400d816e000e006800300ba0c1c004802305be003404080ad00360084008400d898600340288035007e116c9d28057235a014a006c05100460174183800900660034058889522b6223c894803509961d3c180804503060c22022c05d007e116c2c782f3022a009c1838047103e1a7c1e1816f03d601140c396e080bb00f402dc01f00a900ae01f845a803300ac00c403b8076006202cc8e70031002e005818880af16dc00c4055801601ba00fc00b003d014e170801880a3002c141404f92c20062026d78b0031012e00592b680933a8c00c4047a39a0062022c229003100fe00c800b00c100e68a28018806b0da400c403193220062016c2bb003100a68b08018804f151400c402586ce0062011c00b0625008600583388037002c17d401781b20062009c2230031004618f8aca801b5cb400c400b8032002c3f38019135e0064008827d001600f42c08023015a003404b830b0ab20f0c18482c10dea0cb42fa849d006221240d884fd0302132a008c00300324ddc005c307001600341e1400b8096008401280030032008c0d18097061600cc057888f2252006cbf9863d002607bcaae8895002e116c00893890016132a008c0190a8a0042012c0190046068c04b830b006602bc44791290096006caae84fc8037006c1844021ac3a012a00bc0190046018c04b830b006602bc44a88d5112e238c1b7832d0d96308414891230f26020c00b82490d0e248200dc701003600649b98023004a1af4b648633089e116a00dc01906ba150c9f1800d116d004600c835d001a2f6c6a886bd116d003601480b70032152c0068179012e0c2c019801b004e0c1c0dd80af112a2354008801903d60c041b880208023006400d801108b6025c1ae92cb00a9009e3ab801880370044006804d0692310418040118022008c8df801a804700a405b401b8032025c1858033002208349aa8919007a00a42a5800d004e15cc1a889d301a6036417e80230a220c6c0ce80b50816225c44a891b22b6006c31c8301087e1d0c1d2811c804f006417a80118032009c28e86030052047cb478010804f009c00c800d0cf6037c2a18034804f00640068027007e1ab2013c00d0a9618e4a16401b87e610ac95a840c8023006400683bf00220f4200bcf510495003600c801b0d4a00a4006820d039e4faa006c01900361a9404b800d08b6161c29f80170032003422d801b004e200c400836f0cb200b427780f116fe563c60b402d8032)) (q (ReplayFast.packedGroup 3 0x1e028803f08b61474013800710661c0402c800c800f001c007c03d00a9001e183803f046e116c2c3851d0002003c02a80590d32001c31b400f8a420124028400d80620ef48d58028800f001c0ef4005807a00bc54780051549002e00084fc800f004c0178039061e005a002c04f00950006000803f08b6016c02682c08007002418340018046000c000805d0015000e9e680270056003428f946100024c7c01287bb231204dc2c793b908c2183a000c003016e00044e295e6800300440ee802b0b2a0174183800905be4e9436095e7063648cc26e8065203a221c46f8007074604940a38037051e09bc1368885126e) (ReplayFast.packedGroup 2 0x70002016c01e8003001a002400584cd00320012005c05100b600ac28f803b00810026006800b0011000e02d803d0022000a005c14d0015001600781e100090046003805b007a02b4000804303c21fa4002800b029a0c1a002c011000a016a008c00d003a008a007c0070085003600f800f060d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42210 : (runProg 6 (evenMask 217) (s42210,get4 s42210 0) p42210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h72 h85 h94 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3187,Z7474,(R u1 Z3 1)⟩,⟨Z742,(R (R Z4004 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1427 91),(R Z6000 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z6873,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z141,Z3339,(R Z7688 u94 94),Z141⟩,⟨Z887,Z4672,Z887,Z887⟩,⟨Z1632,Z6226,Z1632,Z1632⟩,⟨Z2439,(R Z7001 u104 104),Z2439,Z2439⟩⟩,⟨⟨Z480,Z3569,(R (R Z7851 u52 52) u116 116),Z480⟩,⟨(R Z1041 u116 116),(R (R Z4887 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1885 37),Z6562,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7146 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z639,Z3750,Z639,Z639⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨Z2148,Z6747,Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z7301,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3246,Z7511,(R u65 Z23 65)⟩,⟨Z764,Z4140,Z764,Z764⟩,⟨Z1505,Z6040,Z1505,Z1505⟩,⟨(R Z2350 u38 38),Z6901,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨Z191,Z3386,(R Z7733 u104 104),Z191⟩,⟨Z921,(R (R Z4755 u8 8) u72 72),Z921,Z921⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6328,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2468 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨(R u54 Z1108 54),Z5067,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1940 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),Z7182,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z672,Z3791,Z672,Z672⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5217,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z6775 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2979 121),(R Z7354 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3273 56),(R (R Z7553 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z787,Z4320,Z787,Z787⟩,⟨Z1526,(R (R Z6086 u52 52) u116 116),Z1526,Z1526⟩,⟨Z2377,Z6930,Z2377,Z2377⟩⟩,⟨⟨(R Z298 u69 69),Z3446,(R (R Z7764 u52 52) u116 116),(R Z298 u69 69)⟩,⟨(R u27 Z945 27),(R (R Z4775 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,(R (R Z6386 u52 52) u116 116),Z1763,Z1763⟩,⟨Z2541,(R (R Z7064 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u91 Z557 91),Z3654,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨(R u101 Z1998 101),(R (R Z6676 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z7228,Z2858,Z2858⟩⟩,⟨⟨Z688,Z3841,Z688,Z688⟩,⟨(R u91 Z1378 91),Z5500,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2257 108),Z6804,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7391,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3302,Z7655,(R u1 Z90 1)⟩,⟨(R Z825 u72 72),Z4528,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1591 91),Z6178,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2406,Z6958,Z2406,Z2406⟩⟩,⟨⟨(R u1 Z411 1),Z3491,(R Z7807 u104 104),(R u1 Z411 1)⟩,⟨Z1003,(R (R Z4832 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1822,(R Z6494 u94 94),Z1822,Z1822⟩,⟨(R Z2616 u52 52),(R Z7110 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u108 Z600 108),Z3708,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1187 85),Z5132,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,⟨(R u57 Z2926 57),(R (R Z7261 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z719,Z3880,Z719,Z719⟩,⟨(R u27 Z1395 27),Z5953,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3138 121),(R Z7438 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3208 u94 94) u118 118),(R (R Z7479 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z749,(R (R Z4020 u8 8) u72 72),Z749,Z749⟩,⟨Z1446,(R (R Z6014 u52 52) u116 116),Z1446,Z1446⟩,⟨(R u101 Z2317 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z164 u8 8),Z3353,(R Z7696 u94 94),(R Z164 u8 8)⟩,⟨Z901,Z4704,Z901,Z901⟩,⟨Z1649,Z6254,Z1649,Z1649⟩,⟨Z2449,Z7008,Z2449,Z2449⟩⟩,⟨⟨Z484,Z3578,Z484,Z484⟩,⟨(R u85 Z1073 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1890 101),(R Z6572 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7158,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z644,Z3757,Z644,Z644⟩,⟨(R Z1249 u120 120),Z5180,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2155 108),(R Z6753 u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),(R Z7312 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3258,(R Z7520 u94 94),(R u65 Z31 65)⟩,⟨Z770,Z4161,Z770,Z770⟩,⟨Z1510,(R Z6060 u94 94),Z1510,Z1510⟩,⟨(R Z2355 u38 38),(R Z6909 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3413,Z7739,(R u37 (R u1 Z207 1) 37)⟩,⟨Z926,(R (R Z4759 u8 8) u72 72),Z926,Z926⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6335 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2477,(R Z7042 u94 94),Z2477,Z2477⟩⟩,⟨⟨Z510,Z3620,Z510,Z510⟩,⟨Z1112,Z5073,Z1112,Z1112⟩,⟨(R u37 Z1960 37),(R Z6624 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2815 56),(R Z7194 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z676,Z3813,Z676,Z676⟩,⟨Z1330,Z5301,Z1330,Z1330⟩,⟨(R u108 Z2201 108),(R Z6785 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2998,Z7365,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z3278 56),(R (R Z7563 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z798 u8 8),Z4363,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),Z6095,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2381,Z6940,Z2381,Z2381⟩⟩,⟨⟨(R Z322 u8 8),Z3463,(R Z7771 u104 104),(R Z322 u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4782 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z6459,Z1787,Z1787⟩,⟨(R u54 Z2559 54),(R (R Z7078 u52 52) u116 116),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,⟨Z1173,Z5106,Z1173,Z1173⟩,⟨(R u56 Z2028 56),(R (R Z6694 u52 52) u116 116),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2867 56),(R (R Z7234 u52 52) u116 116),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z694,Z3860,Z694,Z694⟩,⟨(R u91 Z1382 91),Z5596,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),(R Z6821 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3100 u116 116),Z7399,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3311 u120 120),(R Z7662 u104 104),(R u1 Z100 1)⟩,⟨(R Z829 u72 72),Z4548,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1598 91),Z6194,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2418,(R Z6974 u104 104),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z434 65),Z3512,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z434 65)⟩,⟨Z1016,(R (R Z4846 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z6518 u52 52) u94 94) u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2641 u116 116),Z7116,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z605,Z3719,Z605,Z605⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨Z2126,(R (R Z6727 u52 52) u116 116),Z2126,Z2126⟩,⟨(R u121 Z2932 121),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z723 u94 94),Z3884,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1399 27),Z5965,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),Z6850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),Z7447,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3219,(R (R Z7485 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z754,(R (R Z4040 u8 8) u72 72),Z754,Z754⟩,⟨Z1470,Z6022,Z1470,Z1470⟩,⟨Z2329,Z6889,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3373,(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),Z176⟩,⟨Z908,(R (R Z4734 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1653 u94 94),Z6270,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2456 u44 44),(R Z7014 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z491,Z3593,Z491,Z491⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4927,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u54 Z2762 54),Z7165,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨(R (R Z1253 u72 72) u120 120),Z5190,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2159 108),Z6762,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2954 57),(R Z7335 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R Z7531 u104 104),Z35⟩,⟨Z774,Z4180,Z774,Z774⟩,⟨Z1517,(R Z6070 u104 104),Z1517,Z1517⟩,⟨Z2367,Z6915,Z2367,Z2367⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3420,(R (R (R Z7744 u52 52) u104 104) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z930,(R (R Z4765 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1734 u38 38),(R Z6358 u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2499 57),Z7047,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3637,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1122 85),Z5081,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1970 37),(R Z6628 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2832,Z7201,Z2832,Z2832⟩⟩,⟨⟨Z680,Z3824,Z680,Z680⟩,⟨Z1353,Z5376,Z1353,Z1353⟩,⟨Z2214,Z6791,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7372 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3283,Z7643,(R u65 Z67 65)⟩,⟨Z804,Z4464,Z804,Z804⟩,⟨(R u27 Z1566 27),Z6122,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2388,Z6945,Z2388,Z2388⟩⟩,⟨⟨Z343,Z3470,(R (R Z7783 u52 52) u116 116),Z343⟩,⟨(R u91 Z979 91),(R (R Z4797 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,(R Z6464 u104 104),Z1799,Z1799⟩,⟨(R (R Z2588 u116 116) u118 118),Z7086,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,⟨(R u85 Z1177 85),Z5112,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2074 57),Z6710,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7242 u94 94),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z702,Z3864,Z702,Z702⟩,⟨(R u91 Z1387 91),Z5677,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),Z6827,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R (R Z7407 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3315 u120 120),(R (R Z7674 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R Z852 u21 21),Z4588,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1618,(R Z6203 u104 104),Z1618,Z1618⟩,⟨Z2430,Z6980,Z2430,Z2430⟩⟩,⟨⟨(R u65 Z450 65),Z3539,Z7835,(R u65 Z450 65)⟩,⟨Z1027,(R (R Z4858 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1848,(R Z6538 u104 104),Z1848,Z1848⟩,⟨Z2646,(R (R (R Z7124 u52 52) u94 94) u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u108 Z609 108),Z3738,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1202,Z5159,Z1202,Z1202⟩,⟨Z2137,Z6732,Z2137,Z2137⟩,⟨(R u121 Z2936 121),Z7281,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z729,(R (R Z3979 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1403 27),Z5982,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2287 37),(R Z6857 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u54 Z3167 54),(R Z7453 u104 104),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3239,Z7506,(R u1 Z18 1)⟩,⟨Z759,Z4080,Z759,Z759⟩,⟨(R Z1496 u94 94),Z6027,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2341,Z6896,Z2341,Z2341⟩⟩,⟨⟨Z187,Z3380,(R Z7721 u94 94),Z187⟩,⟨Z914,(R (R Z4751 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1658 u94 94),(R Z6308 u94 94),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2462 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z498,Z3602,Z498,Z498⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5061,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z6607 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u54 Z2771 54),Z7173,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R Z668 u69 69),Z3784,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5202,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z6770,Z2168,Z2168⟩,⟨(R u121 Z2975 121),Z7341,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3267,(R Z7541 u104 104),(R u1 Z39 1)⟩,⟨Z778,Z4252,Z778,Z778⟩,⟨Z1521,Z6080,Z1521,Z1521⟩,⟨Z2372,(R Z6921 u94 94),Z2372,Z2372⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3439,Z7758,(R (R Z294 u69 69) u72 72)⟩,⟨Z934,(R (R Z4771 u8 8) u72 72),Z934,Z934⟩,⟨Z1759,(R Z6372 u104 104),Z1759,Z1759⟩,⟨(R u121 Z2523 121),Z7052,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3644,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1147 u94 94) u118 118),Z5089,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u37 Z1974 37),(R (R Z6660 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),Z7210,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z684,Z3835,Z684,Z684⟩,⟨(R Z1358 u94 94),Z5481,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2252 108),Z6796,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7384 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3294,(R (R Z7648 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z815,Z4512,Z815,Z815⟩,⟨(R u91 Z1584 91),Z6148,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2401,(R Z6951 u104 104),Z2401,Z2401⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3479,(R (R Z7793 u52 52) u116 116),(R (R Z350 u69 69) u72 72)⟩,⟨Z989,(R (R Z4806 u8 8) u72 72),Z989,Z989⟩,⟨Z1815,Z6485,Z1815,Z1815⟩,⟨(R Z2592 u118 118),Z7094,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z593,Z3692,Z593,Z593⟩,⟨Z1182,Z5120,Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z6715,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2917 57),Z7251,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z710,Z3874,Z710,Z710⟩,⟨(R u91 Z1391 91),Z5774,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2269 108),(R Z6834 u94 94),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3124 57),Z7428,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3321,Z7680,(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4644,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1626,(R (R Z6217 u52 52) u116 116),Z1626,Z1626⟩,⟨Z2434,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2434,Z2434⟩⟩,⟨⟨Z469,Z3550,Z7842,Z469⟩,⟨(R Z1037 u116 116),(R (R Z4869 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1878 37),(R (R Z6553 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7139,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z618,Z3745,Z618,Z618⟩,⟨(R u56 Z1216 56),Z5165,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2143 u44 44),(R Z6740 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z735,(R (R Z3988 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1423 91),Z5996,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2296 37),(R Z6862 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u54 Z3175 54),(R Z7463 u104 104),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3196,(R (R Z7475 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z744,(R (R Z4008 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1428 91),Z6006,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z161,Z3341,(R Z7691 u94 94),Z161⟩,⟨Z894,Z4684,Z894,Z894⟩,⟨Z1640,Z6238,Z1640,Z1640⟩,⟨Z2443,Z7004,Z2443,Z2443⟩⟩,⟨⟨Z481,Z3572,Z481,Z481⟩,⟨(R u85 Z1069 85),(R (R Z4892 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1886 37),Z6564,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z640,Z3752,Z640,Z640⟩,⟨Z1232,Z5175,Z1232,Z1232⟩,⟨Z2150,Z6748,Z2150,Z2150⟩,⟨Z2946,(R (R Z7303 u52 52) u116 116),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3247,(R Z7512 u94 94),(R u65 Z25 65)⟩,⟨Z765,Z4147,Z765,Z765⟩,⟨Z1507,Z6044,Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z6902,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z192 u72 72),Z3388,Z7735,(R Z192 u72 72)⟩,⟨Z922,(R (R Z4756 u8 8) u72 72),Z922,Z922⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6332,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2471,Z7037,Z2471,Z2471⟩⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨Z1109,Z5070,Z1109,Z1109⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R (R Z6615 u52 52) u104 104) u116 116),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 Z2810 56),(R (R Z7184 u52 52) u116 116),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z673,Z3792,Z673,Z673⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R Z2195 u44 44),Z6777,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7358 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3275 56),Z7555,(R u1 Z44 1)⟩,⟨Z790,Z4324,Z790,Z790⟩,⟨Z1553,(R (R Z6087 u52 52) u116 116),Z1553,Z1553⟩,⟨Z2378,Z6934,Z2378,Z2378⟩⟩,⟨⟨Z300,Z3447,(R (R Z7765 u52 52) u116 116),Z300⟩,⟨(R u27 Z954 27),(R (R Z4777 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,(R (R Z6387 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u54 Z2547 54),Z7067,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u91 Z558 91),Z3656,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨(R u101 Z1999 101),Z6682,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R Z7230 u104 104),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z689,Z3854,Z689,Z689⟩,⟨(R u91 Z1379 91),Z5508,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R Z6818 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7393 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3303,(R (R Z7656 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z826,Z4532,Z826,Z826⟩,⟨(R u91 Z1592 91),Z6185,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,(R Z6971 u94 94),Z2407,Z2407⟩⟩,⟨⟨(R u1 Z415 1),Z3495,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u1 Z415 1)⟩,⟨Z1006,(R (R Z4836 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1825,(R Z6498 u94 94),Z1825,Z1825⟩,⟨Z2632,Z7112,Z2632,Z2632⟩⟩,⟨⟨Z602,Z3713,Z602,Z602⟩,⟨(R u85 Z1188 85),Z5135,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2117,(R Z6723 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z7263,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z720 u94 94),Z3881,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1396 27),Z5954,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2274 108),Z6846,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7440 u52 52) u94 94) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3209 u94 94) u118 118),Z7481,(R u1 Z9 1)⟩,⟨Z751,(R (R Z4024 u8 8) u72 72),Z751,Z751⟩,⟨Z1447,(R (R Z6015 u52 52) u116 116),Z1447,Z1447⟩,⟨(R u101 Z2320 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3355,(R (R Z7697 u94 94) u104 104),(R Z166 u8 8)⟩,⟨Z904,Z4724,Z904,Z904⟩,⟨Z1650,Z6258,Z1650,Z1650⟩,⟨Z2450,(R Z7010 u104 104),Z2450,Z2450⟩⟩,⟨⟨Z485,Z3579,Z485,Z485⟩,⟨(R u85 Z1077 85),Z4908,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1891 101),Z6578,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u54 Z2757 54) 56),(R (R Z7159 u52 52) u116 116),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z645,Z3760,Z645,Z645⟩,⟨(R (R Z1250 u72 72) u120 120),Z5181,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2156 108),Z6754,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2950 57),Z7315,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3259,(R Z7523 u104 104),(R u65 Z32 65)⟩,⟨Z771,Z4163,Z771,Z771⟩,⟨Z1511,Z6062,Z1511,Z1511⟩,⟨Z2361,Z6911,Z2361,Z2361⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3415,Z7740,(R u37 (R u1 Z212 1) 37)⟩,⟨Z927,(R (R Z4760 u8 8) u72 72),Z927,Z927⟩,⟨Z1712,(R (R Z6336 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u108 Z2480 108),Z7043,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z511,Z3632,Z511,Z511⟩,⟨(R u54 Z1113 54),Z5076,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u37 Z1961 37),(R Z6625 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,Z7196,Z2819,Z2819⟩⟩,⟨⟨Z677,Z3816,Z677,Z677⟩,⟨Z1331,Z5322,Z1331,Z1331⟩,⟨(R u108 Z2203 108),Z6787,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7366 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z3279 56),Z7566,(R u65 Z64 65)⟩,⟨(R Z799 u8 8),Z4428,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z6096,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2382,Z6941,Z2382,Z2382⟩⟩,⟨⟨(R Z323 u8 8),Z3464,(R (R (R Z7772 u52 52) u104 104) u116 116),(R Z323 u8 8)⟩,⟨(R u91 Z971 91),(R (R Z4784 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R Z6461 u104 104),Z1788,Z1788⟩,⟨(R u54 Z2560 54),Z7081,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z570,Z3665,Z570,Z570⟩,⟨(R Z1174 u21 21),Z5107,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6695 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2869 56),Z7236,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z698,Z3861,Z698,Z698⟩,⟨(R u91 Z1383 91),Z5600,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),Z6823,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3105,(R Z7403 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3312 u120 120),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u1 Z101 1)⟩,⟨Z830,Z4552,Z830,Z830⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,⟨Z2424,Z6976,Z2424,Z2424⟩⟩,⟨⟨(R u65 Z437 65),Z3515,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u65 Z437 65)⟩,⟨Z1018,(R (R Z4847 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z6520 u52 52) u94 94) u116 116),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2642 u116 116),(R Z7118 u94 94),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u108 Z606 108),Z3721,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1194,Z5154,Z1194,Z1194⟩,⟨Z2134,Z6729,Z2134,Z2134⟩,⟨(R u121 Z2933 121),(R Z7270 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,Z3885,Z724,Z724⟩,⟨(R u27 Z1400 27),Z5966,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2281 37),Z6851,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,(R (R Z7449 u52 52) u116 116),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3233,Z7502,(R u1 Z15 1)⟩,⟨Z755,(R (R Z4044 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1473 u21 21),Z6023,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2330,(R Z6890 u94 94),Z2330,Z2330⟩⟩,⟨⟨Z177,Z3375,(R (R Z7710 u94 94) u104 104),Z177⟩,⟨Z909,(R (R Z4738 u8 8) u72 72),Z909,Z909⟩,⟨(R Z1654 u94 94),Z6274,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2458 u44 44),(R Z7015 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z492,Z3596,Z492,Z492⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5010,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6594,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7166,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z660,Z3764,Z660,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5191,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,Z6763,Z2160,Z2160⟩,⟨(R u57 Z2956 57),Z7337,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3264,(R (R Z7535 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z775,Z4183,Z775,Z775⟩,⟨Z1518,(R Z6071 u104 104),Z1518,Z1518⟩,⟨Z2369,Z6916,Z2369,Z2369⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3432,(R Z7746 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z931,(R (R Z4766 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1735 u38 38),Z6362,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2511,Z7048,Z2511,Z2511⟩⟩,⟨⟨(R u27 Z531 27),Z3639,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1124 85),Z5082,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1971 37),Z6654,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2843,Z7203,Z2843,Z2843⟩⟩,⟨⟨Z681,Z3829,Z681,Z681⟩,⟨(R Z1354 u94 94),Z5424,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2222,Z6792,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3284 56),(R Z7644 u104 104),(R u65 Z68 65)⟩,⟨Z806,Z4468,Z806,Z806⟩,⟨(R u27 Z1570 27),Z6124,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2389,Z6947,Z2389,Z2389⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3471,(R (R Z7787 u52 52) u116 116),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z980 91),(R (R Z4800 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1812,Z6474,Z1812,Z1812⟩,⟨(R (R Z2589 u116 116) u118 118),Z7090,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z582,Z3689,Z582,Z582⟩,⟨(R u85 Z1178 85),Z5113,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2076 57),Z6712,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2879 56),(R (R (R Z7244 u52 52) u94 94) u116 116),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z704,Z3866,Z704,Z704⟩,⟨(R u91 Z1388 91),Z5711,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2266 108),(R Z6829 u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3116 57),Z7409,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3316 u120 120),Z7676,(R u65 Z118 65)⟩,⟨(R u65 Z859 65),Z4596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1620,(R Z6204 u104 104),Z1620,Z1620⟩,⟨Z2431,(R Z6982 u94 94),Z2431,Z2431⟩⟩,⟨⟨Z455,Z3540,Z7836,Z455⟩,⟨Z1029,(R (R Z4861 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u108 Z1853 108),(R Z6539 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2700,(R Z7129 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u108 Z610 108),Z3741,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1206,Z5162,Z1206,Z1206⟩,⟨(R Z2139 u44 44),Z6733,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2937 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z731,(R (R Z3980 u8 8) u72 72),Z731,Z731⟩,⟨(R u27 Z1404 27),(R Z5986 u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2290 37),(R Z6858 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u54 Z3172 54),(R (R Z7457 u52 52) u116 116),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3240,Z7507,(R u65 Z19 65)⟩,⟨Z760,Z4116,Z760,Z760⟩,⟨Z1501,Z6032,Z1501,Z1501⟩,⟨Z2342,(R (R Z6897 u52 52) u116 116),Z2342,Z2342⟩⟩,⟨⟨(R Z188 u72 72),Z3382,(R (R (R Z7723 u52 52) u94 94) u116 116),(R Z188 u72 72)⟩,⟨Z916,(R (R Z4752 u8 8) u72 72),Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6318 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2464,Z7029,Z2464,Z2464⟩⟩,⟨⟨Z499,Z3603,Z499,Z499⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6608 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7176,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R Z669 u69 69),Z3786,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5209,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z6771 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R Z7347 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u56 Z3269 56),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z781,Z4272,Z781,Z781⟩,⟨Z1523,Z6082,Z1523,Z1523⟩,⟨Z2374,(R Z6924 u104 104),Z2374,Z2374⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3441,(R (R Z7759 u52 52) u116 116),(R (R Z295 u69 69) u72 72)⟩,⟨Z935,(R (R Z4772 u8 8) u72 72),Z935,Z935⟩,⟨Z1760,Z6378,Z1760,Z1760⟩,⟨(R u121 Z2525 121),Z7056,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3645,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z6666,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),(R (R Z7211 u52 52) u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z685,Z3837,Z685,Z685⟩,⟨(R u27 Z1363 27),Z5487,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),Z6797,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,Z7386,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z87,Z3296,Z7650,Z87⟩,⟨Z819,Z4516,Z819,Z819⟩,⟨(R u91 Z1585 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2403,Z6954,Z2403,Z2403⟩⟩,⟨⟨(R Z352 u69 69),Z3483,(R Z7803 u104 104),(R Z352 u69 69)⟩,⟨Z992,(R (R Z4807 u8 8) u72 72),Z992,Z992⟩,⟨Z1817,Z6486,Z1817,Z1817⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7107 u94 94),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u108 Z595 108),Z3696,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1183,Z5121,Z1183,Z1183⟩,⟨(R u121 Z2100 121),Z6716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2923 57),(R (R Z7253 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z712,Z3875,Z712,Z712⟩,⟨(R u91 Z1392 91),Z5776,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2270 108),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),Z7429,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3322,(R (R Z7683 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4648,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1628,(R (R Z6218 u52 52) u116 116),Z1628,Z1628⟩,⟨Z2435,(R Z6990 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z472,Z3563,(R (R Z7844 u52 52) u116 116),Z472⟩,⟨(R Z1038 u116 116),(R (R Z4870 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1879 37),(R (R Z6554 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),Z7140,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z621,Z3746,Z621,Z621⟩,⟨(R u56 Z1219 56),Z5169,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2144 108),Z6743,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2941 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z737,(R (R Z3992 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1424 91),(R Z5997 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2299,Z6869,Z2299,Z2299⟩,⟨(R u54 Z3176 54),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3206 u94 94) u118 118),Z7477,(R u1 Z5 1)⟩,⟨Z745,(R (R Z4012 u8 8) u72 72),Z745,Z745⟩,⟨(R u91 Z1429 91),Z6010,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z6876,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R Z162 u8 8),Z3351,(R (R (R Z7693 u52 52) u94 94) u116 116),(R Z162 u8 8)⟩,⟨Z896,Z4688,Z896,Z896⟩,⟨Z1641,Z6246,Z1641,Z1641⟩,⟨Z2444,(R (R Z7005 u52 52) u116 116),Z2444,Z2444⟩⟩,⟨⟨Z482,Z3575,Z482,Z482⟩,⟨(R u85 Z1070 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6566,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7150 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z642,Z3754,Z642,Z642⟩,⟨Z1238,Z5176,Z1238,Z1238⟩,⟨Z2152,Z6749,Z2152,Z2152⟩,⟨(R u57 Z2947 57),Z7306,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3251,(R Z7513 u94 94),(R u65 Z26 65)⟩,⟨Z766,Z4152,Z766,Z766⟩,⟨Z1508,Z6046,Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z6905,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3390,Z7736,(R Z193 u72 72)⟩,⟨Z924,(R (R Z4757 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6333 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2473 108),Z7039,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z508,Z3617,Z508,Z508⟩,⟨(R u54 Z1110 54),Z5071,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1958,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1958,Z1958⟩,⟨(R u56 Z2811 56),Z7188,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z674,Z3810,Z674,Z674⟩,⟨Z1324,Z5282,Z1324,Z1324⟩,⟨(R u108 Z2197 108),Z6778,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),Z7360,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3276,(R (R Z7557 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z793,Z4348,Z793,Z793⟩,⟨(R u27 Z1554 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2379,(R Z6935 u94 94),Z2379,Z2379⟩⟩,⟨⟨Z317,Z3449,Z7768,Z317⟩,⟨(R u91 Z964 91),(R (R Z4778 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,(R (R Z6388 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u54 Z2548 54),Z7070,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z560,Z3658,Z560,Z560⟩,⟨Z1168,Z5103,Z1168,Z1168⟩,⟨(R u101 Z2000 101),Z6684,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7232,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z690,Z3858,Z690,Z690⟩,⟨(R u91 Z1380 91),Z5545,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),Z6819,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3090 108),(R (R Z7394 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3306,Z7659,(R u1 Z92 1)⟩,⟨(R Z827 u72 72),Z4536,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1596 91),Z6187,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2414,Z6972,Z2414,Z2414⟩⟩,⟨⟨(R u1 Z417 1),Z3508,(R Z7810 u104 104),(R u1 Z417 1)⟩,⟨(R Z1011 u52 52),(R (R Z4840 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1831,(R Z6510 u94 94),Z1831,Z1831⟩,⟨Z2636,Z7113,Z2636,Z2636⟩⟩,⟨⟨Z603,Z3716,Z603,Z603⟩,⟨(R u85 Z1189 85),Z5136,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2122,Z6725,Z2122,Z2122⟩,⟨(R u121 Z2930 121),(R Z7266 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z721 u94 94),Z3882,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1397 27),Z5955,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),Z6847,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),(R Z7442 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3210 u94 94) u118 118),Z7482,(R u1 Z10 1)⟩,⟨Z752,(R (R Z4028 u8 8) u72 72),Z752,Z752⟩,⟨Z1457,(R (R Z6016 u52 52) u116 116),Z1457,Z1457⟩,⟨(R u101 Z2322 101),Z6883,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3359,(R (R (R Z7701 u52 52) u94 94) u116 116),(R Z167 u8 8)⟩,⟨Z905,Z4732,Z905,Z905⟩,⟨Z1651,(R Z6262 u104 104),Z1651,Z1651⟩,⟨Z2451,(R Z7011 u104 104),Z2451,Z2451⟩⟩,⟨⟨Z486,Z3589,Z486,Z486⟩,⟨(R u85 Z1079 85),Z4909,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1892 101),Z6582,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u54 Z2758 54),Z7161,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z647,Z3761,Z647,Z647⟩,⟨(R (R Z1251 u72 72) u120 120),Z5182,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2157 108),(R Z6756 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3260,(R (R Z7527 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z772,Z4168,Z772,Z772⟩,⟨Z1512,Z6066,Z1512,Z1512⟩,⟨Z2362,Z6912,Z2362,Z2362⟩⟩,⟨⟨Z247,Z3417,(R Z7742 u104 104),Z247⟩,⟨Z928,(R (R Z4761 u8 8) u72 72),Z928,Z928⟩,⟨Z1726,Z6353,Z1726,Z1726⟩,⟨(R Z2485 u104 104),Z7044,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u27 Z515 27),Z3633,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u54 Z1114 54),Z5078,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u37 Z1962 37),(R Z6626 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2821,(R (R Z7198 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z678,Z3817,Z678,Z678⟩,⟨Z1347,Z5354,Z1347,Z1347⟩,⟨(R u108 Z2205 108),Z6788,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7368,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z3281 56),(R (R (R Z7639 u52 52) u94 94) u116 116),(R u65 Z65 65)⟩,⟨(R Z801 u8 8),Z4448,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),Z6098,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2383,(R (R Z6942 u52 52) u116 116),Z2383,Z2383⟩⟩,⟨⟨(R Z324 u8 8),Z3467,(R Z7774 u104 104),(R Z324 u8 8)⟩,⟨(R u91 Z973 91),(R (R Z4787 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1789,(R Z6462 u104 104),Z1789,Z1789⟩,⟨Z2577,Z7083,Z2577,Z2577⟩⟩,⟨⟨Z576,Z3666,Z576,Z576⟩,⟨(R u85 Z1175 85),Z5108,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),(R (R Z6696 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7237,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z699,Z3862,Z699,Z699⟩,⟨(R u91 Z1384 91),Z5611,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),Z6824,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),Z7405,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3313,(R Z7665 u104 104),(R u65 Z115 65)⟩,⟨(R u1 Z833 1),Z4564,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1608,(R Z6201 u104 104),Z1608,Z1608⟩,⟨Z2427,Z6977,Z2427,Z2427⟩⟩,⟨⟨(R u65 Z441 65),Z3536,(R Z7817 u104 104),(R u65 Z441 65)⟩,⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1844 u44 44) u52 52),Z6534,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2644 u116 116),(R Z7119 u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u108 Z607 108),Z3722,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1199,Z5156,Z1199,Z1199⟩,⟨Z2135,Z6730,Z2135,Z2135⟩,⟨(R u121 Z2934 121),(R Z7271 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z726,Z3886,Z726,Z726⟩,⟨(R u27 Z1401 27),Z5967,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2284 37),(R (R Z6852 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,Z7451,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3234,Z7503,(R u1 Z16 1)⟩,⟨Z757,(R (R Z4048 u8 8) u72 72),Z757,Z757⟩,⟨(R u85 Z1487 85),Z6025,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2333,Z6892,Z2333,Z2333⟩⟩,⟨⟨Z181,Z3376,(R (R Z7711 u94 94) u104 104),Z181⟩,⟨Z911,(R (R Z4745 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1655 u94 94),(R (R Z6278 u52 52) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2460 u44 44),(R (R Z7023 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z496,Z3598,Z496,Z496⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5014,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z6605 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u54 Z2766 54) 56),(R (R Z7168 u52 52) u116 116),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3769,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5192,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2161,Z6767,Z2161,Z2161⟩,⟨(R u121 Z2973 121),Z7338,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3265,Z7537,(R u1 Z37 1)⟩,⟨Z776,Z4196,Z776,Z776⟩,⟨Z1519,(R Z6072 u104 104),Z1519,Z1519⟩,⟨Z2370,Z6917,Z2370,Z2370⟩⟩,⟨⟨(R Z272 u38 38),Z3433,(R Z7747 u104 104),(R Z272 u38 38)⟩,⟨Z932,(R (R Z4767 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1737 u38 38),Z6366,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2516 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3641,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1127 85),Z5085,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1972 37),Z6656,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z7204 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨(R Z1355 u94 94),Z5437,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2250 108),Z6794,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7375 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3291,Z7646,(R u65 Z69 65)⟩,⟨Z809,Z4472,Z809,Z809⟩,⟨(R u27 Z1571 27),(R Z6128 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2392,(R Z6948 u94 94),Z2392,Z2392⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3472,Z7789,(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z982 91),(R (R Z4802 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1813,(R (R Z6478 u52 52) u116 116),Z1813,Z1813⟩,⟨(R (R Z2590 u116 116) u118 118),(R (R Z7091 u52 52) u116 116),(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨(R Z588 u44 44),Z3690,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z2086,Z6713,Z2086,Z2086⟩,⟨(R u56 (R Z2884 u52 52) 56),Z7248,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z706,Z3868,Z706,Z706⟩,⟨(R u91 Z1389 91),Z5741,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2267 108),(R Z6830 u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3118 57),Z7425,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3317,Z7677,(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4616,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1621,Z6210,Z1621,Z1621⟩,⟨Z2432,(R Z6983 u94 94),Z2432,Z2432⟩⟩,⟨⟨Z459,Z3543,(R (R Z7838 u52 52) u116 116),Z459⟩,⟨Z1032,(R (R Z4862 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u108 Z1859 108),(R Z6540 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7133 u52 52) u116 116),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u108 Z611 108),Z3742,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u56 Z1208 56),Z5163,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2140 u44 44),Z6736,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2938 121),Z7285,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z732,(R (R Z3983 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1421 91),Z5990,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u54 Z3173 54),Z7460,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3241,(R (R Z7508 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z761,Z4128,Z761,Z761⟩,⟨Z1502,Z6034,Z1502,Z1502⟩,⟨Z2345,Z6899,Z2345,Z2345⟩⟩,⟨⟨(R Z189 u72 72),Z3384,(R (R (R Z7728 u52 52) u94 94) u116 116),(R Z189 u72 72)⟩,⟨Z918,(R (R Z4753 u8 8) u72 72),Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6319 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2465,Z7030,Z2465,Z2465⟩⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨Z1106,Z5065,Z1106,Z1106⟩,⟨(R u101 Z1936 101),(R Z6610 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2806,(R Z7177 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z670 u69 69),Z3787,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5214,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z6773,Z2181,Z2181⟩,⟨(R u121 Z2977 121),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3270,(R Z7544 u104 104),(R u1 Z41 1)⟩,⟨Z783,Z4308,Z783,Z783⟩,⟨Z1524,Z6084,Z1524,Z1524⟩,⟨Z2375,Z6926,Z2375,Z2375⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3443,Z7761,(R (R Z296 u69 69) u72 72)⟩,⟨Z936,(R (R Z4773 u8 8) u72 72),Z936,Z936⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨(R u121 Z2529 121),Z7059,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3652,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1154,Z5095,Z1154,Z1154⟩,⟨(R u101 Z1996 101),Z6668,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),Z7213,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,⟨(R u27 Z1371 27),Z5488,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2254 108),(R Z6798 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7388 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z88,Z3297,(R Z7652 u104 104),Z88⟩,⟨Z822,Z4520,Z822,Z822⟩,⟨(R u91 Z1586 91),Z6170,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2404,(R (R Z6955 u52 52) u116 116),Z2404,Z2404⟩⟩,⟨⟨Z406,Z3488,(R (R (R Z7804 u52 52) u104 104) u116 116),Z406⟩,⟨Z995,(R (R Z4811 u8 8) u72 72),Z995,Z995⟩,⟨Z1818,Z6487,Z1818,Z1818⟩,⟨Z2594,Z7108,Z2594,Z2594⟩⟩,⟨⟨Z596,Z3706,Z596,Z596⟩,⟨Z1184,Z5125,Z1184,Z1184⟩,⟨(R u121 Z2102 121),Z6717,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2924 57),Z7255,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z715,Z3876,Z715,Z715⟩,⟨(R u91 Z1393 91),Z5777,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2271 108),(R Z6837 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),(R (R Z7430 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R (R Z7684 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z883,Z4664,Z883,Z883⟩,⟨Z1630,(R (R Z6219 u52 52) u116 116),Z1630,Z1630⟩,⟨Z2437,(R (R Z6997 u52 52) u116 116),Z2437,Z2437⟩⟩,⟨⟨Z475,Z3564,(R (R Z7845 u52 52) u116 116),Z475⟩,⟨(R Z1039 u116 116),(R (R Z4874 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1880 37),(R (R Z6555 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z630,Z3747,Z630,Z630⟩,⟨(R Z1222 u8 8),Z5170,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2145 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2942 121),Z7292,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z738,(R (R Z3996 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1425 91),(R Z5998 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),(R (R Z6870 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u54 Z3178 54),(R Z7466 u104 104),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3207 u94 94),Z7478,(R u1 Z6 1)⟩,⟨Z747,(R (R Z4016 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1430 91),(R (R Z6013 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z6877,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z163 u8 8),Z3352,(R Z7695 u94 94),(R Z163 u8 8)⟩,⟨Z898,Z4692,Z898,Z898⟩,⟨Z1642,(R Z6250 u94 94),Z1642,Z1642⟩,⟨Z2445,Z7007,Z2445,Z2445⟩⟩,⟨⟨Z483,Z3577,Z483,Z483⟩,⟨(R u85 Z1072 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),(R Z6570 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u54 Z2754 54) 56),(R Z7151 u104 104),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z643,Z3756,Z643,Z643⟩,⟨(R Z1248 u72 72),Z5177,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2154 108),Z6752,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),Z7308,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3257,(R (R (R Z7518 u52 52) u94 94) u116 116),(R u65 Z27 65)⟩,⟨Z768,Z4156,Z768,Z768⟩,⟨Z1509,(R Z6058 u94 94),Z1509,Z1509⟩,⟨(R Z2354 u38 38),(R Z6906 u94 94),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3412,(R (R Z7737 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z925,(R (R Z4758 u8 8) u72 72),Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6334 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2474 108),Z7041,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z509,Z3619,Z509,Z509⟩,⟨(R u54 Z1111 54),Z5072,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u37 Z1959 37),(R Z6622 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),Z7192,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z675,Z3811,Z675,Z675⟩,⟨Z1328,Z5292,Z1328,Z1328⟩,⟨(R u108 Z2198 108),(R Z6782 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),(R Z7362 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3277,(R (R Z7562 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z796,Z4360,Z796,Z796⟩,⟨(R u27 Z1558 27),Z6094,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2380,(R Z6938 u104 104),Z2380,Z2380⟩⟩,⟨⟨(R Z321 u8 8),Z3456,(R Z7770 u104 104),(R Z321 u8 8)⟩,⟨(R u91 Z967 91),(R (R Z4781 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z6457,Z1786,Z1786⟩,⟨(R u54 Z2558 54),(R Z7074 u104 104),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨(R Z1170 u21 21),Z5105,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u56 Z2019 56),(R (R Z6693 u52 52) u116 116),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7233,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z691,Z3859,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5592,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),Z6820,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3097 108),Z7397,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3309,(R Z7661 u104 104),(R u1 Z99 1)⟩,⟨(R Z828 u72 72),Z4544,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),(R Z6190 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z6973,Z2415,Z2415⟩⟩,⟨⟨(R u1 Z424 1),Z3510,(R Z7811 u104 104),(R u1 Z424 1)⟩,⟨(R Z1014 u52 52),(R (R Z4842 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6512 u94 94),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2639,(R (R Z7114 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u108 Z604 108),Z3718,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u85 Z1190 85),Z5137,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2124,Z6726,Z2124,Z2124⟩,⟨(R u121 Z2931 121),(R Z7267 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z722 u94 94),Z3883,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1398 27),Z5962,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,(R Z6848 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R Z7445 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,(R (R Z7484 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z753,(R (R Z4032 u8 8) u72 72),Z753,Z753⟩,⟨(R Z1469 u21 21),Z6021,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,Z6887,Z2325,Z2325⟩⟩,⟨⟨Z175,Z3372,(R (R Z7707 u94 94) u104 104),Z175⟩,⟨Z906,(R (R Z4733 u8 8) u72 72),Z906,Z906⟩,⟨Z1652,(R Z6264 u104 104),Z1652,Z1652⟩,⟨Z2455,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2455,Z2455⟩⟩,⟨⟨Z488,Z3591,Z488,Z488⟩,⟨(R u85 Z1083 85),Z4911,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1894 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u54 Z2760 54),(R (R Z7163 u52 52) u116 116),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z654,Z3762,Z654,Z654⟩,⟨(R (R Z1252 u72 72) u120 120),Z5184,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2158 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2952 57),Z7333,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3262,Z7529,(R (R u65 Z34 65) u69 69)⟩,⟨Z773,Z4172,Z773,Z773⟩,⟨Z1513,(R Z6069 u104 104),Z1513,Z1513⟩,⟨Z2365,(R (R Z6913 u52 52) u116 116),Z2365,Z2365⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3418,(R Z7743 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z929,(R (R Z4762 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1733 u38 38),Z6355,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 Z2490 57),(R Z7045 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3635,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u54 Z1115 54),Z5079,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1969 37),(R Z6627 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z7200,Z2824,Z2824⟩⟩,⟨⟨Z679,Z3823,Z679,Z679⟩,⟨Z1349,Z5371,Z1349,Z1349⟩,⟨Z2207,(R (R Z6789 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z3282 56),(R Z7641 u94 94),(R u65 Z66 65)⟩,⟨(R Z803 u8 8),Z4460,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),Z6106,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2386,Z6944,Z2386,Z2386⟩⟩,⟨⟨Z326,Z3469,(R Z7775 u104 104),Z326⟩,⟨(R u91 Z977 91),(R (R Z4793 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,(R Z6463 u104 104),Z1791,Z1791⟩,⟨Z2587,Z7085,Z2587,Z2587⟩⟩,⟨⟨Z577,Z3668,Z577,Z577⟩,⟨(R u85 Z1176 85),Z5109,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2070 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R Z7238 u94 94),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z701,Z3863,Z701,Z701⟩,⟨(R u91 Z1385 91),Z5625,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3111 57),Z7406,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3314 u120 120),Z7673,(R u65 Z116 65)⟩,⟨(R u1 Z840 1),Z4584,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1609,(R Z6202 u104 104),Z1609,Z1609⟩,⟨Z2429,(R (R Z6978 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z443 65),Z3538,(R (R Z7833 u52 52) u116 116),(R u65 Z443 65)⟩,⟨Z1026,(R (R Z4857 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u108 Z1846 108),(R Z6537 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2645 u116 116),(R Z7122 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z608,Z3724,Z608,Z608⟩,⟨Z1201,Z5158,Z1201,Z1201⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u121 Z2935 121),(R (R Z7279 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R (R Z3976 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1402 27),Z5974,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2285 37),Z6854,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u54 Z3166 54),Z7452,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3236,(R Z7504 u104 104),(R u1 Z17 1)⟩,⟨Z758,Z4052,Z758,Z758⟩,⟨(R u85 Z1493 85),Z6026,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2335,Z6895,Z2335,Z2335⟩⟩,⟨⟨Z183,Z3378,(R (R (R Z7719 u52 52) u94 94) u116 116),Z183⟩,⟨Z913,(R (R Z4749 u8 8) u72 72),Z913,Z913⟩,⟨(R Z1656 u94 94),Z6286,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2461 u44 44),Z7026,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z497,Z3599,Z497,Z497⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5059,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z6606 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u54 Z2768 54) 56),(R (R Z7169 u52 52) u116 116),(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3774,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5199,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2163,(R Z6768 u94 94),Z2163,Z2163⟩,⟨(R u121 Z2974 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z3266 56),(R Z7540 u104 104),(R u1 Z38 1)⟩,⟨Z777,Z4247,Z777,Z777⟩,⟨Z1520,Z6078,Z1520,Z1520⟩,⟨Z2371,Z6920,Z2371,Z2371⟩⟩,⟨⟨Z290,Z3437,(R (R Z7755 u52 52) u116 116),Z290⟩,⟨Z933,(R (R Z4768 u8 8) u72 72),Z933,Z933⟩,⟨Z1751,(R Z6370 u104 104),Z1751,Z1751⟩,⟨(R u121 Z2519 121),Z7051,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3642,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1133,Z5086,Z1133,Z1133⟩,⟨(R u37 Z1973 37),(R (R Z6658 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),(R Z7207 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z683,Z3833,Z683,Z683⟩,⟨(R Z1356 u94 94),Z5441,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2251 108),(R Z6795 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7376 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3293,Z7647,(R u65 Z70 65)⟩,⟨Z813,Z4508,Z813,Z813⟩,⟨(R u91 Z1580 91),(R Z6138 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2395,Z6950,Z2395,Z2395⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3475,(R (R Z7792 u52 52) u116 116),(R (R Z349 u69 69) u72 72)⟩,⟨Z985,(R (R Z4803 u8 8) u72 72),Z985,Z985⟩,⟨Z1814,(R (R Z6480 u52 52) u116 116),Z1814,Z1814⟩,⟨(R Z2591 u116 116),Z7093,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z589 u44 44),Z3691,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1181,Z5115,Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6714,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),(R Z7249 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z708,Z3873,Z708,Z708⟩,⟨(R u91 Z1390 91),Z5750,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),(R Z6833 u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3123 57),(R Z7426 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R (R Z7678 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R u65 Z866 65),Z4620,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,Z6214,Z1622,Z1622⟩,⟨Z2433,(R Z6986 u94 94),Z2433,Z2433⟩⟩,⟨⟨Z463,Z3547,(R (R Z7839 u52 52) u116 116),Z463⟩,⟨Z1036,(R (R Z4866 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R Z1867 u104 104) u116 116),Z6550,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u54 (R u37 Z2706 37) 54),(R Z7137 u104 104),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z612,Z3743,Z612,Z612⟩,⟨(R u56 Z1210 56),Z5164,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2141 u44 44),(R Z6737 u94 94),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2939 121),Z7286,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,(R (R Z3984 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1422 91),Z5994,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2294 37),(R Z6861 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3174,(R Z7462 u104 104),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,Z7510,(R u65 Z22 65)⟩,⟨Z763,Z4136,Z763,Z763⟩,⟨Z1504,Z6038,Z1504,Z1504⟩,⟨Z2348,Z6900,Z2348,Z2348⟩⟩,⟨⟨(R Z190 u72 72),Z3385,(R (R (R Z7729 u52 52) u94 94) u116 116),(R Z190 u72 72)⟩,⟨Z920,(R (R Z4754 u8 8) u72 72),Z920,Z920⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6320 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2467 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z504,Z3614,Z504,Z504⟩,⟨Z1107,Z5066,Z1107,Z1107⟩,⟨(R u101 Z1938 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2807 56),(R Z7180 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z671,Z3789,Z671,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5215,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z6774,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2978 121),Z7353,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3272 56),(R Z7545 u104 104),(R u1 Z42 1)⟩,⟨Z784,Z4319,Z784,Z784⟩,⟨Z1525,(R (R Z6085 u52 52) u116 116),Z1525,Z1525⟩,⟨Z2376,(R (R Z6928 u52 52) u116 116),Z2376,Z2376⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3445,Z7762,(R (R Z297 u69 69) u72 72)⟩,⟨(R u27 Z941 27),(R (R Z4774 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1762,(R (R Z6385 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2537,(R Z7060 u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u91 Z555 91),Z3653,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1156,Z5096,Z1156,Z1156⟩,⟨(R u101 Z1997 101),(R (R Z6674 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2857 u120 120),Z7214,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z687,Z3840,Z687,Z687⟩,⟨(R u27 Z1377 27),Z5493,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2255 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3074 u52 52),Z7390,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3300,Z7654,(R u1 Z89 1)⟩,⟨(R Z824 u72 72),Z4524,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1590 91),Z6174,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2405,Z6957,Z2405,Z2405⟩⟩,⟨⟨(R u1 Z408 1),Z3489,(R Z7806 u104 104),(R u1 Z408 1)⟩,⟨Z1001,(R (R Z4831 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1819,Z6488,Z1819,Z1819⟩,⟨Z2606,Z7109,Z2606,Z2606⟩⟩,⟨⟨(R u108 Z598 108),Z3707,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u85 Z1186 85),Z5131,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2106 121),(R Z6720 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2925 57),(R Z7257 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z718 u94 94),Z3879,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1394,Z5841,Z1394,Z1394⟩,⟨(R u108 Z2272 108),(R Z6840 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3137 121),Z7433,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z139,Z3337,Z7687,Z139⟩,⟨Z885,Z4668,Z885,Z885⟩,⟨Z1631,(R (R Z6220 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2438,Z7000,Z2438,Z2438⟩⟩,⟨⟨Z478,Z3566,Z7848,Z478⟩,⟨(R Z1040 u116 116),(R (R Z4883 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1881 37),(R (R Z6556 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2740 101),Z7143,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z634,Z3749,Z634,Z634⟩,⟨Z1228,Z5171,Z1228,Z1228⟩,⟨(R u108 Z2147 108),Z6746,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2943 121),(R Z7296 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,(R (R Z4000 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1426 91),(R Z5999 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z6872,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,(R Z7467 u104 104),Z3181,Z3181⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42210 ok42210)
