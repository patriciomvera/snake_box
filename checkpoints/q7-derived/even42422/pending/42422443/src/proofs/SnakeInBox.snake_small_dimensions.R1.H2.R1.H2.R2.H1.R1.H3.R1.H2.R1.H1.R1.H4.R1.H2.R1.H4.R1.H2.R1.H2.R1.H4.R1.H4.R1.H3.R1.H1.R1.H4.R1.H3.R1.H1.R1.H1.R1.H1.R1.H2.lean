import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 126455112319016) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 882782497342078988) (lf 745551) (lf 745551)) (lf 1049465172316979368)) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 125358687682646) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1071938082556772366) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 85232590957989897410068490) (lf 963877535526600768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 135800692539428) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 8560009910810986151962) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180253)) (node (node (lf 4362346527) (lf 8264925057125391384604) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 130852219371546) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1153043558988234832) (lf 57731139018789) (lf 57731139018789)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 109962706092076) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315497029) (lf 5903651734897633214476) (lf 7315497029) (lf 7315497029)) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 1026927928028200990) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 9395658764) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868617) (lf 1062946276330831886) (lf 16711868617) (lf 16711868617)) (lf 16980549861)) (node (node (lf 1946378253) (lf 14362894422) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 90169349013516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 792721500716531744) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985951)) (node (node (lf 864779649745649816) (lf 109961632350236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1153027620231053472) (lf 120957285662756) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 128108474179749) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 12550791331) (lf 109963242962996) (lf 12550791331) (lf 12550791331)) (node (lf 16040714439) (lf 7231916387398939181068) (lf 16040714439) (lf 16040714439)) (lf 138554371768492)) (node (node (lf 7822230220957885309060) (lf 878307491996762156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 2023504) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867118911640) (lf 1071978764487606286) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 113643749955258445950943288)) (node (node (lf 86322065875085) (lf 17047249022) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362510381) (lf 13153894414) (lf 4362510381) (lf 4362510381)) (node (lf 53332689952801) (lf 882795692287361060) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808609)) (node (node (lf 55528357437477) (lf 9150611967044938924060) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 120959433146436) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 131407277777095) (lf 3359031))) (node (node (node (lf 11543879812) (lf 3441023) (lf 11543879812) (lf 11543879812)) (node (lf 11879686309) (lf 9298276008120105762874) (lf 11879686309) (lf 11879686309)) (node (lf 14832804051) (lf 999876089399083020) (lf 14832804051) (lf 14832804051)) (lf 9372022478413690945710)) (node (node (lf 1261038683667218452) (lf 1026927929504596020) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2023609) (lf 1112516660705427468) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 8191147083631627206676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 17044242358287) (lf 8264898035527627112476) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592287) (lf 120956211920916) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 999906875724660804) (lf 15101304993) (lf 15101304993)) (lf 141304224751809)) (node (node (lf 125905424130181) (lf 9298185920734395400222) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 15838576720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731273269289) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3424599) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 6862999537914772619308) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1062926485121253388) (lf 1695939) (lf 1695939)) (lf 7449976939)) (node (node (lf 1812127763) (lf 900827138327379996) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410598) (lf 136354475212896) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038163) (lf 1071941381091704846) (lf 14967038163) (lf 14967038163)) (lf 8121131109)) (node (node (lf 837756402579759250) (lf 1116999922857476160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639529) (lf 135802840023108) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 8117360110635189665818) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527069)) (node (node (lf 4362346521) (lf 9297942725255005323292) (lf 4362346521) (lf 4362346521)) (node (lf 70922862469153) (lf 107762877497376) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304034852) (lf 9445795942803289505896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 136350985551916) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315496973) (lf 8117261023746805940236) (lf 7315496973) (lf 7315496973)) (lf 13429788191944845590604)) (node (node (lf 83418980840616371656237060) (lf 878300894658461736) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 417806) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101239449) (lf 1044942872669356046) (lf 15101239449) (lf 15101239449)) (lf 16443547829)) (node (node (lf 2214830101) (lf 15033172035) (lf 2214830101) (lf 2214830101)) (node (lf 16845856923) (lf 9395896332) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 999887084515360800) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 1008911880453079192) (lf 9150539909450900865052) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 140748495257636) (lf 1614019) (lf 1614019)) (lf 134705543946405) (lf 3293467))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 128655344107682) (lf 139650057355316) (lf 128655344107682) (lf 128655344107682)) (node (lf 12396644407632502292552) (lf 8560081960708442816524) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 13503516619794991923246)) (node (node (lf 5838725143) (lf 13087637548) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296319124) (lf 15839158380) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087635) (lf 693635711844433940) (lf 6376087635) (lf 6376087635)) (lf 17249018101)) (node (node (lf 121506840682645) (lf 94568200896536) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140509) (lf 14898937870) (lf 8389140509) (lf 8389140509)) (node (lf 70925010313249) (lf 1062939679261327396) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 88255274414894044227608610) (lf 136349911810076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 130855037943876) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 3154370575) (lf 878297595049787416) (lf 3154370575) (lf 3154370575)) (node (lf 15906218149) (lf 126456722931776) (lf 15906218149) (lf 15906218149)) (node (lf 121510330785941) (lf 1152998479011381260) (lf 121510330785941) (lf 121510330785941)) (lf 2023669)) (node (node (lf 10268893333) (lf 1135014320561684532) (lf 10268893333) (lf 10268893333)) (node (lf 1564839) (lf 135804584968206) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 8560172037099036901396) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 105014166282395) (lf 9150341751067296202780) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 130851816718356) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 8560280149878373056580) (lf 6913040483) (lf 6913040483)) (lf 1157564759124410560)) (node (node (lf 125906229436549) (lf 94569274638376) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 127558113624156) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 8486313016404165951532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 6493920523659648335884) (lf 1925315) (lf 1925315)) (lf 15906726115)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 9372081019704308629600) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430036119) (lf 999889283538255886) (lf 14430036119) (lf 14430036119)) (lf 8389566549)) (node (node (lf 981886983952621714) (lf 1008916280780783688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 1112516664463523908) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1062934181703188506) (lf 1826911) (lf 1826911)) (lf 1153060609606910172)) (node (node (lf 106113677910173) (lf 98966515908636) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 122056528871456) (lf 141300197744801) (lf 141300197744801)) (lf 130307497681093) (lf 3227925))) (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 98967723868206) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465167) (lf 720652911562194956) (lf 5436465167) (lf 5436465167)) (lf 110016824868412175078228012)) (node (node (lf 99516071190661) (lf 963877533915988008) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 16577151002) (lf 1482931) (lf 1482931)) (node (lf 16711950537) (lf 1044943972181000206) (lf 16711950537) (lf 16711950537)) (lf 974951)) (node (node (lf 6241394717) (lf 1144037459110920203) (lf 6241394717) (lf 6241394717)) (node (lf 4362559517) (lf 129751768203276) (lf 4362559517) (lf 4362559517)) (node (lf 9371954918371161129118) (lf 8560280130087163756576) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106302)) (node (node (lf 6644080675) (lf 9371909845535072895004) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 120958090969136) (lf 1613893) (lf 1613893)) (lf 9003056068993060733092) (lf 3309861))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 116560715481146) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 8117450174931155845132) (lf 14698602707) (lf 14698602707)) (lf 140203773485231)) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 806229005090111500) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 7231844334202947633172) (lf 14832853203) (lf 14832853203)) (lf 141303956185273)) (node (node (lf 990879889489084564) (lf 8264852999531353325596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8388976669) (lf 17180917774) (lf 8388976669) (lf 8388976669)) (node (lf 12987084341976316379168) (lf 891809488611885104) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 14167680482238421270592)) (node (node (lf 88255274414894044227608580) (lf 9372062967922403770396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 122059079008326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870068535266164902) (lf 3350935))) (node (node (node (lf 5435940877) (lf 963877532842246168) (lf 5435940877) (lf 5435940877)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443416773) (lf 8781641047976964751372) (lf 16443416773) (lf 16443416773)) (lf 2007219)) (node (node (lf 12416393365) (lf 1008913531397734458) (lf 12416393365) (lf 12416393365)) (node (lf 2023591) (lf 1153057304226037780) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983244) (lf 1062930883168305172) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9372081034554964132026)) (node (node (lf 122606218076311) (lf 7084324429206577840156) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 96767358402586) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8707908145663846449220) (lf 15772475619) (lf 15772475619)) (lf 1157563659344150720)) (node (node (lf 8412526037914533249156) (lf 9297996775047603634216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 127558247841886) (lf 57729796874309) (lf 57729796874309)) (lf 136904835915945) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 7084387488397454164012) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6241787981) (lf 8559955859918876213260) (lf 6241787981) (lf 6241787981)) (lf 16846282987)) (node (node (lf 1220629) (lf 878294296917508126) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 891809487940616206) (lf 16711868629) (lf 16711868629)) (lf 16980582645)) (node (node (lf 51129505521691) (lf 1008922877850550356) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 9395355660) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 6493992592248802672672) (lf 69825364418591) (lf 69825364418591)) (lf 70927023726687)) (node (node (lf 123708011454623) (lf 102265050841116) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 140748226822176) (lf 141300197630113) (lf 141300197630113)) (lf 130307766132933) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 11745468579) (lf 102266661453876) (lf 11745468579) (lf 11745468579)) (node (lf 7449862223) (lf 6493992581253686394892) (lf 7449862223) (lf 7449862223)) (lf 138554371817700)) (node (node (lf 7822122132367603810436) (lf 1116999921246863400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 12013928496) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 130849266335758) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2023655)) (node (node (lf 6241361933) (lf 15436636262) (lf 6241361933) (lf 6241361933)) (node (lf 8389091381) (lf 10334978062) (lf 8389091381) (lf 8389091381)) (node (lf 53332690051153) (lf 9445804910420125663264) (lf 53332690051153) (lf 53332690051153)) (lf 2105473)) (node (node (lf 1368227) (lf 9298167905236374257692) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 130853695766576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616135) (lf 3506473))) (node (node (node (lf 3020136461) (lf 3219847) (lf 3020136461) (lf 3020136461)) (node (lf 3020201997) (lf 125356808634426) (lf 3020201997) (lf 3020201997)) (node (lf 51132995510293) (lf 9445615748240659480588) (lf 51132995510293) (lf 51132995510293)) (lf 1144045712696983726)) (node (node (lf 7895918115861830975622) (lf 1144021519413788718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 135799081926668) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 7231862348601457147924) (lf 16846151899) (lf 16846151899)) (lf 2056315)) (node (node (lf 1302559) (lf 9297870667660967264284) (lf 1302559) (lf 1302559)) (node (lf 11658900732827557789724) (lf 96766955749396) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 17248821471) (lf 1062946276331094064) (lf 17248821471) (lf 17248821471)) (lf 141304358969569)) (node (node (lf 99517413531813) (lf 9297996769550045495326) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 140750776959046) (lf 127008023060679) (lf 127008023060679)) (lf 57731273498697) (lf 3547567))) (node (node (node (lf 3288604685) (lf 1116999920173121560) (lf 3288604685) (lf 3288604685)) (node (lf 61026184060943) (lf 136352864600136) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330671253) (lf 9445795892225754628108) (lf 121510330671253) (lf 121510330671253)) (lf 2056403)) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 1112510064977739808) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715324264476) (lf 9445723839029763080212) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8658067549)) (node (node (lf 999903581619609754) (lf 9150359765465805717532) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325179) (lf 120956614574106) (lf 17114325179) (lf 17114325179)) (node (lf 57731139264549) (lf 1044956066809086032) (lf 57731139264549) (lf 57731139264549)) (lf 3514795)) (node (node (lf 3154452519) (lf 109962437656616) (lf 3154452519) (lf 3154452519)) (node (lf 15638012101) (lf 129757942218856) (lf 15638012101) (lf 15638012101)) (lf 128108474212521) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 136350717116456) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 990868890009583628) (lf 876623) (lf 876623)) (lf 1117020816129196200)) (node (node (lf 1543675923) (lf 878300893853155356) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 125359358771296) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 882790193923571726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 1008913531800387648) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 882803945067020336) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 738675006653104154) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085)) (node (node (lf 6509830175) (lf 8412499009715336232988) (lf 6509830175) (lf 6509830175)) (node (lf 4362477601) (lf 140747824168986) (lf 4362477601) (lf 4362477601)) (node (lf 59930162274341) (lf 9445732885811436437596) (lf 59930162274341) (lf 59930162274341)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 123156845821996) (lf 128104984289447) (lf 128104984289447)) (node (lf 5167947789) (lf 6493947545257412608012) (lf 5167947789) (lf 5167947789)) (lf 68726792478821)) (node (node (lf 83418980732527781374738436) (lf 13087522846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 12013633548) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430052505) (lf 1071953475719790606) (lf 14430052505) (lf 14430052505)) (lf 16980549845)) (node (node (lf 51129237069837) (lf 1117010368419266646) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 96766418878476) (lf 1531963) (lf 1531963)) (node (lf 123710025097375) (lf 8781442900588476366880) (lf 123710025097375) (lf 123710025097375)) (lf 141304358985919)) (node (node (lf 1008894837821505688) (lf 9298059818845317169180) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027619828400288) (lf 127554355527716) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 134706081079493) (lf 3195163))) (node (node (node (lf 882795696851353733) (lf 3424627) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 102266259734690) (lf 123157382692916) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040845519) (lf 792710505600253964) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 1237015) (lf 1026927928967725100) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 16577708126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 1062977062656868366) (lf 1794139) (lf 1794139)) (lf 13872528070710259515448)) (node (node (lf 121506572230805) (lf 1135043458626453624) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362510365) (lf 13288128526) (lf 4362510365) (lf 4362510365)) (node (lf 70925010329633) (lf 990882084149657636) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808577)) (node (node (lf 55528894308389) (lf 9298185919634883772444) (lf 55528894308389) (lf 55528894308389)) (node (lf 954873085387358340) (lf 122058944790596) (lf 954873085387358340) (lf 954873085387358340)) (lf 131407277777063) (lf 3522871))) (node (node (node (lf 11544002701) (lf 3309953) (lf 11544002701) (lf 11544002701)) (node (lf 11879686285) (lf 109964048269376) (lf 11879686285) (lf 11879686285)) (node (lf 14295916741) (lf 1044912086343876620) (lf 14295916741) (lf 14295916741)) (lf 958563)) (node (node (lf 1261038684137005078) (lf 1035935128759353396) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564851) (lf 1112518859728715788) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 882786896194338836) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 52228882915343) (lf 8412471988117571960860) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 122055723565076) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 1044942872669454404) (lf 141302345474209) (lf 141302345474209)) (lf 141304224555201)) (node (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 15972810832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500738633) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 7084360466799689891884) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 1071933684510212108) (lf 1794255) (lf 1794255)) (lf 7449960547)) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 87966299193358) (lf 14430134471) (lf 14430134471)) (lf 8121131093)) (node (node (lf 981871590655615122) (lf 1135014321366990912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 1112510067393658948) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 882790194729222170) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513900345131228)) (node (node (lf 6509830169) (lf 6862999529118679597084) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 108862389141536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 130307766132963) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 128105521225897) (lf 138550008840236) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465223) (lf 8559982881516640485388) (lf 5436465223) (lf 5436465223)) (lf 13429788191944845590572)) (node (node (lf 99516071190675) (lf 878307491728326696) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995944616) (lf 1466382) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711852233) (lf 1062957271447273486) (lf 16711852233) (lf 16711852233)) (lf 16443416757)) (node (node (lf 51129505521685) (lf 15033983072) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126004372998078618) (lf 120955675049996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194702) (lf 1071944679627030560) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 1008911880453062808) (lf 9298113862040845713436) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630403) (lf 107763951239216) (lf 1630403) (lf 1630403)) (lf 9003074085041039229124) (lf 3326235))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 105565599039546) (lf 128655344124066) (lf 128655344124066)) (node (lf 5839167571) (lf 8707655913298387664908) (lf 5839167571) (lf 5839167571)) (lf 13503584176538449985582)) (node (node (lf 10268893331) (lf 1135001672419401772) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 16577822828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8255168603) (lf 8117261028144852451348) (lf 8255168603) (lf 8255168603)) (lf 16712114409)) (node (node (lf 121506840682637) (lf 123155503644696) (lf 121506840682637) (lf 121506840682637)) (node (lf 3557138461) (lf 15570108430) (lf 3557138461) (lf 3557138461)) (node (lf 70925010214945) (lf 7305793455477668479024) (lf 70925010214945) (lf 70925010214945)) (lf 70926889394241)) (node (node (lf 88255274378863047984037892) (lf 138548935098396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 140750642741316) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 3277117))) (node (node (node (lf 81605370723245044522893318) (lf 878304192119652376) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218125) (lf 136352327729216) (lf 15906218125) (lf 15906218125)) (node (lf 14832804037) (lf 8191345237617185357836) (lf 14832804037) (lf 14832804037)) (lf 2056437)) (node (node (lf 10805780631) (lf 1144021519816441908) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 135805524606990) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 990873288056635412) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731)) (node (node (lf 122606352326811) (lf 9297915703657241051164) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 140747421515796) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 8707854102468317904964) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 129757136912476) (lf 44535120453701) (lf 44535120453701)) (lf 136904835916005) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 7231790286609372577804) (lf 1925339) (lf 1925339)) (lf 16846266603)) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 126459138850916) (lf 3288703017) (lf 3288703017)) (node (lf 122609976631447) (lf 1044925280483049486) (lf 122609976631447) (lf 122609976631447)) (lf 8389566517)) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1112519962998456388) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1153006175592775706) (lf 69825498701911) (lf 69825498701911)) (lf 1139548161054703836)) (node (node (lf 123705863954589) (lf 7084387479601361141788) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 127554087092256) (lf 106115288670369) (lf 106115288670369)) (lf 130307497681061) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 138550143057966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 8117288045344570212364) (lf 6375989319) (lf 6375989319)) (lf 13429788191944442740780)) (node (node (lf 117110136316053) (lf 1008913530189774888) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 10737836064) (lf 1532083) (lf 1532083)) (node (lf 15101141145) (lf 1071965570347876366) (lf 15101141145) (lf 15101141145)) (lf 974935)) (node (node (lf 1946329101) (lf 1144037463741677664) (lf 1946329101) (lf 1946329101)) (node (lf 8389140539) (lf 130851279847436) (lf 8389140539) (lf 8389140539)) (node (lf 9371954918370892693662) (lf 9445723845626832846880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099733975230)) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 122057602613296) (lf 55531042054213) (lf 55531042054213)) (lf 9003074083391570215076) (lf 3326245))) (node (node (node (lf 122891) (lf 3506553) (lf 122891) (lf 122891)) (node (lf 3288702989) (lf 117660227125306) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 8191237151226128269324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203773452463)) (node (node (lf 10671546515) (lf 1035935128356700206) (lf 10671546515) (lf 10671546515)) (node (lf 516135) (lf 1112473779751305228) (lf 516135) (lf 516135)) (node (lf 16846135515) (lf 720657309608706068) (lf 16846135515) (lf 16846135515)) (lf 17249018041)) (node (node (lf 990879889489084556) (lf 8412426952121298173980) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11658900736126495391788) (lf 84672327663636) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15101321437) (lf 990888681219424304) (lf 15101321437) (lf 15101321437)) (lf 141304359002361)) (node (node (lf 99517145063587) (lf 9372080982320913285148) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 127556637229126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870067985174806694) (lf 3375425))) (node (node (node (lf 3288604687) (lf 1008913529116033048) (lf 3288604687) (lf 3288604687)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295802005) (lf 9445723834631716569100) (lf 14295802005) (lf 14295802005)) (lf 2056439)) (node (node (lf 12416458905) (lf 1035935129162006586) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 98416626106394) (lf 2023575) (lf 2023575)) (node (lf 105180088500219139439820828) (lf 1153002877057892372) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2072701)) (node (node (lf 122608365592731) (lf 7379472334386467536924) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 107762474844186) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 9445777908613570691140) (lf 15504007331) (lf 15504007331)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 8265006128515753967656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 129757271130206) (lf 13490512069) (lf 13490512069)) (lf 128108608430249) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440740) (lf 102266124582956) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315529805) (lf 8707529812508821061644) (lf 7315529805) (lf 7315529805)) (lf 1958123)) (node (node (lf 29139004497941) (lf 878297595452440606) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 139653412798566) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255881) (lf 96762392346638) (lf 15101255881) (lf 15101255881)) (lf 16712114405)) (node (node (lf 15944730714125) (lf 1026937276360065108) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 81373255860236) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 738678305187987488) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711704186634747966)) (node (node (lf 106113677893785) (lf 9150422815860589019164) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 96768029491236) (lf 869299194036617376) (lf 869299194036617376)) (lf 130307766132901) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 7896071253637961613364) (lf 12550791341) (lf 12550791341)) (node (lf 6375989263) (lf 7231862344203410636812) (lf 6375989263) (lf 6375989263)) (lf 130307833233580)) (node (node (lf 7822230220957885309074) (lf 1144021519011135528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 16577331248) (lf 3557072917) (lf 3557072917)) (node (lf 1008923978503880856) (lf 140746078945294) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2023639)) (node (node (lf 88521223397525) (lf 1135033563021803622) (lf 88521223397525) (lf 88521223397525)) (node (lf 3959791645) (lf 10737680398) (lf 3959791645) (lf 3959791645)) (node (lf 70925010329693) (lf 7231916400593078714404) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401)) (node (node (lf 1859747) (lf 9371954881531346681884) (lf 1859747) (lf 1859747)) (node (lf 97926681115941660810297348) (lf 140749300564016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 8191246158425383026700) (lf 64327135043605) (lf 64327135043605)) (lf 1076488969238724782)) (node (node (lf 1253401) (lf 878304193998700596) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 1112510063635562508) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 738671708118220820) (lf 14967070875) (lf 14967070875)) (lf 8523849851)) (node (node (lf 18144022454287) (lf 9371657643955939688476) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126092673052) (lf 107762072190996) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101321377) (lf 1071953475720052784) (lf 15101321377) (lf 15101321377)) (lf 141304358969537)) (node (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 14764703824) (lf 127007083520135) (lf 127007083520135)) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 5436088333) (lf 1135014318682636312) (lf 5436088333) (lf 5436088333)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206549) (lf 693635708220506126) (lf 134705007206549) (lf 134705007206549)) (lf 2056371)) (node (node (lf 85232590831888008332066826) (lf 1144021520219095098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 1112511164489383968) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 9445732846229017837588) (lf 139103053766869) (lf 139103053766869)) (lf 8389501021)) (node (node (lf 999903581619609750) (lf 9297933718055750565916) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819226783) (lf 122056126218266) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 1071977664975962192) (lf 59930430971973) (lf 59930430971973)) (lf 3547567)) (node (node (lf 6912548903) (lf 123156577386536) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325892) (lf 140753058660456) (lf 127556839325892) (lf 127556839325892)) (lf 136904835670185) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 999876089398542348) (lf 876635) (lf 876635)) (lf 1117020815994978472)) (node (node (lf 1812111379) (lf 878304192388087836) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 9298185957018279116896) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419007622332438) (lf 84667764260878) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007157)) (node (node (lf 120409073885339) (lf 1026927930309902400) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 1112497972765573188) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 7231916395095520575514) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 2214830105) (lf 95667980976156) (lf 2214830105) (lf 2214830105)) (node (lf 8657575985) (lf 90170691190816) (lf 8657575985) (lf 8657575985)) (node (lf 107598678076773038304280612) (lf 9445777921807710224476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 125355869110316) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315628109) (lf 7231817308207136849932) (lf 7315628109) (lf 7315628109)) (lf 68726792478765)) (node (node (lf 83418980840616371656237074) (lf 1144021518340046878) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318457409704) (lf 9396215820) (lf 97318457409704) (lf 97318457409704)) (node (lf 15101239497) (lf 107757508788238) (lf 15101239497) (lf 15101239497)) (lf 16980549813)) (node (node (lf 6241361947) (lf 1026943873429831776) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751532957909018) (lf 107761535320076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 882793493264105504) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 8265006124671624773784) (lf 8412670146501176623132) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 565315) (lf 129753378816036) (lf 565315) (lf 565315)) (lf 134706081079461) (lf 3244315))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 128654538801314) (lf 9371954894725486215220) (lf 128654538801314) (lf 128654538801314)) (node (lf 130856783569094) (lf 8117360102938608271372) (lf 130856783569094) (lf 130856783569094)) (lf 69826438291503)) (node (node (lf 2080579607) (lf 1035935128222482476) (lf 2080579607) (lf 2080579607)) (node (lf 828761849185206420) (lf 15570722920) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376104027) (lf 6493947549655459119124) (lf 6376104027) (lf 6376104027)) (lf 13872496543863466164280)) (node (node (lf 121506572230797) (lf 1144050657881211000) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389140533) (lf 655374) (lf 8389140533) (lf 8389140533)) (node (lf 70925010313297) (lf 999889283538616356) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 55528894341157) (lf 126454307012636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 127556503011396) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 94568470126724) (lf 878288798956634136) (lf 94568470126724) (lf 94568470126724)) (node (lf 15906250925) (lf 123158187999296) (lf 15906250925) (lf 15906250925)) (node (lf 14295916693) (lf 1062926485121794060) (lf 14295916693) (lf 14295916693)) (lf 958547)) (node (node (lf 1261038684137005076) (lf 13087703092) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1466535) (lf 12013142030) (lf 1466535) (lf 1466535)) (node (lf 53332555817045) (lf 8117450179329202356244) (lf 53332555817045) (lf 53332555817045)) (lf 16980599003)) (node (node (lf 86441664369572614550765582) (lf 8486258964412544385052) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 127553281785876) (lf 4228341807) (lf 4228341807)) (node (lf 17248821409) (lf 1062957271447371844) (lf 17248821409) (lf 17248821409)) (lf 141303956119745)) (node (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 17180917840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500738601) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 7379508371979579588652) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 5682263784414951669772) (lf 1925327) (lf 1925327)) (lf 8255299691)) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 139653010145376) (lf 3288719401) (lf 3288719401)) (node (lf 14967038151) (lf 792723697592205326) (lf 14967038151) (lf 14967038151)) (lf 8121131061)) (node (node (lf 981886983952629915) (lf 1144021520621748288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 1112511166905303108) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 990876586591518746) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1153060609606975724)) (node (node (lf 6510092321) (lf 7084360458003596869660) (lf 6510092321) (lf 6510092321)) (node (lf 106115691323553) (lf 10738073632) (lf 106115691323553) (lf 106115691323553)) (lf 128108474425541) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 139649520484396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6376005711) (lf 6493974566855176880140) (lf 6376005711) (lf 6376005711)) (lf 13429720636300764741676)) (node (node (lf 99516339658901) (lf 900827139132686376) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 974862) (lf 434227) (lf 434227)) (node (lf 14295834777) (lf 1071964470836232206) (lf 14295834777) (lf 14295834777)) (lf 991351)) (node (node (lf 2214830093) (lf 1117015865977405536) (lf 2214830093) (lf 2214830093)) (node (lf 4362559541) (lf 122055186694156) (lf 4362559541) (lf 4362559541)) (node (lf 8265145767599913156766) (lf 1153009474127659040) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140203773386943)) (node (node (lf 1335331) (lf 8265105201110486532124) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 108863462883376) (lf 1728707) (lf 1728707)) (lf 9003074085041039229092) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8781442889593360089100) (lf 14430150867) (lf 14430150867)) (lf 13503584176538181550126)) (node (node (lf 10671562903) (lf 878307492130979886) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 17181892736) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 8191048004439824875540) (lf 6376087579) (lf 6376087579)) (lf 16712114361)) (node (node (lf 121506572181645) (lf 7379409283991684235292) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389042221) (lf 15838576654) (lf 8389042221) (lf 8389042221)) (node (lf 12987084341976450695200) (lf 882802289357127728) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926620958785)) (node (node (lf 88255274414891845003001860) (lf 139648446742556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 13288210502) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266394278) (lf 3309885))) (node (node (node (lf 2214715405) (lf 878307490654584856) (lf 2214715405) (lf 2214715405)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443482325) (lf 8560280119092047478796) (lf 16443482325) (lf 16443482325)) (lf 2007267)) (node (node (lf 101715631349909) (lf 878307492936286266) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023615) (lf 882803943187972116) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 999880487445594132) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 122606352326807) (lf 6641602571436743295004) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 87971265249306) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 9445723865418042146884) (lf 15772459235) (lf 15772459235)) (lf 1157564759124213952)) (node (node (lf 8412526040113757855906) (lf 9297969753449839362088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 130856648556636) (lf 57729259987013) (lf 57729259987013)) (lf 128108608659657) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 9297969755648862617644) (lf 57727649128485) (lf 57727649128485)) (node (lf 128657491869890) (lf 666609716033650700) (lf 128657491869890) (lf 128657491869890)) (lf 1941739)) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 136354743648356) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 1062939679260966926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533)) (node (node (lf 18143888236565) (lf 1135017070347386952) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 120958292295760) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8560280126788628873242) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609204256988)) (node (node (lf 106113677910169) (lf 7379535384781250838556) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 129753110380576) (lf 141300197695665) (lf 141300197695665)) (lf 125909316706469) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432255142) (lf 139649654702126) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731143) (lf 8560009903114404757516) (lf 7449731143) (lf 7449731143)) (lf 139104127639781)) (node (node (lf 117110136348821) (lf 1026927928699289640) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 12013797408) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 1153030364848504846) (lf 16711950489) (lf 16711950489)) (lf 2040055)) (node (node (lf 51129237020685) (lf 15302418532) (lf 51129237020685) (lf 51129237020685)) (node (lf 3959857197) (lf 140746884644876) (lf 3959857197) (lf 3959857197)) (node (lf 9371950412022486253726) (lf 8781650066171335786528) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881518900173848766)) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 127555160834096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9003074085041038983332) (lf 3408169))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 7315267629) (lf 123157785346106) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 8560172032700990390284) (lf 1744981) (lf 1744981)) (lf 140203773255855)) (node (node (lf 10671546503) (lf 13087653934) (lf 10671546503) (lf 10671546503)) (node (lf 319511) (lf 1112477078286237708) (lf 319511) (lf 319511)) (node (lf 14832853147) (lf 8117288049742616723476) (lf 14832853147) (lf 14832853147)) (lf 16712016057)) (node (node (lf 990878240020267148) (lf 86871887822876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900736126495391772) (lf 87970862596116) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 141302345490653) (lf 999895880608383024) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002337)) (node (node (lf 99517413499043) (lf 8412490003615593103390) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 129755660517446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1908841) (lf 3440961))) (node (node (node (lf 5436088335) (lf 1035935126880305176) (lf 5436088335) (lf 5436088335)) (node (lf 1062946280693858444) (lf 125357748158536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443416725) (lf 9445732841830971326476) (lf 16443416725) (lf 16443416725)) (lf 2023651)) (node (node (lf 828750302635278484) (lf 13087752250) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361316282518) (lf 98417028759584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715726917660) (lf 8560280123490093989908) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492573)) (node (node (lf 855771900802187414) (lf 8264916049926136627228) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325103) (lf 108861986488346) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 9445795923012080205892) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139)) (node (node (lf 8412526040113757855876) (lf 9150449844055423057960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128106595147973) (lf 130856782774366) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 10920940896786848227366) (lf 105564659515436) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436448781) (lf 8781316788803793485836) (lf 5436448781) (lf 5436448781)) (lf 1925347)) (node (node (lf 46732801155093) (lf 878307491057238046) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950551) (lf 990888681219162126) (lf 16711950551) (lf 16711950551)) (lf 16712114389)) (node (node (lf 1946378261) (lf 14228676692) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 84671790792716) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 7231916398394055458848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 115457138711704186634616894)) (node (node (lf 123708011454621) (lf 105563585773596) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119024) (lf 107763145932836) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 134705812644037) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 12550774947) (lf 105565196386356) (lf 12550774947) (lf 12550774947)) (node (lf 7449731087) (lf 738667310071709708) (lf 7449731087) (lf 7449731087)) (lf 138554371817644)) (node (node (lf 7822230218758660702340) (lf 810742495423397932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 13154803780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253227672) (lf 1071977664975962126) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2039929)) (node (node (lf 88521223397517) (lf 16644595832) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389091373) (lf 11006148622) (lf 8389091373) (lf 8389091373)) (node (lf 53332690051105) (lf 792723699739787300) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841377)) (node (node (lf 1351717) (lf 8486529180390187106332) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 108864805060676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777123) (lf 3473717))) (node (node (node (lf 94568470126724) (lf 3359103) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926403915789) (lf 136351925076026) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 9445624755439914237964) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1144045712696787118)) (node (node (lf 1261025489527685140) (lf 878307492533633076) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1515687) (lf 1112511163147206668) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 792714903646765076) (lf 14698569883) (lf 14698569883)) (lf 8389615675)) (node (node (lf 52229017165851) (lf 6346436651858344083484) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 108861583835156) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 8781713125362212110384) (lf 141302345490593) (lf 141302345490593)) (lf 141304358772929)) (node (node (lf 125905692598437) (lf 9371954882630858309662) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 14898937936) (lf 127008023109831) (lf 127008023109831)) (lf 66527500755017) (lf 3195205))) (node (node (node (lf 5436219405) (lf 1144021517937393688) (lf 5436219405) (lf 5436219405)) (node (lf 12819243183) (lf 9298185950421209350228) (lf 12819243183) (lf 12819243183)) (node (lf 134704470204565) (lf 792714901499052046) (lf 134704470204565) (lf 134704470204565)) (lf 1859795)) (node (node (lf 85232590957989897477251082) (lf 900827140743299136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 1112518861070893088) (lf 3825639449) (lf 3825639449)) (node (lf 121510733455517) (lf 7231844337501482516506) (lf 121510733455517) (lf 121510733455517)) (lf 141304224768237)) (node (node (lf 999903581552459926) (lf 9371720694350722990108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 127553684439066) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 1153042459476590672) (lf 59930430971941) (lf 59930430971941)) (lf 3178765)) (node (node (lf 6912598055) (lf 9298167911833444024360) (lf 6912598055) (lf 6912598055)) (node (lf 647245) (lf 140753327095916) (lf 647245) (lf 647245)) (lf 1117020816129425608) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855844362) (lf 1044912086343335948) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 1925227)) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248573974) (lf 990876586591076366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389599349)) (node (node (lf 120409073901723) (lf 13087801408) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 107764152664132) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 792718202181648410) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224653533)) (node (node (lf 4362346525) (lf 9150368772665060474908) (lf 4362346525) (lf 4362346525)) (node (lf 8657575969) (lf 96767761055776) (lf 8657575969) (lf 8657575969)) (node (lf 107598382910851810972958756) (lf 9445795937305731367006) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326221))) (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 126455380754476) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241755149) (lf 693631313797922828) (lf 6241755149) (lf 6241755149)) (lf 68726792429613)) (node (node (lf 83418980840616371454885892) (lf 878296496611885096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 16577036300) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950549) (lf 999906875724562446) (lf 16711950549) (lf 16711950549)) (lf 16443547861)) (node (node (lf 18143888187405) (lf 15033171979) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325083) (lf 108861046964236) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612375) (lf 990879885126402080) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615)) (node (node (lf 1008911880453079196) (lf 116558702215196) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 581699) (lf 130852890460196) (lf 581699) (lf 581699)) (lf 130307497435301) (lf 3277083))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124076) (lf 125356405981236) (lf 128655344124076) (lf 128655344124076)) (node (lf 6510223433) (lf 8191147079233580695564) (lf 6510223433) (lf 6510223433)) (lf 13503584176538450182222)) (node (node (lf 5838675991) (lf 11543273516) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319140) (lf 16577790056) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 7231817312605183361044) (lf 6241869851) (lf 6241869851)) (lf 13872528070710259417144)) (node (node (lf 88521223348365) (lf 1144052856904466556) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362444829) (lf 14764703758) (lf 4362444829) (lf 4362444829)) (node (lf 53332555735073) (lf 1044925280483409956) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590881)) (node (node (lf 88253503491431971867082756) (lf 9150620974244193681436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 129755526299716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407143526599) (lf 3440955))) (node (node (node (lf 2080497671) (lf 878294296514854936) (lf 2080497671) (lf 2080497671)) (node (lf 11611185293) (lf 125357211287616) (lf 11611185293) (lf 11611185293)) (node (lf 121510330785989) (lf 1071933684510752780) (lf 121510330785989) (lf 121510330785989)) (lf 111830139851395718072385586)) (node (node (lf 88520954929301) (lf 1116999922052169780) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 135804450734094) (lf 1466519) (lf 1466519)) (node (lf 51133398294557) (lf 8191237155624174780436) (lf 51133398294557) (lf 51133398294557)) (lf 16980598971)) (node (node (lf 88521357615255) (lf 92369446043676) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 129752305074196) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 1153029265336959044) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124410592)) (node (node (lf 125905692565637) (lf 6641602578033813061672) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 122060555403356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731139051561) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 8412526040109193527340) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 5903624713299868942348) (lf 1794243) (lf 1794243)) (lf 16040960235)) (node (node (lf 14161191059) (lf 1035935127148740636) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 9298276029010826690656) (lf 4362477615) (lf 4362477615)) (node (lf 14967038103) (lf 882795691481792526) (lf 14967038103) (lf 14967038103)) (lf 8389566565)) (node (node (lf 981886983818403986) (lf 954873085252239432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622761) (lf 1044942877702815812) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471708) (lf 1044919782925271066) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1153060609606975708)) (node (node (lf 88521357631641) (lf 8264952078723155656732) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 120957017227296) (lf 141300197744817) (lf 141300197744817)) (lf 128108474425509) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 9372080991117006307372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449747535) (lf 7231844329804901122060) (lf 7449747535) (lf 7449747535)) (lf 13429788191944845393964)) (node (node (lf 117108525703317) (lf 954870334661230632) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 2023438) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 999907975236206606) (lf 16711852185) (lf 16711852185)) (lf 1040503)) (node (node (lf 51129505521677) (lf 1135030264486920288) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362559533) (lf 127552744914956) (lf 4362559533) (lf 4362559533)) (node (lf 9371954918371161194654) (lf 8191345248612301635616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099734106334)) (node (node (lf 2617548835) (lf 117658213859356) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 11811815472) (lf 1859779) (lf 1859779)) (lf 8707908163813707907236) (lf 3227941))) (node (node (node (lf 108862792450183) (lf 3449251) (lf 108862792450183) (lf 108862792450183)) (node (lf 3288703013) (lf 9298059835337991585850) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 882782498147827724) (lf 14698586323) (lf 14698586323)) (lf 140203773485287)) (node (node (lf 10268893319) (lf 900827139535339566) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 135799081385996) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 6493974571253223391252) (lf 14967087323) (lf 14967087323)) (lf 17249018089)) (node (node (lf 720662262378037388) (lf 7895918118056491204636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389042205) (lf 15972810766) (lf 8389042205) (lf 8389042205)) (node (lf 12987084341976450596896) (lf 8781532981377116962864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 14167680482238421467232)) (node (node (lf 88255274414894044026257412) (lf 9298275991627431346204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 120959567364166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9076843046387410583718) (lf 3326269))) (node (node (node (lf 3288457229) (lf 900827138058944536) (lf 3288457229) (lf 3288457229)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832803989) (lf 8707854071681992327180) (lf 14832803989) (lf 14832803989)) (lf 2007251)) (node (node (lf 10805780629) (lf 954870335869190202) (lf 10805780629) (lf 10805780629)) (node (lf 1368215) (lf 98416223453204) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 1044916484390387732) (lf 68725718556701) (lf 68725718556701)) (lf 16846119099)) (node (node (lf 122608365609119) (lf 6862963500321660567580) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 90170288537626) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 9445732872617296904260) (lf 15369789603) (lf 15369789603)) (lf 1157564758855778496)) (node (node (lf 8412490009117514285188) (lf 102265856147496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 140752253354076) (lf 57729796874311) (lf 57729796874311)) (lf 128108608659625) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 9371756731943835041836) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436448837) (lf 8117234002149041668108) (lf 5436448837) (lf 5436448837)) (lf 16040943843)) (node (node (lf 7748434236364146507923) (lf 1144021518205829148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 138553766936676) (lf 4362477609) (lf 4362477609)) (node (lf 15101255893) (lf 882802288551657486) (lf 15101255893) (lf 15101255893)) (lf 7852433461)) (node (node (lf 2214830107) (lf 1144024269602144328) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 1153057309863182440) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8707854079378573721626) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 123705863954585) (lf 8412553052910864777244) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 130852622024736) (lf 141300197695649) (lf 141300197695649)) (lf 134706081112293) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432255140) (lf 7084387492795500675124) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5302181903) (lf 8707583855704349605900) (lf 5302181903) (lf 5302181903)) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 13087604776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 12013830180) (lf 1466515) (lf 1466515)) (node (lf 16711753881) (lf 129749620490254) (lf 16711753881) (lf 16711753881)) (lf 2089207)) (node (node (lf 6241361941) (lf 1135032463510175844) (lf 6241361941) (lf 6241361941)) (node (lf 3959857181) (lf 9932275726) (lf 3959857181) (lf 3959857181)) (node (lf 1843297) (lf 9445732852826087604256) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 129754184122416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892455) (lf 3457321))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 9298167921729048674362) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 8707745985290935238668) (lf 46734814781461) (lf 46734814781461)) (lf 1144045712696983758)) (node (node (lf 14429708439) (lf 1116999921649516590) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 98415686582284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 8560009907512451268628) (lf 14967070931) (lf 14967070931)) (lf 9445854497302812360888)) (node (node (lf 990879889489035404) (lf 9150296715071022415900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658900736126495326236) (lf 90169885884436) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 123710025212065) (lf 1044931877553176624) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)) (node (node (lf 125906229436579) (lf 102265185058846) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 130855172161606) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755045) (lf 3522881))) (node (node (node (lf 5436219407) (lf 13087473688) (lf 5436219407) (lf 5436219407)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 8707908114877520871436) (lf 134705007206597) (lf 134705007206597)) (lf 2056419)) (node (node (lf 1269787) (lf 1116999922454822970) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 135800424103968) (lf 1515577) (lf 1515577)) (node (lf 105181121517887267174711324) (lf 8707854076080038838292) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8658067565)) (node (node (lf 999887088878043286) (lf 8412490002516081475612) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819325087) (lf 10335420442) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 999920069864292432) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 1368103) (lf 9371810772940340330536) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 140752387571806) (lf 15638012103) (lf 15638012103)) (lf 136904835899561) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227364) (lf 9371810775139363586092) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6241755205) (lf 9445399575458545303564) (lf 6241755205) (lf 6241755205)) (lf 2056427)) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255833) (lf 1044931877552914446) (lf 15101255833) (lf 15101255833)) (lf 16712114357)) (node (node (lf 51129237069845) (lf 1144030866671910996) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 87970325725196) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 7305703374689027883040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985967)) (node (node (lf 123708011454617) (lf 9371810766343270563868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119008) (lf 11006509092) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 134705812644005) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 15772115117) (lf 9371810779537410097204) (lf 15772115117) (lf 15772115117)) (node (lf 14966972615) (lf 8707601870102859120652) (lf 14966972615) (lf 14966972615)) (lf 1135037413930598572)) (node (node (lf 7822230220957683957892) (lf 878300894926897196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1466448) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867253129368) (lf 1062971565098647566) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 13872528070710259515496)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389091357) (lf 11811553294) (lf 8389091357) (lf 8389091357)) (node (lf 70925010329681) (lf 8707655926492527198244) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345)) (node (node (lf 29140078370853) (lf 125354795368476) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 13153992772) (lf 125908377182341) (lf 125908377182341)) (lf 128108608643271) (lf 3522869))) (node (node (node (lf 10470137988) (lf 3383707) (lf 10470137988) (lf 10470137988)) (node (lf 7315234829) (lf 138550948364346) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509764628) (lf 990868890010124300) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1144045712428351662)) (node (node (lf 10330428900450345598996) (lf 900827139937992756) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 1044933529236733964) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 8117360107336654782484) (lf 16846119067) (lf 16846119067)) (lf 8523833403)) (node (node (lf 52229017165839) (lf 6862945485923151052828) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 9932767252) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 990899676335702084) (lf 17248821469) (lf 17248821469)) (lf 141304224751841)) (node (node (lf 125906229469349) (lf 125354929586206) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 15570108496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66527500754985) (lf 3227973))) (node (node (node (lf 5436219425) (lf 878294296783290396) (lf 5436219425) (lf 5436219425)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 990873288056143886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1859763)) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 98417297195044) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 8117288053041151606810) (lf 139103053766813) (lf 139103053766813)) (lf 141304224768221)) (node (node (lf 1318945) (lf 7379481341585722294300) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 129752707727386) (lf 17114325151) (lf 17114325151)) (node (lf 64328477483045) (lf 1062971565098647632) (lf 64328477483045) (lf 64328477483045)) (lf 3195149)) (node (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (node (lf 876621) (lf 792710503452491788) (lf 876621) (lf 876621)) (lf 1117020816129425576) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p26654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2274bc5611d2d3c4622084149deb134c77a4f0f87560fcc7334f0d82ce0bd2785c40b0a1120f640d883c9e1316342ce86829e0f0ea423583c89e0b18243254f0387723c066e5862c9dff052c77ec26300c53bee1d4846b00820f0a77cc61b04fe09120fac6fb09e907b60fa801703d93bde35087129deb134434147c3862e0c3405e42d785ae1f643e14ead8eda3ab43b74ef38d9e13023d1c8590f453bc618a839a9d6718747594dbf898218146df85fc9ddf1814301856b0ba51dfe42c877e9d230eb420a4d9b875201041e24c87990e049409b8c7a990f31fc08e8c8699ff0acc6cd483b920624343a089089027204c41d87e098531bac3994c218df618ba201c0bd02a90cae159837706551006200812d022e04c46144401880204e40928c20880330cc0908cfe87fb100c20083fd0df63a42776c54909e93bae159832a9dd3187c3414ee784ce370a772c2671dc706d41244829909e20a2770c1a703460c5c1ce4edf889a1a0a76ec08101b6028274ac5531d293a46748862e9db7156476048419082199a76cc0370282023405f4ed78c36197276ac6fb17b53b4e00e81ee9da3369c3e44ecf822e04a46644ecd89e63b2e40787fc905b20b442c87fc8f1f21643c74791908e1e42764c84d10391e863d088570fb5202642788089d8f06d40f84ec5875e187420a4ec38c3e18743414ec18d9e1d9a72ac4cf1ca93afe75d84149d7b12643b34ebb8c32185c3414eb99ce20bd436887709d0b05ac7424eb78292142275ac4db02193ace0dd824a9cf3157473c4eb18e5a14c2757c66d0cee1c4a756c6990e253aae01c826700c93aa61d786829d4f186c7514ea58c361052751c2671bc53a860da81ea9d3f04f402f4e9d9b4e20aa74dc31707353a6629d84f48f9720ec3e547878fa21e1a74bc46b0a113a5623785089d271c7c32e480f90b2203a748c8311d1f36cc27a4e8d8d461c32745c3a9007616841e24e89811a1c52743c61b04953a1626d810a9d07052c02f4e818d761adc29a4e7f8d761adc29547a790761e9a73ec1b504e939ee0da824a9cf31c942984e77836a07ba73ac0ef08e6023401f80b89ce720cc40a4e7187220e5c17a4e6f856e0ad40134da59b4a18ba736c5c107ea0f8a735c6d30ee139a600a80649ccf00fc23c83c29ccb185420a4e63885200ac02d8da50c5920ce40d88328a6701041e3452f8a66102c2974e61881a104c2964e078d6e0de470347338d6e1cca72fc6e70e19397615880ad06220b2272dc0ef035539662b0850a9caf0b7c16d817c9cab155c28547f98ff2101a729c7dd0ff939461b9839c9c4b1154283485d9c4a2172727c8591059393616f82db02e9392e42f885c9c9313340b180fa9c8f06741d047dd90b21f72722c7e71055390e07d8e419b4e1df271fc7870fa21f923e2c85f0f8931f663e8cdd00e2304271ecb251c7701c45a04e39995201c46b14e37840a173a71ac2eb01e938ce2c586829c631ad42fb86d69c071ad47014e2f88c21a0a716c0ef016d38ae1be865a900f1ab43458da10d8a389440347bf826e30a23bdc77b0f7d38a635b86e10e5d201642d88049c4f0ac418686a50591389642f88489c370c243568e1a907f386410e47b7907e1eda711c7d5109b213c4264e218d421c3a70fc0e31c3b1de442942cb85620b2a70dc21d0d8a38663db883f10a1385e158830d05911eee3dd884a9bfb01ec6fe4e1586fe05d20bcc46f017d05de0bb82eb02f11f5e3bd87d69c2701c45af4799909e1e62708c09901bd383e35a869b1c120b7436b4e0d8d6a1a7c18986d69c1737bc3cb4e098ad6173a3ddc85b0f75381e37687329c0b1e6442787d49c071a6436b4e018cf60bd23cdc307043a038c3db883f0f3537fe37086829bfb01c459d42818d6e0df439987350cf60a0417a4dfb975e2eb41f58baa8f3b1b8438747798ef21e726fcc2b30d6e1bb434142c785620b1a6fbc071164537d65968df380e22d226f8cb2900de2eba6f7c85f100d37b637087309bd701c45a14de996522c941f58b269bcf18546f14de58ac203bc0a481aa9bc706d41224de18fc21e4e41d87928e2b135408542c585620b12388c7150cd61c424fbc6a10e2627d633b85ac8f831a8c38945b587160b5c3e087d28b5f1ae410485730b990e8e2d7866d0b690e861d182db074127ce4fb89f30e8227d26efc2db05d208ca6eec14908f214226edc08d021537660a58dd78076017a6eac75d06e61cca6e9c1471ba102be0578dd1806e017a1cac395071e0bd26e7c48d07c13736139803900c1372e41787df908e1f7a6e4c2e90739121e35984869b8f00dc0a6805e9b8b00ec1e243e387560f8a6e1c03b00c108de1368060846308c416e82369b8308342b585cc9b7f0c6c6ce4dbd84fe196a6ddc4210af618b26dcc30d073d36de27a8db58f0636ce41d88129b630e942108583006a0ee26d7c035074a0ee40e78dad8fc61ec640d87b09b57135c3414da989b610523f3c8570fcd1f0642f87c09b3f0dfc3708d9e8f13215c3c44da790ae1e826d2c83310361e123d7c8470f5d368e2be862c903f208440f4da18896120a6cfc6b70a4a1d543994d9d8d72081417a4d9b86f21bb41954d998d6e194c6cbc20d0ba5365654c85db1405364e2ec8a789b23125406884c09b1f08ac11182f49b1b012c1f34d8b8ad216ea35fc6ad0d7d) (q (ReplayFast.packedGroup 6 0x3afe2208ebe9edf107c22c8f9310263dba814c2ff0d813c0e2bd8f02a04f133c2469023082a40962b883e6a047123480c85cd07cd408621083b6a03f1fdc406501d8a16142435186e30d05406e1fb88588c9f133c246855307ce193c295501987560fdc3594fed810a3fb280bc6ed06f21cc280ac377021d3e4e0198f92a02709c4030501189be1374807c5910b461a0a806cdb3080d402e1318060a01311ac803c3f3078540160a28dd6a00700ec11b50018b063fe27ffc5bd1f453ff62a985069ff71e1c02d4ff98c1218b27fbc4390ee93fd618882c89f873f0c02d4f6f8a7a3dba7f9c143011a043a249c49308a53fc61e183c50b1a118a7f7c1d7004d3fb60ae84cd01f53fae2af85069c87010426f84dd0b520f22078c4351c8503a607880e905e93fa601e82c69fa70eac7e94d8b8286362a7f3c04d05e93f9630a82650c753f8e24484529cfb06d473e4fe18e1211ec2864fdf837615d27eec3750511216622088589fb716646e24fd98b821802139c2731faf00e40324fd584d6018a7e9c60f1e211716138806287cb17141f24fd18f221e92423c163108d3f3e13d82449f9b02dc35580b89f9711bc05d4fc98ac6142a7e3c30f058d3f162dc8a26879f10d42dc83ce9f8738fc1924fc18c263efe30886829f7b02dc05c86ab058d3eee35482ca9f73021408d88249f6f06ec2d84fb58e0e18f27d9c3a908293ec626f8329021d3ebe3078da09f5b00840f740c18b4e366a05dc0c1002a02ea7d5c4d309aa3baa7d4c61504ca09127d3c0f303553e762d285931f393e9626e86829f4718e4748c7090e023bd474886829f4309bc113803d03de008405c4f9f8b2e162c7cecef50a1614243808e2e9eaf18541328f569f3709ac0304f93883e3e4a7ccc44f09b21a0a7cbc7070c713e562c083249f2711641db4f9184e2370a7c7c6cf0aca1dc27c6c0410b4e0f227c5c7710ede3e2637087369f0f0de437687369c67165c7194f858ad617327c1c40d0c753e0623983c89eff3d341244f7d9dd61b9c31e4f7b8f4e101a7bcc5770c753dde307863a9eeb13343fc87ab01f53dce309861108c7118c23886829ee3131c07f4f6f898a13ca7b6c7e70fb53dae2cd863a9ed31b9c1c683991dd604fc3874f67835a09227b2c3751dd53d8e08284dd09be09247b0c1bb0d053d7e2d1863f0d460f227aec6a30e1d3d6e14e82449eb3133c21f8e649eaf166431d4f3f9e7e3d3a7aac03904da01727a9c7250a553d460778ef38aca3bca7a7c085023e03ea7a6c6ef06553d2e17a8f4981a603540134f478296018a7a2c03700b93d0e21286f50c653d061318f3b002e0172311c459006610943d28da70fbe203478b862309ed3cfe3d08f169e7b19f42d94f3b84c63be279cc5c107bd36a62218da89e6f3bac7594f35891a0f7a799c32304911dde1228247035a0c8c3bb87a501fd3cc60d6832304953cbe131805c9e5b098c6e14f2b84fe0aa26c8c1b71b213ca62b284be9e4f04ec6ed4f258366009a791c4c701f93c861cc82a89e3f04d4015805a9e3b00fc1e44f1b8276362a2d4c5950b521a0a421c4db10853c5e22c83b89d631a6c2f5856b0b59072e00681ca9d2700f478b4e7d84c207ba73cc83d0c9139b66d384c701f6003c3ba4e63898e392604280fe9c8716e41e947ed907a1fb26e7c03f08f20f226d0c4410b82196a076c0e701da0bd26c9c44107c136462c785bd0ae9362e04680b890c7134426985950d05217e2e1821090b7186c7438e7d048d192e30482790c9521662e083e290af0144731484f8d763642423c02b1c85211630c8e929087110c73c484188863ac2412c0551c911ace21f8dce8b771ac46c543bd8d6216ea1dbc3a5076d0eee1d283ba87730e941de43b5874a0ed2192c3a507710abe157832489071acc24146c38d663682356c6ad0d851b1e35686c68d831ab436046c58d5a1b12242c6b309091c76357871c8e371abc38d43d5874e0f52080c055020103fe02a80fe81fb015407e43cf874e0f3a1e9c3a707a520862eb8d9281f7015407d42bd855a0af2035c05300d50f461d383d080b7014402d47d9888239b23cfc7d90f3d1fd642787f48fa3213c41247cf8fa21f3a3d9c7d10f651eae3e887aa8f2b1f443ca47f190b21fc2008c8590021202e410880a906f216c420482390b6208a3d6c85f0f59206e40d88628f9b206c3e64777908e1dda3f5c8470fd51dd642b87748ee7215c3b9481990ae20da3fbc8571031199e42286668feb210c33344078fea101a3f9c7f3080d1fc63f884068fdf1fdc20347758fde101a008c77500211dde3bb80108ee71dcc0084f0388423c0a71bc6b91c6d37b635b8dec9c630c747184533875214ca707c5eb1c1d382635c8e089bab1adc6ea4dc18d7237021f3c3ab07cd0f7e1d583de9b1b0eac6c6472f8d6e1cba39bc6b70e6d1cc635b873088a70eb422946d78d6a1b5a1e1c3a907851cd635b8734812f0adc04b42c985620b222e7c6b90b9d365e35c8d968ba71ae42e945cb8d72172a2e6c6b90b99174635c85d087cb0eac1f243e187560f822bac3af0ae90f061d483c087930ea41e443c787520f1a1e2c3a90789125635d84949e270ea47894e678752399a6f3c2691bcd37161d48dc49c87014408d80851c86016a78cc2611bc53c5e17a80ed057e02da78ac22703dd3c4e02084770b52) (ReplayFast.packedGroup 6 0x15dc2cb8265189e31046218c4917fe311c6088c230066105c1f88163010a0c943d080fa989f313c6468c9b193e325c016841d07e23f0a627c07119ba355468390f91a9930066278077180136361928dad03a132de2c58ef499431aec35a84bc89f713ec06a827f01a6052c61fd0a50d3b37dc6f84661954642940378ab88ca70ad40dd8ef481ab035487444fb89aa134c06981e7865642740d440d58826102c35c86b70cc1034e26a81a31e9a034c06a84cf09aa068c72b84130492091c0da81b903cd0efe12f90ee847b08f46258c0900ee319211ec23d1ab201c4650423d80fa01bc65b423984a6096469f41db849e30fa069c4d503463d340ed80d30e0a08e20edc4cf09aa068c06a8f4d1cae005c0ed8e87050a079e13f822c81ab068c26a84cf081e079c1df80d506ee08f47a4817c81ab0efc0f381a301a61c1427d850e81a71354267840f149e05f417980d501a642bc87444fb8346079c1df84fb047306ac26a84cf081e0e441cc805f02fa0bcc06a80d3004e06d411c827521d21a7482c43bf8346135426784131e9a092412382b503760a1c0be82f30775079e26a81a30826005c7bf81e7077e068c26784d5002e440c0be82f305ce104c7a68e870ca63f7c1ddcef50e0a11b428741e7877e068c26784d5002e440c0be80d705e60b9c0148e5702b2104c205857703ce1a7477a8d8d0ad644042c6858b0cb609dc13f82c704ea00dc0d5875721d6143c301845507d243cc1dd8bbf220b2d0403b8baaa1e71f6c3c49105220e10c403b90f300d5441e59c8b37167a0aec08e8990a20b1f6c3c48b4521fe2f32880c4cf0346135400b910302fa0bcc173869d1dea15ac20580d71b1a13442699101201e06ac87583fb097d44060f383a303560e646ec82748d3b1c14353850e877f068c26784d5002e440c0be80d705e60b9c1df84130816197413f869d09f6440234ec4130816195c28787670d3a3bd42de8bb5169601dc5ef510386f60ddc74350e188da3bd21dfc1a3077e143c38290e1220312f43b081aa949f0bb41bd90e8877f06ac23684fb0346134c26a84cf0826103c1c88399213a43840be82e705e603540698ef5037609240138a4f007601041df905904e9293e20584cf09aa0e440be82f305ce3bd46c6839709f611bc1648a4ea1ff011c21b806a9b1b171c6c64a4f89aa134c84e85d507f6293c8738bbf21fb0fb45e650e787e20fbc5de4a4f9482293c4ca83391345293e1a78337149d37de03b8df6994b01bc65250b3806642ca2f3c5e721cd40a63469028a1f7177c4e250f98846211a87bc413081643d635c86b70cad43ce0238baca1e3104c0328017049143be12d8c38a1db012c1f150eb8826102c3ad865694b32a5c52c8339148d43a67438eb3056a3bd2823c03d017602e415890468bcf43a450185e7152943a62f485e313fd439e4fc8a750bca29e2872c01500260362871c49507b21302870c6bb09aa133c06b817d1e9a0b8c1bd8eb31de9437e304842f0ee943762bb83c6a1b71c9432e50d98246131c07d43d3808e0f4a86bc32706521cc286ac6e70655434e6d984f8a1a31c6428f50cf802a017a866c31b046536962148da500b5432e09f8714a193011c1e850c789b605ac29650c582963f52861ce63014e0ce427b50c18df613da7a7c4c71e9d42fe30a8248a17b09ac6e150bb902613da3e7c7cf102d42e63d58816a16f1df402d50b5876e204c27950b3882e0eda858c021049108fe009801b09aa051420a810f047e0192857c239004d42b610685cca15717a470d4207804e39bc10382f4a1531b8c3728414a00f00fc80350a786d21c6a2ddc5d70b75429658c8b3f00fa2d12851c14b0a11428630d8f18a13f1a34362509d86da3baa84dc19d073d426636d871a8f5b1a2c06f8e1d0d590cae081832a82cb01c407181650f5a1e5a84bc60f0c79425637087329d33131474c5093899e424622184149e2b01040da85a11e29423e77a87010a0d413e020904e8fe70e9c3f9508d8a721122845c6e70491422613081b5082613542698de3049209f4775508786fe1cda842c545089141462af9050a1071bcc28350818c0e1bcc31e5063827a418a83fc50300c541f601c8e82a0f7142428784c30de641e63ba882b0c5d08de01c8236a0ef3984295837f0e611ef63db87bca02b40546ed50718ac241c283ac13f20e71354284507187321b3c3838770a0df104c284506d806e0534032506b88c211b47e0506989b605046ed506789aa043a832c0f301d60bd2831c16b03453d4e2218f52a0c3101c82fcdb309e1417609d816b1bb53e862cd8fa0a0b71ad42ff4fbf8c8218ec3718fbea0b3104c31c5057873206aa308c5070c26184423b84670d0541561cc82aaa0a71dd43fd47b38f6620d23f9c0f10c121fca828c7070a0d413e2d38f069ee7169c13783c91ee618ea826c4490fd61ffa7bac0851ee93afe1d58ebe9e070e94781504b89b605ea6d4c61b1b514126307865ca0571aa4815504781160bd273cce790fdd411601b8f2ea0871bcc31f50418dce3baa800c251200140fe23983f9078540063049035200140f601b8060a07715ac341503989b2187c20a503789b2135c807503590661fba819c4d9082940c601a858307711fce3f587f2a05f12441f0502d806e050402f4e95899e053474a502b83ca0b1a803c473200d))) (q (q (ReplayFast.packedGroup 6 0x3eda8b6c5b922d71c6454d51698d4216c27f8c5770de619027f3c25f1fcd3d8e1fc8ff09e7f104c7b14e6d80663cfa1dfc0551cd90d1e1a383be908f133442340ff823603fa86fc41b21bd1eb618587aca2cf10bc8425023887e408a327c43f0c9d188e2028622a193046486440cb8ac6032a84dc30d21353dae1378f6a9e2f00cc78b514186e245021e9c43707a5449e1b39126982318746084f1584c23c5281fc03f207d40c62109030a13f0bfc84f4fe389ae3f8a78fc4271e3d210e0b588429cc7047c7314f0188423c041924ee38c2a3b8a8b2c03b07853f7e30e8fde9b231a9472e46178c2e3642718c69b1c61458e206863c87db135450440f187da03c28b0c0cd02f53d661d58f58a2bf135409f850aa2bb185431e451d898a14728adc6a90b55456613f82a68d670eac3594e2b9c56195a8abc169071a069a8aac5570a113a260a18e889ffb133c7fe4f6f82563dba8a9c59b03dd454621f8414a29f02ac0134fed8c2a18ea76cc48d07ee25c2754c3ad1d510536836814d006e023426a8ed901721434352831104ce0b1a08ac1151fd9453630d82469b7b186c6de4f81807e3e0282ec4db20b9452e2cc8e34a293135409f8e96a28f131427b4f4d8c2a0912083c1071e99451624684ba9fef13147fb514387de03c28a0c19512dd197e21f84430b95196632f840d0cb13b1e29c90df101a3b1a89fc08d02113c961d5804d1e491956247852c8ca3194432a8414a14309fc8504ff58a2a0392059c6ab01663fd289ec6890bca44ee18486c0a273190c38d513788de0b22892c367224944d606b817ca26712bc05b512b8d1a44aa898c30d225f1a941634c958d1a3252896c37d0e6944ae7118c949c0b381406e51298aae0692893c6df0e39449636f85170e39448e1b8839ea2430c4c164511f86261a7c163511d8d5602d470b511b86321d6c7285119828a0192044c089018a03ea88bc4910b920bd288ac6831d760ebc8495113807244461338060a15f0e14857510f86220b1279ac43f1e6944362468c48a2170c9c1215109808e03c2883c42f0a8a440e37c908522033b2c27a50f98822009a879c25900b5414e8298448a1e3036c0d24ed380263b4a877c01d0b5e0f8a875c5cb0ba219dc7598ec505d2136c77550e98ad6172a864c4c702b603f2857c6f906ad429600380fa812302440b3810aa0b30c3c1624fe98b4a164c3414fe78df618246d24f7f885e105c7c98e5321093df603a8b4c9dc709a47714f3984c6185403080171e530914124827d1ef93c46098853d1d8f131421281f49c83108c01783b69c6b0fe423583c09be31bcc3144dad836a090a661c3b7102613c2332c7e3106618a222fc59b0c8111761d583f30d650b4622f866508b9039606486c281bb039416880dc992b0bfc35643e5809a0f92649c6cf1e51323e0258fe6991b02ec046869f06263fa405c4c7d86fe0442625c14520e53126267843f0a5530e601d83c8909f213c25c4bff8042005c05e4a4f842e28de70c86c494333b1c13a4a0b8bca386a504c3ab1e2125c62208f3892df0c5c1cf485b862e38d41cf47bb8f760af23b5c561035519d621b90c88cc3021441246538d161ab2319c5010d461c2a315c62b191e324c2bd8c948c5718ac2c08583198518ae655857d195113f62d484ad80820f221a3c34706960cec51b40d581aa0efc4b6832d12e10efe06a8331066e282a18fc26f212d05e615882b702f103fe042802b01fe390402d40d592de28241a18a1881a708e462540cf9446111c51040cb8196035406984130816033c1cb875721ee19740758c48819f034c0658705019e13fc0d340cf89aa133c7a68a4f019a05f2065c0cf01aa0c7c06984d309aa0efc33084fd0c56032c755876b21e209ac319805f002e3a1c142822d0ca603ac2568e710cea1adc2d98ec10bce2b1a329c46d0cc118ce18f8770819718ac330831f019e035406984d309aa1dac3b883910c66425c1348c3921ee1a9c8748653050a312406580ed008518ce069831f077e1354269876b0ee2035442d828521ee03ac738462b81e6034a067c46b0cc213fc6eb8bfe8197103c06780cb004d0ffe31583ff0c652ffe06a870518fa1c1c26884d309aa104c2058bff0792323487b85a898fb104c60890f71de92ffe382870709a61354209840b002e01045ff86b91b5a31f48744dad84fe0a1c13a8eeb049132362d681bb0ad62ffe32b865b19fe2ffa330c31f01a6143c0cd877081ab19c415980d504fe2aac55f807715710c7e35a86c901a60c7c26a8413081603ac3308ef518923acc63eccff0cb9313e8738bbe98930a1414382f48cc31b2415980d3095e133c07584d505c603540be827f0cc2143c3b081a6988f08544ff466182961982608c58d182130e63839058982316f47ef4bff849209fc13a476b99fe42743b543bf87321dc2069c0d302960efc27dc4fb05162ca403b90a4942710842bd83f1064913ee145806f21490efe26a84d301a6079c209814b09fe284c27d824d048e09fc84b83bf0479284e069814b2112304227dc4fb09aa134c0698149029613fc08984d1099e2ffc509839918471b243b84a1398fa284c6118c3900e20aec6464c39857630e2611c2bb1a7930468528df7175d284e13a8a1303521b246084a13872e0b145094c1183221dc25ffc6710cd2130c82c900f212e) (ReplayFast.packedGroup 6 0x1f943c38b9f04ba016c08983990356396c5ed813501de2d7a72dc02f0846351c19287e50f0e2e7c12e805b073204cc88b4dbb8af6159401784231b7620bc41a8e5b0fbe1e1c9158bdaa47318ac75c839917be48e45ed91ed04be492e2b2857b1b76396e0178423105e20d43ef87871e2e016c72d8b5ea473097c2b2857b073200bc21190a117c618246dd882f106a1f7c3c3922b8772016c22a81131bca143c9158b5ea22f37945af476d88821dc43b686d30e4e323c1f0911707c548ae3798631245620d2919d23f064947b630490a117c5456664786b29cb7044c72d462b80e218aa780c44108da118475d865d0cb61c7c2e386828c573ae48f6862b1e02299e12e8b3c8c573ae48f6839922b2455c01784230c420ec431583250fc61ec441983a3167a492c1098a6707fe0d140e851ed9d72428412f8f00a2af0fc45a54f01805e2d2c2bd83f11e022d3a75cd23322ae493c75c825d173d3ae62b2923923da0fa45f18609173e160c1cc8621005e108c1d88eb920621154367924d09821dc410980ef0de62d7c31882bb105e1ebc0e84eb98c122afc56083990fc61f9441987871d7218c28f6d239073200bc2118051074a2e7c5608abf17c6160c6d886090fb61f948f891ed0f0e3ae6379805b0eda044c0d58eb9034d47b62ae856317c62f748f68bdaa4730e6491c9159849a456291cc3990c420ec492883e915822afc2b286cf249a1dbc11187271b1e419425f80d703511b4622085c10da243b491c8d8ea4a300bc2118b9f15822afc6d887db0fca1f9c3c3805b0226486413f8bcd1e420f4c2db8dbd0cb20484205872716ee02446c7524f968a455e0389156a49b159436792410ee1455e8ab83eb07d248cc1cc8621005e108c02883b1074a2cf45a1858304ba159436787710de649041099219169e18243188da5105620bc86f87af0fbe07441dc809f09ce2cdc6f28b46a2af01c49269233005e108c5558aaf167a160c12e8db11e021f945a7878700b6044c09c8121168e2ce42b180cb0122455c6c7524da4660e64038924b805e2cf42c1825d1e023cac5a752499f4a0442923c6cf1f1549160ac90fe9fcf04e47f35243891a10fc2965241a46e1a84302523f8fca1e1c09c805aa0431f7c810523d8b3e1a940f6523b8d9e1812368c4410b82216430190ed009a1b4417a923985061c9c32c52378c0a180c2b585b2a46b160c31852338732089c13082aa9d730dfc0668eb91b1e09ec15452318d9e180a90cc4410b8236f2717c46d1c5d3bb637a8eec9dd31ca43b74eb384963acc77450b79ca6460a08dc11b243242da917c38102260682916c7e524571e1c914c13300b5489e2b2876ca44b1b3c2b2876ea34304fc8d050c188b2131486052238ac211bc28751fd8292143a0d2c0ef0ac2052428781a5226202ea190c6d506414606077846f23f910ce219918080f301e45c641b7875e06dc0135221856202f26a3c5830af6351a2e8c20d0ba1439624790e4a43f01ec5c3461f8c3e091290ec30d05e9486e36a84be9cdb131c73652198872460290bc147016d48563048f931b9646c2909c6d50c05484623a82c30179483e903920da1723d3a905ce7307fd48260a38eaaa40f131c22c811f09e51476240851ca40b0afc05d5203905a112283cc25500aa131c83c52018d761adc29751ff84aa1bec1ff51fd829202e28fdc6fb024a13d2846c42d211947e605982c90d4a143a8fbc36f073947d635a84bea3e744bc05d51f188420c948f7cdcb0c61408622a9020a3db18247fb51eb870a34b28f4c57703e5479e1918ee4a3cb182421a8774a3c7182421a87f0a3c3095483cc6fb20f1477e1b98734a3b311948ec51158dfe1c1488a51dd9f26116409590d3a1a61f8275ecebd0a0d476e2e483e6a3b3023c7f151d78d9e17fa8eac1590a3d474e0db85748c9f0eac32751d189123d4a8e7c7050a0d470e02a91c2a39b14e45c851cb891a0f9a8e4c5c107cd471e304862e9cef00e41338e768c9f193c84951c58a6e11228e1c4c721bd46a68d48448a3831f8c8dfc83307fd46f63048f7580aa3dd28ddc371073546e62c18f009c33386436051b79c32086a8dac7a50f2202828d9c0cd05e93c063048f00a363095461051af876613da8d6c7cb10620ffa83cc60920f146ae15c80a6829b11bc0a65001874a40028d4d0df0ff53b6e3928edaa34f051426a850ca34b182408a4f7b906618c208ac055099a3dec08a51a3811a050405c51a189aa0432870c55f21c1460602a9180a33f160c128862ca33b407420a4bd397a643f687e8bde97a70fc41f58bd2a1c3142c870850e9fe713547f94fef83d23fba8cdc1ed1c4e0aaa7d6c0151f59466615882b503e545de0ab917702a5465e6da805aa32b131c09184f4a327104c31e4cd5827204cc66a5191824204cc5a94bd7898e13145bd442b885e10ac5eb518f8a7215145fb518d872608ac155518b9f2638fc78f4d39973215145c74d359a7214fc69a4d378a72151469b51898a1e02ec38482c699af34c409a8cd6a30f1ae41f351858c72104c2835183885e11228c0c4cd0ee945fe15b82b3021d15062a0854b1b0545f60da8f649f4b137c7d24f6584923d94122517b82d23c947495179803200940f55177811a04428bac6a9058d45ce33586770b61416e35c905aa2e30a941538315046545be30a82491dc6)) (q (ReplayFast.packedGroup 6 0x3c4c02083c90aee16543148ef5210546162ac8f86a0d7157c383918520d618e26f8c5771be1459e20c9166905b106c8b3882d191918061fc8600a54f1b3c2fe52718e0e19028d6c1290576096c37b91ac9ff718547d94e259c4a029a41acffb106932362128c8ca35b46b493852a58612085a951c6a505954a8609090f3805a43ca522c2bb14894a7e1df880c9f6b10347da48c3917e070c461522d8afa48b294ec2bb014146e615d81ce95a700d48dc4ad195a62b4417a5169875e104431e91690c754a6e20b841f18bd4a4e08b8c3499ef04cc67b52578ac22a32665c1210272332a919d175225e1902916c25d0c12215a2a0c5470a8135de2a48d769c0319cc7004a7982220552047c469011e02e24fcca7914ee177c4fc4d17824204e468b504ba096043a8cdc46108a5442e2679242844b089411082f4a1fb09f4885508b811605f2044d08b0112495a845c0891695081e103820b05e902269458089084600bc845919b21fa2d7a8cdc423005e01c459b90fd9fca15dc9168324a1174a2c044824d2336422c12c90fca337093484582591679422e113859b2336117a67bc13919ed32168458f648113321492b8088a2ab01b45c94c85990a4a2c9498423005e45545ed8fe50aee48ca94cc6e124d71a64387519787ee45128c7d18f17ce14fc5f74c85811232148c4c07124d53216642928aa2ab01c4044c08916953e86267814922a902267d0808916892526211802f0f5b04e48cb9296811303bc0bf92932516462404c8423005e2d1c09c805b0efa1e043c18da70fbe36cc19283b70aee4a645a4905d1672099426386410de646542a2894916a2022436787ad14514a66262853925164a4c211802f0aee04e402d87831b6613d437982650c814a5e37c8e98a28b156c8a25189990a3e866fe8b44990b11bc0a480ef0ac237947d08393231105760ae8c84a52b104c2864cc1885e3302949d29324ae2d2c949d28b2526096494590fd167a4a4e01e82270b3639f2948c6f909f14a2e937928d25154a3e046813b016d4a360388be0a51749bc5a65289a3b21a0a868c43d099a058c8685287a4fe0a94155836f072a25ba0b9c17310814a16130827d05494a0e1b9865ca4430adc91052818d721ad4301527f85620ad40f5527d85720d6290ec2b1243949ee1918e8784fe3a1a93cc07b16753b5e13f8ed6a4ef12cc28752758b6e36f2938c6f7070e0d6a937d27124dd2e6603d8b98a4e701c45a852718c5637f2937c62b24db2d14935c06d17192f665f283eb17b1498e33582caa4b30acc15a824aa49f04e40908d0c9e07182478151578aca36ea749c13b1d25293e1848a4ea22f15dc1928dcb24b140862c191f09fb314fc2244e3f88463c7c71f8f169e5705ac9214f018b0618b272dc43b0ee9323637a91c68c573234850862a9a8f170480d844112e23f64301848b0b3e1b5475d91568c57396c3158be51cb63c046a3825f005e108c37b83ff106a1e1c02d8133027240845af8bdb07263792780ce5b0c562f9472d8f0104be3cac3c28833222d455e7158c8e9e57323472d825f005e108c02d8f2b04564082795cf2b07264086099813916be47cc5ed4f018b062e7a72dcf0100e2455c72d4f0180e2396c1f58c8d1d7348645a14c8d9d722f8c72d8eb904be0fa43158c8c9d73499c72d83eb1d72097c315802f08460e94038860900a22d0c5578aab249e471c6d2882b0226437c2618fe7024240845a38f011671493e37b8b509d73498c5f192630c56396c12f83e9191b00bc3048be5249e1bdc9258eb90ac236945af8b77022603bc2378c8ca4d31f843c980a8a4c7498c933c071169d498e72d862b04be0fa4017842300a20e9430492650b063fe4415882f106a437c3ef87872062016c03884550226139c0178b51168e1bdc75c90210ac2498c59c526580e22cf2931c0ef191b3234260526180e22d2a92fc16f0a5949762c78ac78b7e3f7a562cac7158a0bd2150c22104f60a8292dc149244549663048628a4af01c45ef5255898a13c2929c5830af62e8a91ed23d0e1948fe33283249cb7097c72d4cf9826604e467c51ed880a13c272dce5b23da494c038923f1bca0e4c8f9523f805e108c5cf8bdb247e36c28f9c0ef029211bc8f99222a4a701c45af8071005e108c099805b0f021f7c6d88b9e9d27023474951ed9cb642848f6802f00e2493e5ed8fe717c547b672d862b249e396c315862123da03bc01e814908de460491180bb00420b0c38686e30dce49461308248a3db00bc03891ed24962d7a927c07117c94936304924a9cb7396c533862b1cb62d4459e86f72473160c8e08db09cb7097c72d862b2471492e09986f71b4948e60178b510dee40848509238a04336940998b369fb30fdc7ec4e5b807a03bc72d90a1204248e63048b4ea0431bdc01784231d7218bc8108b38a2f7160c88bc6f707fd43f60388b9ea0433c6c810882e9e0302440a4803d09aa3c9c046917a9d731bdc0908da49cb718ac5a84dbb8d6a1adc3b7462b9d7218ac91c8e5b07d2159487e83ab0c420e645ef8abf173e2b0412e8dbb17c611043b68f0117b642a4925860704fe196c32e85c90e4e1d4c83287c1098136ee3048dba9e030fa45608abf0aca0e64220876d222e181c13f8f010cb619742e4922b8e4e1d4c83284c0a22f09746dd4e5b8aca00bc2118d47064a) (ReplayFast.packedGroup 6 0x3d544d889bb0ec6464c4d68add15aa2b6c5678ae302be1bec4ac4add95ba2be40368ae695bb2b74036897b15f92b76575897b84be1bec4bd49bb9eaa26c435b86bb0a3226b24d8c9b115aa04c456d49b1827204b457c49ad95f62b740368ae892a303bc98e494f85e20b0c1588ddb081e1bbc26e894f04061a0c0f2820f1fbd253e20784130406082c6f14519929e25444d685191375254628b85151361253e4a8894f0a26256a652c6e7213931166228077180530069908c0100fa3292990cc411a9a01c464b531d83364c741308eab187d4c7e7c38766a63b066c1b68311059219ac7558669243a42743548195263a30fa4d5c6fb026e11644d5531d844209ec7d68de30826042a98dc31101e94c661b6819502f5453e7f79174840702c48a741ff840607fa8d4c41b23514c5e3d38623080d0f9624686b3248605bc1f2531588de3e82989c42306494c4630a82691dc606d431d863d0b4a164c64286e71d521a0c26e8414a23309c488c930f802e3cea1f2c3e5191e486e832921aa61b381c32c47ef8fde414c3ba88330fb618a427483b4a61709fc8a6530983b21ac20ffc1ff004d1ba6374872ea60f080414445a9808206d478c82610c3e18742d484fd0d061aac0f94c498aa6133c24686b32486312470ac04b1c290746281871083931854123400383a2000c0e453058dde3d92981cba117d208545d853019eda36c223ec47d187127d633589f4a04319f433b84e09d1f10846d890210fc210147475021806a4082519c66b0cee16ca4f1ca3300d2278a97fd2ff13fe175c50052ff8bca177c54952fd8be238da92fc2e905b608b28cbc48d087e03bc2ad91d907ee40648cb8f35097e11d42df86d50d06323c26c925e9f67183c2218fb29e57156c26d8f2aa5df00ec977844320654bee30a917ca0670ea48198f62a26f1bec54546b1861e44ba189c313226d16d6358830103f616d297cc2b1061e0bd27c4c37d1f114bde3a18a0299af09ac66b520f883e483a1cbc565072d08d60208234a2d30ea48b442a184c20a82219c3a70865481e20f92069ff3106c7fc51c78836471a908c03d242101e603e8078a43f01f490f41a588de0692846c419211946ee0c891ba9a6f151c69b52b5956a2afa11fc01f047d39b620f8e6c8c9710f432550458aae411280ac08d2029400e6e69002931b1a5c4c6409589a20252160c22905814ac626e92b0a4a3107495a5027836a494222fc26f08bd3c5e20f8f1695eb2ad457a477780aa1dda763c4191d8d059606281648fe710fc8134435886a1fca80ec41320394bd624f85349e37135401f84791d1237740cb8f1aa14700fc07784731e35411626790a29f4f03bc01b8f1a946b051c82249e5946a01a44f24397872e3e9a8f2c3a723c9436e22190daa44f0e6491352f3864a204c27a52f18d9e0fe430152ef8c323d8a976c1471ea94bae1fb86d09e8b051c7a252e9827a375a973cc850c7d16663ec80130b314b9630490351ff14b8e22c84f8a5c3171409e8f38a5bf06d46424db7826a36dc78f47ed827243ca28dc7170a35192688487ed0b72182421a86488473097c11c52dd902640c2877d0ef04914b6e26a81430a113f263838fc8a5b345d431c52239bca05247e59131244546c62bb8c38a32b110c32d51518ad6118a88ac4db07564542865d1730c7140ee30a861d0b593d4e3048ebd884a46c269dc16b219515562aa84cf1ea61c9424491151d7933d622e80132011335e03080171ec931ee26b84d90826110c39290970c76195c381903a986b109c8ca4573841215cc2e74993833e25bc1d0836f0549263617e809d0579094e12982591a75262e8b1865c868f04840998c7a825f27344e487411369035606a8347025e262c197898c825f0d0419a8992824f049c66b8c34824f04bc636812719e904be095812f18314b5e38390969dfb051477e4f99a0ca05bc7cc9242a5ab0db437842b5856a0acc1308242a5a701c45554fcb829203bc7e54e2d806e051c716423585624b4c11a52bba5aa01f4564cac925762ae296acac9258a2a8a716c2b1056e38b2969c26f044e166c0f652d187ee4b4290bc2b1056e00dc90b52d18b82180a95fc60f212508d617282d9257e4b441378234a5a30ad415885a703e13a2e1fc8e8a8b3316641fa83c4a17f0ad415990bea59f0acc15892cd91ca4b2e19688f4a59318dc2d952c784ce0b9417182b50566090c124861b05114b1630a82b505664b0e1358248956b2aac03a8ab4a00719fc33882b5056209b401c900324fe16ac0f952c188e6459293fc26d007249fa8dcc03123713a1e15a82b31d0d4afe15a82b10b4e07ca7edc3f91fb549fe113927ea57b188433f8671056206f415d825b0b0616cc50752bb856a0acc13290bea57300dc809517f828a13548bf52b781720c4405f52b5884e108c6af52b3844e09bc2cd845f03da181438491209b370fd46cd4f0584ee3c122b8c5710b9936066be853d1b01366e2d08d9aa563122c04a42c18582167c0f64f8b872a3e2a241cdef090548fe2bb923ea55300f49544cb78b2e32da957c03f08e60fe41e352ad8dce1c3a7c0c5a71f014aae11385a124754aa61138e7ca537108c94d51f988aa312a8cdc46b07f245921dbd269076d025604a919aa16f0c448fc4f0780823c1a83bc40d0aa6122483b5083882e151c85b8f928b2b)))) (q (q (ReplayFast.packedGroup 6 0x13b41108d6918aa04d467444ed99ee31da110c62b18da26ac60c41e3825e2d9454a89c483670ac418880b3036e253433486a50d3e1aa41618a81144e03d41c6921d044a277c2998a9704f606cc7aa82a503c609bc0138221112a22242768914952f0c44083894d0cd20b0c07a838d243a082c52d4a959b1226ac6c24a818622277c85b8a7b833e03d24a6c311059203bc4a6422184423c9415289ad03ca0f1a513c2270c0a180c0f28a02929b25341888107058e289c2af896f06de296e1308dac944f02cc72e894d0622041c163906f204d280e57582a4940328049498c2a940304840968d0093f31ad435b8766938b25ec6b981e50c0925ee388897b1396268e37c86f71ad525ee3888d6d1aea25ec62c494d929a268a4cac9951a02049469849a38622268c4b79285058d268e4b7836f020e0c44163829f1b5925fe1d989a6929b0c4416381b705620e3c4a6822712fe08924a6c38f062206dc4a6928112ff0bc4562494d820e0c4416480ab1cba0f644d182c701620ac41ca8f25036e02cc7aa89c503ca0a6c299923b135a25fc4a6894f00d2301a4e2cf2503660a940f78aeb0416453c1d48889246226b24d1c311058e0e3c16480ab1cba041c0ff49958262045c68a41ff9eaa268a0dbc10701660c4415885d503fe06dc35a869f1c1a12dc25a82c91cba0e3c1cc83950ec2143c05582251eaa26544d1c997080126564d0889112ce224c2f089c492e7268c4ca833d12e5173650189f90bba17a450043db939243ec4b343d986e22b9a107c6b706e648720e9c195263506de51381d307b207fc18882a503aa07940f185e7159e06dc1078935040617341ed89df833603d22e6c19501e90f6e1ec81d3152a07fc51382a503ca26fc1888acf03aa078c2f381b7041e24d410182e90b9a389c08380b31d6a043425184d501ea12cc1cc8a7b1502277c5418a970a2a13ac3a38d82836f1ae40ff85d5056248741ca838d07b6216c05581b704060eac2e743db87b6013a513ca9503a6041c14d8aeb159e1aa472e8ae90bbe296c513833b13892ba64b389ef067627a254ac1d3152a2bac56786a91cba2ba2575c36f0d72083490e4ae9952a0a6c0838a2913920cec52e4a0393f22a642f08a02952b07fc0838a951b592b9e4cb817495c70dc41c6913f08012a561ec81ff03ca2a524acc3110336256256ac669104303bc16443d987b2074e14f8107053a07fc0e982428bc720842f18a768423084449e4a93986e319403a8c0887b30f642bb81ff062203d40588e7c8f7f2a4c3df8c0d024a305a3dfc11d0f7d2a4e0998cca8b9b07fc18881d503c62b3c35c921d041e224c2e6802687b3066c0ca838d0aee07fc0838311159e1ae490e820d0366083c15281e307b210242058893004e04342e6c2c90cde025a1ecc1ff0aee2b3c1c686b9243a0834152826f03c609340ca85e707d202cc256819b1eaa0e640cf85d5062203bc2e682c91c4e42dc337866b0cda1cc42e58f2507b2025c8638a930a3204bc6b78d871b0626ac67d4a9395262b549458add827204cc6724ad5905a31bc2bd8c50905b04dc60e8c15105a306a549ccf9183e31cc63c89ab18b117362e483fa83ff0c44163866903fe173490e4a7594ea2a4c2ee8a948bc7178c54c45cd86221754119837306220b1c336911f22ea175456785cf0b9a110476b41ff8622443c05580b1223e45d40838ad503fe224c56749c7938e176c4b44997a09604224bbc9c3132e0cf44bb48938412224a56ac02508222b5414e824a95ab2b3c10689bb882211f6012824a8423179445b410786220db4083910f22ea0b1c88f80ad0cd219ac90e909d0372246423e85d5137609ec56a8409003e103c2088ddb048a45040ca829f042205ec86d90ea95ab06e405580b1040607fc1078acfa5fe365454a49bba21e0c44077839a88fb0db4083910f06220b1c334921d0cd606e448c909d016211f44d8c39b1d3e30fa48cc31105620eac647820289db13bc27689188a532d2c0388b2e88fb0db41888107058e19a490e81b904f63ea48879131223e45d405980ef12de14a423e4893841e080a23ec0ef0cde224c23e92af12a1224e44983e9136226b65e98bc4912703bc449855f0a6e12cc4d689b1844648ea4d6cba317262fa45e28bf90262096c37d8e8e9127125425c83fb044617fc2e1931e8a530db4083910f01de25bc18882c70cd2487433581b904f63ea414581f7213a02b4898911f22ea02cc15884db0ab2376c29482230bfe4abc76d8dbf041e0fa41018411048a09341318893135a2ccc5908b3115a62c924d6d28b025a2e22294c559221e44c488f8311058e45d405987670a5212e407783fb08fa2546597894fa2aa2d2a44acc6d251635a2449c87f1116225444986911c35041e188836d12a20e6c0da8261020e380413d861e820f0db44a889ad129e05ec1b6895112de26c42ac810693630c441b6895107364c6c16189ad129e0ac490e827b26323c6430e9288820f0db44a889ad129e041c17881b5263642744d8861502f639fc88a8409009e080a4d8c0b306da25444d6894f020e26ec4d8896e93773c2c73f817a93631ad498d86b705861c4c3b349ad8622256605680f4929f2564188836d12a20e6c0da826104f64c6c30f894f21392566188836d12a20e6c4b7921d1c0219a484e82c91cba3a246ed826109b6) (q (ReplayFast.packedGroup 6 0x127c08682471ba112b64ab8069130d127e18882b101620bb473880f488033aac8874247815a0542086c0b106e2041c123841312b20432123c959048d0f6635f885d224d0e564db89b30bca2582123c14f020e02c41b8913f1cf6443a093c0b106e2053c1078097020e0c440898395033e0e843b28247227e042408682c9093e005400d840b0826135433686a9096619741f085d30bfa017c09385e314e9091e18880b3020e025c0a78395033e0e843b1824707b2044c7eb84ac87b30c440598107012e053c1ca819f07421d8c123855f07b2443c0898dd087b30c448158097072a067c1d0876503b212cc27642478226100494a83d9048e39ec13a43d99f2e40ac31e4395822602c41b8814f020e02cc188839507b244fc28c84010a1e41bc73d912e8a33044c6e883d889db179c302899487b30e5498d43bd877a311462f4395812e03bc089910f1d560e521e3c3c707b2321c276807719d513b6643811d00ee34321ecccdf023a34221e3c3c7190e01dc09b812519890f1e09b812519910e5608990b707290ef61de806f0266337a1dec13318fd0e561ca8bb1165601bc5a34395827204dc58d420b96f2048459542099762080e5a3807717b506de0928b7103672ddc03b8b3881630c4404b80b0829f025c188836f01630e6c56a921c815709ec0dc90f90495025e18880ab058e19a415880b1072a0e3c33581b3016645d478e9131223e025c25984a30ece053c0db873707f6074e026844123b506de0d9831101560b1c334866d01620e3c1588395029e44c488f809709661d9c39284a3036e02cc8ba8f1d03a624641fd41d3803a0fec21f83e6836f082448c85ca829f02c40558311058e19a41588395071e45d40d981071b1e475c57582091126104412540b1836602ac88f814f03a6025c8a084b3094603bc4b78373025e14642978bf6815702ac0d983bd037a053c0e981b70516041c05980b1078e06d410140ab820e02ac058c29d14b502ae0d980b11cfa06cc0778097094612cc05580b1029e074c0838311205613b41059287041e0f649008519158513b60838a5a878f21fc44583c70d162bac52781fb111d0f1e440887f06a2222a1dec14f03a6025c25b89c883af20a41de41b3829e074c0db828b020e0c44158910f0592389c0de86690d0a1a7c07a838d20ca08940fb81b303ae273c4bc833d1335075e527895f12d60cf44ae41b3837a0a2c14d89c912ce0f1c4c2414f8366066c056814f03ab08dc88741b38366256440241b3820e075405580ad0365075618880f506220b24354869f0cd619a488781d3012e0fa408380b30562067c1c6819503360e648d082251d6a043439985a10946390c1268519025e360c63a8cfb231635ba0e9c097036e041c18882b1022607540eb867309da14d488782c903a617d409386690d520e3411285a08a6b14d433944ed83aa044c276467383aa044c27681d7036e28040cf80ef022642dc3df4641825a048467e45f5896642da2d0d13f02123eb488744ed9eaa12b602e80b1221d075e3208113012e041c18884ad0d5245d42fa859b059216840eb82ed0ce61adc276882d0e261d9c8a0896f227e3d5444488950c56345a44ac1391615222617882ed15b60494568482d8622190425691750d520b240eb84ed05e202ac0898097016607fc7f783f7009d07fe207850883af0c4432084ad0d520b248ba858f03ae075408980b3056207fc77a82a506de487410582031d52142428686ff132507fe1888641095a1aa41649175015607540898107054a0dbc07781fe8c8307540898097020e02cc18882b1044e1ac488782c7096602c4334850f00ba2b8c6c744ad812e12b425b85fe895b280c0eac11303aa067c32084ad01de42da320cf5501de443a256c107036e025c1f4829b03aa0e340ca8399095a03bc3df44ad849a044c05991a1021a44fc75a840b082630a488788050cba079413784ad0c8220b409b8c0318e231ac639871913c920b660b882d183d19060448adc83ab044c320880503aa1002402cf551ba2443a0eac1d50226025c05992768c830c4407a85358226041c05581b283ab044c08383110d4a44bc713826f015607547f9810f09be1c4a0eac113062244bc7aa81d509da09bc0f28e270d4a0a7c0db80b305622804200905b0a1241bc20786e51dea1c342ba8893072913b62598096878f07e4527435183f24a94184868b146d0b4658c8221965201d458f41b3a27e06541ec4097836e041c059894d0d0a1a9434f86a9012e443c04c80ad0366138c7f9850f033e371c11089c91342269c4df89cb07660b44402884b0d7e1ce439d896f06e62732110c50f033e2804302829f04420d4419f8a1a844328ac19d8a5e8367025c88780ef0365078e6c7860483672534354869f01660ac408381b70d4a025c88780b1015a06cc0f1838f1b7e253c6e88b2e83c725bc0f1829f0c0a098c4b7837315c604bc5fd41e3878e190402e8ae312f625cc4bf897683672534354869f0cda19a408382b1033e06cc30285fd053a0a7c6c7822306e20dcc1c7849f0ace078c221843f0ba5078e29a8413048d06ce04b910f015a02c479781b7033e254204bc94d06220b0c53d894d0cd21a9434f86a905860ac4188810713be3d545138a81016614cc335866f036e03d41c68195073208940d98fad012e09bc75a873303c6) (ReplayFast.packedGroup 6 0x6435b8731029e42424deca0725ee1d1425889fa900b1aec372880492b325641e249b7860638141c545e993f617a454449b5884a45946e284550aee482c27b49b3964249bc5d249af9a5a04f46344605863618124d6c6e10d321d4c38645e58a0a3d7210dc30b01ba179404c821b037a0b124d5ccd5181e04dc61949a98dce1c4a4d3ce19043d1a2618386890bca1b12410c29d104126960c180691915266e31b8ef6933314143e04997885e46a21afc28f06be0e2a4cac19b1d35264e1b7829b0735262e16782d30716388c89e4989991e0f9a4c3ce1f0d89037e84f8e1d01bd2616186839c81cf039c04b420d8cae083432e49838b4e18ea4c0c5730b9e0ebc013497f8c1e195a331c54925211626383826f20d618f48c985a51f82118482845878b0e198c2c4497ba082092a4bcc6bb23e925ce4b98b768c0b080430248639b9e3774789886292ef134c854850c8a6b03bc239853492e701c459c496f813246424b4ca8915161d2453249678afa0ffa4b2cef52339258635d86b907bd15d67848e3488ef13442698f09078211dc2ba43e58ac2133c1f245758816104c77a85bf0aea00741f1495f85be0b6c0bd495d819a0dfc6ce4959a06e3eca4abc3cb0b7243a454c49558dfa1c0c75449538fc236cc3f18833026e1bec27b84050c51253e92f8ef085931a94164494d810a131c22c8f930fb61f846d387931b66430a48cd0a91d19225620f863d0c761bcc2bb92f291271a2450540ad815a443a447c4c508724182445cc49203210fc11f488988b20e94279880d10221dd43ef86071ef23c5a3f8c80f0fe2420427a4881898a1a2a3f7c3a508321fba43fcf99097d21761328fb51cc9149e228852709c120b6642863c8eb71d6c3984821862a0804116481f80f22c8a402c4511fd11fe602685c907c51f6620c8ecd08911b8e26284251e861bd429d86bfa0be20c2348c3e91df51a2e0298e5a8d0b387464a46818ea6425233fc5011eb919ce18c86d68cd30dec7a5460586f646ca295c4d90a5517d606380e2890b1a7c89040e1818e112c04e84851c1603822f1c6e91c5218f22d0c6fb238d154622a91b08a9b1854135907f0c7913be13685191579127e31c826f0b6109b61368ac8856f182421e87f883db089c0f6426d893e188428c8ab909de09b457f82b71c5a2bbc13192bc856f188427782b704db146455c867f0ce200e4136927f0b56466215bc49f15fe096c2c185190cfe19c431085b315ea13bc55c82e305ce2b9415b817515e6056c13189d489df127c2a692b4893f127c55a86210a322ae433f867b0ce2400c13185b31e8e1c4c15982b1156e160c52c42b7956a188433d867105c61a0417382b3056e45fc4cb8b150e26050437d8aef08fe13ba2a6c51915722c1c3158ad68a6b0fe47794519957214649698abe8a333cb455144ef88b229f2276c047228512b695d8abe893f2aac0388aa2889b1f6400983f512e218641e183c5089a3c22200c52718510f6632d8730878f27244b385e913410ef63788ea8872b0ea431e85b286a30dcc39942d181660b42139c0331e2e1164934420f934e26d427489ca832b183c4c5414f8dd636aa084c07d1669041e4d68bd3189d01e690f8079175d02ce6fe926c8163058c90740978622041c04b80b105d20e6c059820101de443c0ec8dac81670c4404b80b105d20e6c1ca8311012e02c4174839b06a20c4404b80b105d20e6c0cf814f073a1ce40ca817f020e083c059827314ae29844ec89f109d6043442488531bde207c7fa81090aa109ce0838a5d029e041c4f78311012e02c4174839b033e041c52a8107012e0c4405882e9073a0e6c0bf819509de275c39c810d1092214c6f7881f1fea15440838109888e29342518a528167053c19f8311012e02c4174839d0e720e6c0cf81f701662a3c4fe80ef06120c4488782c9037a1aa454285e5236e44f2059c14f041e025c18880b105d20e6c0778107012e0c4405882e9073606540cd819f0166143c1e384eb0212005402f83bc841f02cc53f814f020e02cc19f8a50829f0c4404b80b105d20e6c0cd80b3134e0c4404b80b105d20e6c0cd819f041e1bcc1ec8273073a1ce40ca817f029e26d420089c909d21afc429881f0aa2111c4aa89a10a2a128c4d744018de6053c39c817f09d2272435f8ec90a99083e1ec82730622025c05882e90736066c0ca819f073a041c05989cb0eae269c4e4899912aa26d44e6868b0a2e083a1ecc311012e02c41748351073509ce188809701620ba41cd827306a31a7c410427388020c4404b80b105d20e6c0cd8195033e02cc1398aeb06a20e560778e2686a30e5428783d906a2259a200c311012e02c4174839b0d5220821a8c5e51386260c4a989a509d201a41a843d99352273c4c384ad12d213a41a8c28d193909ce13989c7138109ce13989630bae2592139c5df0bca26f2058c097016230fa123cb1f00f2487c690420f8e820f620a7c68b0d22273a093ce4b224d02c64ac80b11b8e1002086c3090ca502c6058814f062244bc3528d9104e61c4c3718ea28163049c0a7820f012e02c41d0819b0166269c1d0819b033e0c44077910f059206f401c869f0d5201740ec8247131204344c0424786a204344e7896b138617941234351872a25844db8247851a0d42086c4e917de1d1c39e89d081630ac405882ed1ce2))) (q (q (ReplayFast.packedGroup 6 0x78401c863705a2415461f4059825e01641f48095007a00a42d3859b0de62fa45e28b6517f611640a780d517e103c602380f0829f107c262853b198504be09785a7029e2f2c2d38bbf01aa18dc2d3803900b20fa404a81e9007a1bcc178925107ae1ff41e38bc287af1bcc31b85a7007200f40f4809500b20fa4178880f17862f0437981391d310bc66098c5318a210b4262853f08324234521892712521ff440787f1013e13c20a7c0d500b20fa404a803d007200a4379857725360c943ef87ff029e0bc41ed83d7211a2cb21edd29b18c2317c60a84c50a76116466143d798d60f1e2168fd885e34a6c63a8c69183e12b4639414f80b20fa42bb8029012a00e494d83250fc236cc06a803d0de6053c8c78bdb05e204d422c84f7098a2f72178ccf30a7633b20a7c05907d215dc014809500724a6c19287e11b66035431b85a7007a00642cd86350de60bc4038814f168d0bc61fd83e917b604e444a84f90986131422c8415087e33b2097c059012a00642d3859b0d4204bc1fd83d721521c3a148c41f23b904be02c8095007a00e400985a70b360fec24d83e7081604bc3df8113002a025406a856703c200e431b8291021504be02c84b1012a03542b381e107b606744e040d580b2004c2d3859b0c6e42fc09783fb087e472a02cc03903c200f404a805901aa0bc41e38453003200542c985a70b361a84387867b21521b9c21f85232492041c3df815513410f1e2ae875f02ae0f1c096c9ab025a04c40948c1685e3118422780950072169c379857717ba2ca45df82f117b51186227846092af08347048656889f035402c803d0052169c31b857712ae113c29b86f31c76053e20c83f126261f846d9814f16c604d4971414f885a053c2f4c071166d113e4ab841901aa016429b803d007200a42d386f3165a2c6c59284c508b20fc466140d581aa016401e80390b4e166c3798577089e318c29b842719de358c09a845921a63c5a227c0950b3635e20a7c4c5084e014409a888880b3166c02c814f17bd0bc609a8459098a12820a7c05901ab00e42cd852880b300f401c80290b4e18d431b86f30c42053c95d89bd05e2035422790e7019e38f420c805916362cb4256c459098a14e4661405980b201c45a484c50a722252229c6b90d6a1732227c635141243dc25640d581aa18d4097844e85e326f40a781e10026169c2cd86370d42114c08383f10d662f0c29c8a230bd227ec178829305562eaa229c1e903c200e42c9859b0c6e1a8422990ad054a30fa229c5cd05e2114a4dec14f12af025401c86e59656197e0388b46895b18d44df8a090dca3fa20a7c14f012a2f6a0a7c14f08c300f45af444f8886195a0a7c095007a078401c80190026169c2cd86350c6e1a840a7847f089e1054256846108862f72230c4610d662f72230c6a121d211842e644ad8b4e053c2bb84c508aa1bcc09b8bbf0943107c85d8f1688c30bc43284453948228841a08a62829f00e400985a70b361bcc2bb814f08b23c5c3f08db314e2116420f81070d662ca45ee8135228d0f7600980150916114c20583e085e31d84339414f8b4e2efa097c6b90032164c2cd86350cbe105485484d71fd102562cd809505e20784250812f0b9a1ae4380803d007200642c986350c6e1a840a78ef5082a38bc7ce84c1097203441ee85cf05ba03d40cd8650825f166c25082f10e021c1c06a803d0072005c31a863716ca2fec25685e508c204bc0998adf15c23fa2250c1e10072166c31b86a10941201671c8c54895b2cbc5a58c8500da41d45c944a18e0e19cc32842f180721584168429183321942144c6b50971053e31084ac812b18dc31a859b0b4e42fc380870703c20054402840b1bce053c04a85010ac2126c2298fe905c20bb4178839f05560a2204ac6350b36169c402840b029e164c6f390ad012a00542bb86a10c6e00e401e90bf09420fa4380870701aa078400b802905223fa47178fe308a612042458957138a272465a8caf196226f465949c9977a4c4c03687db17162f445ae8da720ea3ee45ba49c5938a27243f487dd26262f0c5e5916d179127261e78675169d2716642907522aa327c0448ca892af2ccc597895718ba316c4dec71922d6281c2ef8a9c92af16e459a8a9b12ae1d04543429185c20bb4178828904920aac1cf8f69154e0a445788b1702660f6a148c29100b204ba402c6a10c6e18d42cd85a7003242fc0098593082a201477a918707f50a465148a2d0e82288a04acde7138a18d42cd85a7137a13540a7828b002a18dc01c90bf09421c0438380d503c20a2417882dd1fd20e7404a849b05222cd44e3c06f16a127162cd85a7137a18dc85f870105da3fa495883fa937b18dc31a80171909128638085930d421ad42558fe91dea12842294291937a27141488a6b14ca1d0453749c5945228743a68a22937b26f44f9414f94120fea06ac621095a053c37086b703d207842c986350c6e1a8406a8fe8829f1b842c986350d4218844e2872d0e4a12b40a749c583c200e431b89c71bda0dcc4e249c78eae27060f080390c6e19461558c3e81ab1b8435b803d007200543288e29210e3e1c383875724920352328c03d007200644e387070eae194206ac15501a919464e0865109ba055467f80d4938f1b840a78351138b0df44e0c2a3187d26fe009844107c211447e9414fa12a) (ReplayFast.packedGroup 6 0x12bc46e4521882200942c382450b0e23241d082bd07520a741b788b7073e0c3429088e5037e2e722c3c3a104c60b42290c22722f112a60128ef886fb1044204836f2505050e0a08143073e448c1b69176863f1494703431d8032008c05b84a9017d0af615e831d04c60c7a15ec31d063e0a6c14f809502120ea41be82bd127e1bdc62b8cab00e235921bec3a906fa315215ec411075e10241d582bd1272172c32e86e1135a1c34350821086fb0ea471c431f863a025420883af0752009400c83ab00c2232477c82450b960a7449c82bd1ae2097c62a431d87520e84600809502120ea400c8e8305ef1c44163c9a3127d0af62ed8351126a1a6c339421f926a189c49f4211842224d2072c3af07560b7418a85cf093d02564d386210752271c20880e50c72165c04a821f0d6a0c7c75483190822103c88d92d50739025620880e50c72165c2cd821f063e0eb415e82f7012a38cc176839c812b042446e83a1058e067c04a42f787522af215ec21f063e0b8416c8317061a3aa404ac10911ba103c00c80230742391c0cc810b016e017c04a82538f7e2242072c0e504260c7c1d48019057a148412988c8857b087c18f8411004a0af418c86bc857b0c7c10f85df01ca084c31b905b063a188420883af08120eac2ff837d0ba641241b791f7130a0b6417b83171d22239449a83a9075a070c34a8587104e208c3bd884b057a026433d891d0d4611fa33dc09d0d8a21e21bec0e5042618dc82d821f063e10441d783a90032102401183730dc226141ce837d05b20c5c7488f5d017a24d44728877123a070c4d54521804a00648a942cf9342042210fc521120d086610f82cf0431070646181bf038223822f8c9af12861d34497452182120c7c1d4838517550df601280190b3607c2072c31f0212269c4e789c901ca1ad44e88699075222dc2fd85f106fa3aa43708941122624e43a283cd12561274490437d870a2c0a072c9c9139e03944d3831d02120ebc1d589d70cf636641be85fd212a144449e83050e9a24ac6cf8521114624840648807094a247233dc9c90cf604224ebc9c9021219ec4e789a70c420ea41d686b70dc2271c71949c99392241a4e7c9c9134e042445b89cf13411cfe4a2873f128527461d483ab070a352a072c8b7134e10441d780250812496412580e50d6a17dc4e78fa30dce49aa072c9c9120e269c08480e50cf526fe3a1894081cb1044012824b1bce0c7408483af075a33fc7038df921ae14444df86b10d46239449e891d0e9a24ac84f8d9f0a42212445189211bde03924e7c4110bee18e24e4c31f0822009445b83150d7926fe20884090cb617bc31c49bd916e0c5448347478e8e240a4d7c7490e9624b24d3c31d07522f12366c411004a1af68fb839d06da092a2efc2dd1b910c762ea831d063e0ebc1d589391c6e173c16e82e9137a084435e839d120d0c7618e86cd1392177a117c1dd045d177e2ea85df063a1b341a885b7063e18841d48935127a241c18a89af138e269a4d7c10908220ea4204863d127e077439d9173045e2504174820107b1177e208840921ea177a4d3c637134e45a21a8c35112791b362ea89bd0632241a18ec5d50212273c35a8e0d135e26f418e86cd137e176c49a88b70c6e178449f89130e9612c449545db8bb622da4e7c6bd1393175c49e46bd8d7a24f218ec31d13791af61c085d50c4204241d483ad0d7a1d0c4d08935128218dc35b86e122d23fa44e3d2bb160d271635b86e11d5127061d483ab07f526ae04e8cd884a701841298c41049e30ea456c69b0b611fc61fd88ac863f0a2c27787f1063e09948b485df134f102498845df87560ebc2e583a9160a2c4458985b91271127e49e893906a3177c45b431f8fe2042420883a908120eac87a89c1063e2c3c4e28fe512ae269c24f88dd134219ac1a88373135527163f88409075e0eac16e85cf1b79127e20883af07523aa4370849f0c792706204841121ea0ebc1d483ab1c1a26bc4de82dd063a1b342e78ea9137e195c370849e937f0ebc1d483ad22f216c47df49bd8822380c36b869b0c7126be16c86710dad0c7e20492750fe20a2c2778409082243d408483af07520eac49c8e370b9e084416e82e9041a24d44d3831f11ba26848b98dd51357156c1cf49a788220ebc2048e910dc238823f8c1090822103c1d484090fe20b8417686b50d6e43d45898941127a1c643a08743161a24ac4838e8103320e7a4d0c93f127a1d2448348dd91ba24aa3f8c4110fe22536132863c9253103c011818f14f1237649f874712791fc614584ef082200941d6826504923f943738e328cf725043a1893c8c6b250439f893e8a47103c20492f50a61113e10285d28213113c0848be517322cd2227c01900c2098c22781091a5a2eec0398cba895b006480983a088c3237419c88ec889f113c084807f00ee2cea084c109177600648058b3524e62f92229c309134d0c868328320812b103c04a444f97760f5e00c900a821305fc1d480190756271c0848c691ace3a0c6e9805f1afa33cc4d78d1317b20bc2084c3a917960f5c0848dd316d50f5e4e38b350132113c00c8e8300be04f41eb444f87520eac5ec8bca87b7144424a43d796d62e0c5f782f1823a107c019894c83d31a842d541e1826643ca0a7c46b07e60f02097c16b1d6903562a29290812b1c0472c405980b2)) (q (ReplayFast.packedGroup 6 0x1db233dd2811a8d046e015811a8c831314763416580f6059231ac64f0fe518ce33c9076876f00cc1db4627883e42d22f8c02b2495177e21290c08b0f109490a452188424002254c0411ee511f69408eee879b109c6db43bd87e2420a1cec25f24990d262128eec867710848cf4319874e478a072c3af07564bf2055c0e112820c4c0558373073e0d2408480e10632250419d83e9062602ac04a8025061a039447286f7069a0ce446488f5202e3cec132839c81cb1754072439d81122a4a1a4c349063224f21a4c313015603844a0837302f21a1c489833b05160e7c1d783ab137a42ac0fc81fb11aa0d0e6cc893886770c4c05583a0838b06145aa41c1838222d445481c5114d0c661898319015603844a08373073d0b3e03082d0853707e40fd88d28503058c5b640ab82f2241c14080e1081e02ac253819d0a1a06740118019033e02e402f840f0332042c3df8485112e220c67f8339110902ae14080e101560b8c1b9836d058e23ec34f833911d502ae055828106320e72055c2cf01c225041c682810632006400f802305361d6c39a833b0156380219dc40f081205b432a429b882212a414d847d059f04240708941004a008c67f8e07202e09fc69d8fa90df21bdc5f5428182120b3c19d88dd0046103c0ce810b0502224467f833f11e90cee0cc88dc866f0764116431f86da2612070c1090e2e038414042c78822103c176836d0779038638b810906260c7c07084a705620b1a070c109063e129c48e80950756239424e84b1096a24844898877013e0bf470780e112710c7e49f873d125503861e680e0858f1ad4208840f0032008c25a869f1d521bc41b6909b058d0c4e4838179927e042418f8179094e0c4c04a82bd813e0af2189c109075e0eb434d86351bf20bde19988f4857b12c44894197919e0af444f417982120e044d040f9812a38c404fc9350766247204dc91d013e239204ac1090136025431a85de81bf19ec483409581f21a6406f82f70226025420783a90032008c38686e7021e017c0bc896f023a30920bcccc70242304a06fc0df01f20bdc0898019004605e206fc09501be1c4407c869f05ee044c20780190046121418980b9096a142206fc109013618d404d80df02122434485873d032e240a0bcd133017d026e06f809b066e242c07c82f70226025408483a90686268a04dc0f905ee044c04a840f0752006434c86e1138a1c2c15882e30d0205e42a98aed0a1212bc04d433786760cda04dc8e5013621da1a1c40f0a16129c286433b86920bda19bc2f7066e0d0c47443378212065c18fc93f0e9624aa0cbc0f905ee044c19d40f98bbe0bdc0cb831f0bbe0cdc2c380f90a420ac435289c481f30bdc0898019004603e431343378bbe04244df82f7032e0c7e19888f6832f0bdc08980df012a042400c8023063e0cdc2ef81970dce1cec31980bf0a420d0c47343378d2a20ea18fc0df02120ebc1d68df9063e0cdc2f889090e8e242a19bc2f70226025420786a30a121c4218fc2f7022633fc2078023021e0c7c08541978e7e1d243a1894681f3025439d82f701be042438882b10d4a27140118113081e043c00c877b121a23b43a089030a0202e448181131ba20ea407c8641185e045c61240f98752065c44e80f9066d1dee15886a5138a1d0c19888fa8c4f02fc23782f70226006401180bf0d46037c04a81090e160c7437086950c4e240a290c10907520eb43a687430a421a8c23f85011255148629082f70226042420783a90a121dec1c383430662334447588db0aae381a3bdc113081e008c3bd8d9f021633fc19888db013e23ba3bdc91f013e23aa39dc6a51cbd19ce1d783a922b50bde06f81090ce6268433985df05ee224408485030d8b24ac3a6893c8d7b0de412546958d2a24cc3a1892c8d2b1d343a289448ce719cc04a89ad11220bdc28185df021219ee4a08745125519ce49f8109012a0ea437b8bc68c4f1d0448645df81be241a2edc6a90b65161e08480df1341148604a8710867712d40118019094e0b1e05c8484857b06040348b3a81bf148406f8199033a008c207810b057a33fc163433792e63092163c023081e042c00c805f0752224445188f501f23094641833b00de01a44648d050536235215ec52101be025415e85610e210af629080df012a04241d482c7033a103c28684a7050324f44a0873b127d037e084833701be0a0417b82bd12562504282873d127d0bde04a810907520bda15ec521066e0644207840901be0a04298819b07520524242892b114621dc48e88e51282027428b8ce681bf148419b819b032205fc15e85d5012a042446e87110292141471388a310ee24f448e88e5018a0bfc04e80de85031024290833703220254084840f075226b414091df127e14b44d184990a0d0a06290911b051613bc04a89ad06320dcc19b819b03220af4084840f07520a0424c8507058d0a0635b840f004a007c20480230a5a036414082f51b1e217a19bc3370a4202540848019004624ac2ef80b7017e161c25786a30e1a1b842ed45df866e0264290817f057a175400c8023061a039c7de81a310ee06f41b8839d0516089c45b82190f721de406e45db92820d3e3a0893c866f103c1a780950e221424351870d0dce389c44888e5066e23d21a7c10911ba1214448893f069e23922c3c1090032008c05b80bf033e) (ReplayFast.packedGroup 6 0xd143bd85d506121fcc0e0832b015624fc2fd913b10a21edc10e836d06ca2124725810900fa1d7425982d385a607dc1d58917107611f21a2c4b311be0d1447e436d8ef617543f981c1065602ac49f85fb227621443db830910de17b43dc887486cb1dec3f981c1065602ac08487710ece0dcc43b80e50be230fa055c5d50e7202ac47489150d1a17b449d81fb1c350d3649f807d116e1fcc2fd877b127a02ac39c85d508a50cae07283a9075637ea11ecbad07d62eba0f8c02f1f85070603e80e5004a00640f88b9b082218e40728bb701ca104431c807d0382006450c832b04790706012801903e2104431c81c0866f01f407289c10b9a2ed210fc185175d070610f81c11a7d0cae45b81c311c90b8e2c18baa847b039449b88e10df60aec5d88dc716b108e65f0820d80ee2d320edc4110032007c2048023075608344c0865681a722dc14b890680fb01f449f80d303b6239419c81fd847623d2066ce370199076e069893f03af0d3446440d381a601f410080e5061e0cdc0eb41d9875e0ea42ed41d788220ebc10f81df0d520e52069c41101a618e431e81d7061e40aa0ebc07d0822034c31e893f03b208ec0fe40d383b607640eb893f00fa039400c830f03fa08ec03080d311820d1445f41fd904e11820edc07d040203940eb822c83b3075c410807c81a708e40ed80d283af10440eb81dd0c7a006403080e50479075e208863901ca0064888823c82f724f4066c9390bae24d203ec93f019a250406684090822197408181d902f601f4147863901c21ce407283a90db6235449c893503fa19142d585691a9e3574430857b03ad01f620880e1081219743b2894111aa039449c892b0c8a01f20ecc0cd01c21024208865d02061da40ec893f12821ce446a86db127207f432285ab10c220a449e85bb1269076649f80cd0ece03940ec82e3058e0db435488f5067223920ecc3150aca0e6a0bdc5f703b10336066802508221af2066c0e50822102449f80ab019a1d740bd865b040a0ebc1d585cf0be6061418a801911aa2d1403488a32376065e02f8c3e830b24ac223891282f705ec7c389ba82f724fc05580cd0e42039418a8411004a006412589b11dd501f600c807d1ab632e4039806f00d234ac633817b114501f61d48019088e06146518cad00fe01f459d8c0b00be3a0c09e8dd3197a32241788c80830b006403b807500d201c469188a3189a05ee0c8805e82070ebc1d5844e819b24fc072828f0ce61a3c0cb8b8701ca0ea437880ab0d6e0ebc1d6869b167e02ac39c8069113a05ec0bb80cd01ee0f644368759030a242444386870c66040c42488ed0f8a1b741b282ae832f0a3c339893f0156039435683ab0656065c1eb8c9900ea35421ebc3a907ae01d45d74197865600643608c9b00da065c62146c180ea2cfa195c3a900320eac68f8d1d1a42487c1f58c2d032f017c20883af004a10241d5824b0dda3e1c195865b032e08142f985ce8d5b0a3c35b80e507521bc41d783ad0d371c84341855918451a3e466828f0ce603943478b870302063444d852511a11a3e5c38189030221a48b0889a851f235414789068ce724fc0558411075e00941d686730ee21b246fc824a8ce7159405542ff85fe1eec64a40d7875a0eac06b84948c670c2c35645fb8d261a1c47345f18032265402f45ab8c8a429a1ecc3d90312062c48143d990da063443943d7992e0fac64d42f789d2080a070c0ab01c2251a115c3ab17a5076620883af075218cc34d81dd0be103961d580e50baa0ea43b64179820e244a072c7f9082210241158179043e0a7c14c83d7012a1ce449a893f120e235434781d90cb62114072893d05ee0c1436088550fae0d7c0c0818711460cac44841d98ff208ac0ec822302f2087c14f83d7012a0ebc1d585d3254e17ec3b4893f0bf61dc48c282f785ee241a1ebc22b02f2087c0ec87f9044e0a7c13182d10c562c842c189371f1e02aa0bcc7f9082200940bc829d853e3d6a0bcc29d03b208ac1eb85fd120e1b3c0bc43d787ae1fe40ec8411045618e42fd89a102121dc42b28b95166201ec5f0429d87ae1fe40ec80e5134204247c782d083b31044115863917f21fe414e822b127e24d413183a9100a0a7c483925303b2217a14ec22b082218e45fc821f843e2322115c7f908220ebc1d48409075608ac39c8179015603844858947053e0a741b9863d07b238dc2d5865b0cd61cc21ecc4110752102411385ef14660f62115c93f02121044115884b0c7a2324339834d869a2392115c93f02121fe400c822b107e0b44030829f2056241c42fc34511c9212e3fc83a90032077414f83a30c661dc4809856512a120fe1cc8f8e9077190c84c42d5860e0b540fc88d111ae062c4c347f9803224fc05587f90732402c1684827868a0ccc46d48238312031c3cd47f9927e02ac3bd82a9116e175439c828b075e0eac3f987691b32241c49e893906021a1c89d81fb107d1fce49f80ab0d9e1dea3f8c3a90756041c3f847b983f608723bdc3a907561db608383fb12251d6e24287708c670ebc1d488ac8be318f42d544d189a218ca2efc25f0be112a609b85de846b08d425442c786e60b1a18dc31b12b90e76015839c8e9700bc989474986e61d6a3a3c55322151cfe01b91a283a31d8c0e8470b88821fe2378c26d160502ae37980aa8d2b005c7cd46819b76))))) (q (q (q (ReplayFast.packedGroup 6 0x36ec16881a901de24a41bc8f8704fe36f4154820520c9030e03e8c3f051613bc4e286a50156042404b81270dc21f0400c8023017e069c06140e780fa30fc14584ef138a1a940558109024e1b843e087530032008c073812d017e030c03e86e106fe1cdc14584ef012e10240d5827f1b7a0c6c154412d81ae0b440c784bc81cf01f461f828b09de271435280ab0212049c37087c101ce0b4400c8023031e05ac20140e78032008c05f8891025a05ac3df40df812e241a055c09700fa037c05580e6824f025c03e8dbb12a9043e04b81fd051d043603e86a511c903d64728d91090a21dc04c89b6816b0d8c1ae88fa813702d404d40af86c6212442a8e4b0fae1c741c58297015d039604b80e501cf1b1448340e58e72025c03e86990f3a037a062c295119102f628880d70179030e0968890817b2404289890c815f039445d409d90aa1b1a04bc097003202740cb4097812e0e6400c809d00be0b4204bc097021202f4057834f125502be05e809705160254136807d01861a8c4e2809d081e0ebc1d6840900461ad425584990d0614ac373810f015e24840c2851317b902be00c809d00be22340c280ae817b0a2c04a826d00fa030c35189c5128102be594812116ed02ae34c89c4812f025404e809700fa10441d483ad123a1404351847f094a0c74489913104563dac388409d80fa027405780ab03a212b416840ab815624aa057c0ab00fa1d8c49540ab813a0b4404e807d012e02f404c8dc7205a030c0578ca5018a02ac4a040c590ee23d40c580dd171a2e3c3cb85450a72049a05ec07d017a030e04b891c81571d5c055409d80fa025c04e8dd3123a02f6351809a813b0674495819d0812064404b840f013a1c5c298891d017a04243a088a3127a145c255818517b902f61cc8c3e813b025c03e809d0562447435289c5123d027603e8191033605fc04b80bd0e721d5c3b088eb013a1a144a240bd80fa025c055c91d12821b842f2409d923e229443e86a30136031417e8e1081370ea41d6850508fd025e03e80ab012e026c15886a51c4e271404e8d91017a374c0c8840f081214c4495894110ee228c183851706d62cb40b28bdc817b026c03e913100324444168409d80fa026c71384550032008c02f80b901ce0b4204dc01908aa008c04e80bf012e07fc02f8891013624ac2758c1719d601c463f409d815601f400c80bd02861ce43ab876102a623944a0893d055a0bec04e86af021a21dc42a83170336055c030899311aa07e41b482d7018603d20abc09d10ee066c1684143821202f404b801911ca24ac0a18877031602745af8157033317a458d415796be2d542a28e8316c1050e18b819b028502f603e80ab08aa00640118099017a0c5c0cd8153028745041cf83730a46050a0a9c3af07521ce43b088e5127a1a5c17f81bd037e070c0ed893482870dcc1b782e9012e0ebc1d588d511460df44a0892b0306174c0e08d351349025e22a807d081e00640118763012e067428181d102ae12b40a987c30285025e22a807d0032008c0cc8e27042202e417580968333006402f8455004602fc0cf8019004602fc20781c50332042c2b08252838b006401180bf112221dc04d81c4833f01f43b1819f10b506fe47281bf1191055e03e8763033a140c0e884ad02ad08664c687bd0431084671387630032008c84d8db9033e02e20edc6a1259107661d783ad093e084435c81790d4237fa0bcc3af0756076c2e540ab815622dc39c8411004a0a740bc41c18c8a24e20bcc3150d9902ae05588b681cb039428b8898815704240bc81c1040a0c5400c80ab04590706084817900fa1d5c20880250032102432b81c107224c1c61f805f027a25ea0e0c10902f20064168806104ce253a0bcc01907320a7c16740e58a22144c06b88b081c30b8c5db40aba22230fa03ec0e106260704072807d0ee21b3c4e0821e80fb038418983a9075601f43b486cf096205e203ec1c101ca03841898565103e02ac81680990032157c03e8cff03b23e6c5db421b8d822e1a0ecc3130e722ec437d890b10f623e40c4835d136d02ae07083130ab2157c2b281c101ca0ea41958bab170e2ec45d98f6f16b101f60708313038202ac03e80e500320c440ec8565103e017c03080ad205639da0ecc313081e0ea41d587710d9e12dc2578107030a24447f58915121e13a46a941d783ca0762070c0ab061a070407283af075a075c070893f0656244c4e086cf0aca1d9c10d86a9205637e4464833d11e9086e03e80ab03ae039418680e1038222dc19589131382175439c893f07561b3c49e86872276214c3bc88510f6e15943b3839102fe0ebc49a85ff1b32235461f81f90be2086c43b40e19ca203820ebc0ab061a0704158807d01ca0ebc1d5839b05d20b1c1be86a90d3e174c2ff8336838301f445b893f00fa034c149828d119223541b7823b11ea070419f8890838324fc03e80d301ca02ac186839b081e44740ce891d0a0e0bdc49540ab815624fc472833903820a340eb88f5047623520e0c07d116d02ae03e88b70fe624f419581c10ef617543f983af07560c240558109127e17ec89d884910a2392c3db8345043a07e40fd836505361d741a182d4853707ec1a681c10ef61fcc03e82d30bda0a6c47181bf118a08ec19c88f286cb0ebc1d58769127217b46cc88ce868b0cac49f836506da) (q (ReplayFast.packedGroup 6 0x59620d8da2818f2cec063810c82af42ec1da40c79712105c1f580c71b8e08dc5aa8b850576054c5ca825b0b062b4c6d78b97035a3cea0a9c2712026018c00b81450c2a3ca2063cb8f07d6031c5ca812d046e2e120a1c2632079031e1f5841715660a2c1388dcd2026018c5c28029002e00dc0898b5508b23e4c15d87e30fb61f841db87b10f9a1e243f387931b660f4c33a80a701aa031c00686151f5209247f2863d04ee0c8c2bb86f321fe0d540e683610b6904b637d812784b648e2087c4c50fb1043659d8077170d04262bb8103844e39da07cd0e107761bfc7178508815b0b2c88f80ad08da130207ac45909e5039e12a86fb13690396982824881bf131429c84f481af3e6c5ca40d38c2a20b2068c4c50a72189a066c46b1871032609c81f4818b1bec20d862f07fa480a052c4c1014a12fa061c4431dad02f609d913e816b080414c822c815f08142f78e088153006442e40a58d4e3b7a000c0a900020292055c30f03be45d204fc5cd1b82179a04dc02b12de016a04bc2451bc63eda04ac6bb051101f67be8b94804b2eb45e680771685008e5ea83eb17c1007e8188dcb0675006604b890700fa027c04d893d0156175401280950212025c00c801f00460eac3a18941138a0b64172826d13020a2c06980c5045e05ea055c5d5075e0eac33886a1019a076204dc09f0baa009404a809b096208ac489409f804a042404b807d075e0ea448380af127a1d0c4a0809f0d42271427780d3018a0774964409f812e241c03e809b004a0424057893d0e8625046cf88a30dc202ac47282f9012a02d448e809f1226126c49080c9100e144470392ca816b009404d867f00f902be01280950136129c15e807d013612d443b8025094e247434c86b50156239404a8097075e0ea41d68e3101a622dc13682190d0606f40df8637146502ae01280950212026c04b807d07560ac435289c5120e25043a1893d094e12d424e84b110ee2484489809f01f2383c45b893903f6034c411402580fa026c3af802501861a9407280af01be02f4182873901a20d8c055838b016a035a072c5b7075e0ea42ea835102f6077c2d840ab8faa213406f80ab017902be06180df00fa025c05740d1813601f43aa89408187026c03e87551282037c06880c50186043a068c0d101ca239206bc0d711e9039606f8363017a0c1403e873911ea035c895838a81af061c0c0889121aa228a068c0df01870cb447240bd813601f43af893c804b026c03e875f127a037c04d807d0eaa1ce41d783ab060a24e44a0817906c6175405e88e52052212442888551c961edc3eb80c3004a0acc17288f50ba61b7c89c402580fa026c472875502f2175435c80df08220ebc1d684090d061a841a088c9065a23d4087823b0cba040c01240c381be01f437392ca817b01f404d875502f2175406f894106c61ae41828739012e0ebc1d683ab05621a9434186d90dce23d4363884910aa392c3eb871b016a190c6cb828e816b0e2c19881891122364443b4025804a006435c80df013601f43aa8739012e10441d783a908120eac32e82a901ce174c378818103ee255450c824b00be435444c88a10386085a057c0d326120312055c3050e721b1a04dc0df01360e1427780aa8137026c03e83af075a042438286ff259e1a0c04b8dbb0211026e04b807d0032030c02f806101a20ac43528d9101364c244e283d901ca042405e80f5135202d4057887d123e22ec1818297071626dc3ea8099109a12143298944815f02f406882b100fa1a944e280190186018402f80e5021203d44d480b503ae364404b83d9261202bc43988b311e2249414b810d1316224a057c07d0032030c030805f01a21a940728109017a03d438986d9056227144d480b503ae364404b83d92612026c06b8303024e02bc477891b115e1a2408640d790d6219c14b830107161f4c7259125224e2194288851301ae21c2093c07d0032030c030805f01a21a940728109017a03d438986d9056227144d480b51b22025c1ec9309060602bc329812d052e04344db812711ed04b6072810900fa034400c80c300c24c2445c86cf0fe1043618183ad07560a5c1c589b70faa1f4c04c87991c960b2424285f5224e0b7c1ed8922817b039403e80d105621a944e280190186017c6c8809707b20184984809b1206043443688ff115624344768307017a218442687990ca60374484812781321212068c09701a2241a05ec6df06ce1c5c892871d017a2272086c097120601f400c80c300c2017c208840f0752102437390d50476266c44e88cd120a060c0348b3b027a33fc48685311d463e6c28b8ca7197e160c64840d1925601f406887390e8a1d344a09299127903460c6807d021203d406886e10e26043496580190186018402f8411064633fc11d810f205a04f47518263199e0aec68c40e787160d7c1b188d881a3042407a80e701a103d6967812681cf01f437392cc81a3042404b8eac8187025c4838c3f01860a2c27780ab0212025c093807d1d5a1b9c47a8c3f01860a2c27780ab0212025c093807d1d5a1b9c495818d016a1dbc198832d01ea2242061c0e700fa30fc14584ef138a1a840558109024e1b843e0875301861c9439482d1081e1024296828b09de025c1d783ab0352128c06881851b7e172c0bd8bde8187030c2048c3f051613bc0558109012e) (ReplayFast.packedGroup 6 0x175403d8bbf01120fa44b886d1080228220cdcc3f0882099413f8dbd0b9245c203dc00d072a30fc03d844103360e3a03dc07b05b34994590407b987e0dcc03882d906e60e6c03d8b410882188495d83ac80f700b420e83f1039a1f7c3ff807b16760ebc5a483c706da2d421d7c02d083a07343f2878700f62cec220848d0ab6431c9508b3885b330fc1b9839b00e2110430790f50c424aec5a58faf0b32170414182d907d221648768c8f1b1e484a1b9c37316550b4e220897f05a60f9a1b9c373187d0ea680d804b07510eb630790f51dae09949858fe5068a33fa1d5c137252d0dce1cd8373165a183c31092bb16320eb459283ab08620ebc76c8b2e875f00d420c81cd0fbe1ffc842817916690eb6220860f21ea188495d845d07e6004c4ac439f898e04941af43738736188495d860f06e62c941cf83ab888243d41f483f1165e36842e08859050643b41d4cc8f1b1e1b54968439f85a22c641cf9219165d0e7e5928035086210640e687df0ffe42141b68b3486e70e6c29c85111632110431092bb05a20e7c1f4900706e62c6c1cc85650d020aec38182cb14850e7e218841906da2cd484287fd101e0bcc94b436d87320db21cdc00d072b37ac593438f871e0dca1c1c41f07050e3e13292d687171be44dc43839e2e204c07a437d88b212821bcc277064607221b9c2652616381c76b436d84fe099415341fb885a10c4657400d801a0b441b681fb06df075c5a241fb801a07ec168436d8796031c03f81fb043507c612c81f086d71ffc1e343039ca60f1a0e8c4590066189a006c1d1001a0f2c18143698c1e110c63d818083e3160421181f086bf1064881430784ee491429742f986463d9c3b94247824a2092006c24703f60032117c2f1166d00361238f57045e091c00685d5040e0b6658c80891681091e0e8800d045e043403f8b3e845f00345a2407980f2091c40f807f165107460e38c3e81a301fc063400d801a020e6e6805ba14230fa006c3cb001a01d406381c703a20034038805b1eae2c9202dc05b03a200341e58075018e01c40418b21006a105c1f58b1b045e2cac22c8f93026e1f846d980d5166a210c0688b2c845f2a9c17c405b80b6074600683cb00ea031c0e38df7001b00340e881fba61e404a0e8c1d103af2ebc0398b8c83a300340e3c26b04a6038e09e8062810f080c6a9400d85a2003434e8f57177d00360068b288107023409d80ef04ca3be48c680171f7900360e8929b02fe1a745ed8b9f04b200345af80ef00b6417409d8bdd12920c145f2405b879602ba006c259005e04e402d87831b661e043c8877d0fce1e143d885d501120fa41458047086e0f2c22c82bb1c7e029c16c8577001a020c04381c704261e6c183923b03f6038c5ec83d50f2e0b3c24141d185a2488c0e8914b177d07460cd869d03a22b6417c83cb03ad07462118b5f173e2b045ee8259108e0be45bb4195826e0e1437c8e990f9e0742057c27f04ca08bc9858cff1dae06540578f82854700b40158cda83af183c7f28e8704fe0d7c13285970b1602a484b930b03ae09fc057cca5015e0a8a1b3c125184d0d9694b87cf215d0d8e16586ab0e1214321b0c26b00be005c069428182be0a021afc40b21ee183c0cb865b196e3ffa1aec08d02763ef21aac16f10810d4622b845b106d0d3e28a8674869b38cc0ec4349a042138433785b0804f02340134345a02206021a1cfd11e9d0cf619e8bde867f07dc8f58d20867b2ebc10a8b9e85370a6c07e433b849e2cf2174c2e91c1238aa00cc14901de010423c808f0ac23284785801909f90cde09c8b6086630fe4955432d92e6048c105432b824625ca18ec6131c5d0c6e642850c862f1bfc7f5431588c61cac2954313883214e492a4311898e47ea187c119098e0d22186c7070ac6464c4fc86110c790c2623792db05250c162b2905683af09fc98581d726190c0e13f82651df24c2c1538573071a0e646de865908861bb439942ff8e421bf491342fd810a047405342fb81d605b487242f9851613bc2b0813f1f3e3f9217bcf6119090bce0898125026e2c7473a8b1a85db0e3c77442eb8732159492342e38cde213a16cc2bb0266000216bd0d902b214ba16ac0ef08de3bca169c4810a350b3e09c9296859304f47aa42c78f62000a15ec49519250ace2a285391776210c5d942b188aa029c6f090b2855b186c0c4429f8596279a14ec443032e186c072429b86464c2a14cc27f0c361dda14bc547018d0a560da80d285274c54147c1a51cae47ca144c26b0c2a1a54973425384d6185434a882c847704f4742422f84fe4c2c67f8658845742845a7421fa40a411a10cc0911d25085e4218b4884231bec8f68ebc840b110c102420787d62d02102c4d90c3206020ffc2f305da05d474041fda4c61cba0fcc495097507de1c18387177507d617982ed02ea48020eec25b0b41075e221818d03ad076e098866283b31854135863a83af110c87a8dab0301074612782bb0df20d6a0e6c3f11f29071612e8164803300644bb41c3803225920e0c019123106fe00c8f48837b0064334419f8032081a0cdc019257d065e00c8ea4832300646d4418f803239ba0c6c0192151062600c9092830f006481c4185803218d20c1c0191cc9060600c8414804f0064013417b9a6e34ca063c0c705a105e639280c2818f2e2c0868f2d018d))) (q (q (ReplayFast.packedGroup 6 0xe1c2a184770e3207f204bc38502661ce40068d2b0e32025c69083a1067e29bc39a8f870dd238a416d82811dc64b6204bc133070a34941d7800d1a561c6439c843904e241b42f1846119a618540ec863d0d42025c2cd8d1b05960d0204bc2710c2a18f438081d90d4241b404b916f04fa3eac77581451eaa27341b1845088731ce40068d2b0e320ebc618826515ee2bd4006846104b2346c7f69311089e169414a8593088a1c049588682875f003469587190e7201ec2b383af067e07f21d7cd27098a1ce42b3807b001a34ac21c8719075e09c42f1893104e2404c03180370226102466943af816630c21c2c3af00fe126c38c813308fa0ebc39c800d070a0a2c1d0848b14dd126e099800d172d1266281863c88fb0ebc099828b00f10ebe0998739001a11f424d807909320ebc0068bb8875f1c641d081f714de1cd47c386e91c52178c16d863920560eba24cc00d1a4609ac39c85e30931126e23e81330e72003424b82710bc6120c24cc53f0e321534546449782660b421d7c387075d11f60998739001a159c23e4493874207dc532448b84d6178a23ec53f0e7211f4241cb9700ea2d3a23ec719151a07f47c38e2914aa0ccc54544618bc628b222bc1351e3e36d407a43df80ee2d22099c1c702650c262bb8f1686071d1439e835a83fb2a348ef8a64826730fc0e38132833b1314204413382662ca4099819d06062cb40068739051613bc02c8b3324461c6429f87391636158415d8a8d03fa290a181c1330e720a2c2778059164104ce0ce8739051613bc02c830908ae0c0c5cf8bdd0baa022439c828b09de016423b871924460fa45af8259001a0aec09983df04ca178a1efc56104ca25f40568a1686070c245ee8739051613bc02c8309001a118423b825906061c641ef4477801a2f8a230c739051613bc02c8309173d115e1848bbe87bf09945164309833a37cc0068739051613bc02c853f06121c641ef856104ca288a1efc24d0bc6495a184c41d001a2e9c0068b4f0ac20c2412c8b69057604cc4238b81027e13541b1898e86830aec52443038dd21cbc71490ca839b0fc418181cc866b00b412c87ac833b0674594819d17ba2f6c0ce8bbf0e720a2c2778059066a2e7a0cec739231e0f7c5958b2d0e720a2c2778059001a0d048ef86f916661c645468a9f04ca06748988a2d139a11461a58a4886831ce414584ef00b2003459987190df2099432882a7225a29bc5168a9f06821ac452443df8e720a2c277805900e22cf45a08b49168e0cd612c894880b3373402c421994aa0cd4521405980b230fa057c48b07bd0166227845100b2052413781b50c2a379c13d827d2112321422b821880b3113c228826f036a18546f3827d21123fb46428059015e04fc7508091044a115e5608453954e01c455744519fca113c2d292ad1dc5113e30a82690c79105639a872f05b619ac36b44118ab247420fdc4e303f503d620f80f4865b015c196433782660cda14ac26905290a760c8829c813f175404f40c9884a0322207c3f711150eee20983ba859f109c1674311884a0c4218bc4d3062d073620b81cc81cb104c072409389ae024a204c41f1111100e01a8d8c87cb0fdc1f24401884a254a1f3c3f70cf5035620c80d4856f0fd423b42b580a60ada0dfc2b50b5105f60df817c8127024c24943d9872a2f321ebce0706ea1962140c385075d01ee03d83d707b235dc694415d85020574645402f806600bc58d43e188821c2c1edc961010501ee03d8d811a590f662a1853b1a4d0f5e2a58d370a7e34ba0bdc17b17c9020e647902f05e90036041800c87771bbc8be43af949628f419c8a6c82f705ec5fd438f807a02347928e92865f0d041978a3886cf0dfc1bd865c8437125c25283e083bf493c1b38c5e833749cc59a417b87e22f2a057c26f0b4a077c70b82aa80f715040bd400d815e00345e6807b071e01ec0cd92c504350a7e7af829e869309ac81e42d38b020e0a0cdc0af033601ec0e3836e833701ec14584ef088209c484b818d1eee3f4c169819b1b860d220cdc07b051613bc2e282711eee425c35084410c1e43d479f8fd2815f066c03d83bb001a2d0c1d79119015d0eee03d819b071f183c1f68fd309a6335a10dc21b071d0ed622a83f322c907ee2a38d388337188495d807b001a066c0fd82d316860ebe03b8bac83f707ec5e78b4317a21064029807700ea131429c8bad018e09c47c885c51ba62ef4089888916b90b4e30784430302081413890f505a50e3e7e984410c1e17041c7897f003a33fc961434d976204dc5ac421b9fa6137426f84410c1e43d41a6419b833601ec0e3810d843601fc08643ad826204dc5aa439b97560fc45da436982de1cb429742d386d20b4a1c7c4410b8225fc1f386eb0a4d0b4e31d8e212325019601b814100c9074609b81d0833701ec7e984410c424aec307827121ea18ec8c986a1031a1c3c1b485c500c2370c009819b00c200a40098dc30226188495d84410c1e43d41b4863b1fa6464c35086f309863e9409e856b05a60dce5a38075171d0b4e22083e307d2183c1b68373112a20345e187f7085a0b4a1b9c41909ea0db62a391cc833713841a484512391037e20c80de80f7066c03d800d1799066e61f836d00f6066c56b84410c1e170471590f507510db60cd8c3f051613bc220860f0b8238ac4bf90f50b32) (ReplayFast.packedGroup 6 0x1afc75e41fd84aa0aec10a857d03f90b562c18402818b106c06283fd080a440422442c782c63d3c85c80de857b10c42168c04851b10843328f168503186c2688ec284eb15ec30487ee84af1764326422d88223aea10cc4311981027664d81631a0d021e0438bb7013a02be086836e813b30fc0438281013a02bc6ec8bb0829b0fa44da40af975e14e4262841b167e375c6e98113027a2d6437d8b7109ea058c906409d8502021c5dd8c3f175e0274882822d175e13bc2b280af058a00e413a8b9a815f15941f48abb07362ec40a582d5029a2d645cd82570576096c2c1821324be000c3d7882f1ff20e5c1f08bb8813b0a040438bbb187e08b45d7910509de027418b812d051a2e6a04ec3a50a72138c5dd856507d20fc455d839b167e1b3c02980af17721904544809d069902be10c86cf0aca02bc2e0870b0bfa39c45198ef70d0108b611682bd00720b167418bb0857b08b45d78dfb220a0c5c146d20916b108b65d78dfb045a44145cd856504eb096c56982750de648e213acbb91762032c0a5850a845b44146fd812d173507a62be82bb058e1ea20d5c02b245103ce019811d010a284c3d0882481cf1bec09c8340810f039c04381e881cf021c0738bbe810f021c11c40b5958e1a0a043c0b5010e30fc079907d0219053636783f7035503ce11680b516a204340438c3f045a2cf42c185630296053459b839706760aec16280f3132204740d9425787ee1b3c3019241250216fc870414d829a0a4a116c077016907de2b1814924b611bc0778de50ec212f40d18391226902d611c80b506dd03e6304801e81e71354625850b08aa1bcc06ed1c1206102d65f28b45010e30fc0a58eab01ba371c1cb82c51e8e1b3c2b180e705022d7c5cf8ac1157e0aec07c866d0c3a03cc1fb8275246e02d451840f3987e052c2b18abf158203e4336867d1d562e7c2c18dc716be0aec1cb82c51e8e09342108bcd01e60fa46d884030fb60a343c487e714860d3c87f41ab81f2163c2df85fc831f0b9c172804f031d03ce5cf85830d9e158c079923723e6084c1168b5f05de0aec24a800303ee12e206ec08701ce30fc7418039062502760bf809901de252c06e830b0f3e0272043c239010e06ac0f4c0e7220906ae10181e9010e0a0461f8539021a099c12a86fb144606ac51541e98406021c0868087050214e4073807716a22cf42b282510b06288c5418a33069506ae2b28710810f039c5df808706de06ac5a240af8b82110430b83f704321b3c1f380af0e1617f4114859f057906ae0f481ab050230fc963843b00a6095c5f243178952204c7c942578df62b040da82670072131421083a504aa47845f18ea70c360a1c1428ee520ca0c8c18b8b5f0952095c09b88150aee1f3493e81f2862f185c2b28147043e11d42328df913523b020f4cc3f0356039c1338bdf0af607a20d5c281187e2f945cf86fb098a160c12b8b5f006e051c0778565072e06ac0d1835d1f7a0e448454313867a08c41d1925313fd07a612a86fb144a07a45154257826e0df20f4ceaf03d1072e2be81ca81cf039c106825684230fd4804846b07ba11ac2af8317012a15d2073cc3f04ae0c4c07380d19bb20342073cc3f04ae0a042168dd70226080c29c84c504220fa40734211883611243fe880f1c9e0842189c313021a095a189cc3f1bb20cd461f828104ae0c4c10183f5098a375c08980e68627401c1f98dc522ca15dc353845505960e1c37d91ff1ce60c4a1c3c231260627ac1c2cb6105762e821b1cb4b0afa2cf2108d1ff0aa208421a0d08d1d96037a12bcbe104ae0cd67738c3e84eb2f945a28279066a2f8a12bc34106de095c6ec8bdf04620cf413a847108e60b2c4f583850df628144fb8362870b350c15d8cea84eb0cf41188c3913ee3b54502425786820cf4118825704ea27a21b1cb9f0afa311a1a0cc3f1d1630fc14083f92582466c5cf8bdb16be094426286fb026e26d215ec56512c21a0c1a0808281e70b7c07982bc86c3118c779434b933644da1a0ce710e461dba12bc25104ae30f219fc45908023e4a19ac0cb14110a061408bb285b70fdc7a8428187be2f7210cc3f701d6124464941fda3fe1ecc00141f78f6211543f1903082bb032c0cb4133884e0cd2095c6f91515025e2d3917480f71ce454691df1c5210544b44079a4ce2cca032c739026601e40328497012e34a46aa838900f60e840958145133a371c0948cec825709ac14a8a1d049e351203dcd2900f6057204bc49700ca01e40998739012e07f41d081f7025605140a6899d025201fc670412b892e07f439c813300ca025c2a5812b092507f604b854b00ca04cc39c815d8ace124a095c61504d612641b04065892e054c03c81330e72003403d8567092e025c5ee82710e7204ac032838714ca057454586f917cd05765118e2704321b9c7108fe482574ae41388bc317ea249c5f3815d023204ac666415d885e2f5c2048b62812f04cc5c8807982661ce41c2809702ba01e41d0873903ee09ac39c800d0bc62f8c38c8a6e80f30574099807882bb07f404b8543070a04cc39c800d070e125c5f18719001a09c42f1906d02ba13540a28f551cd20d8c38a895f2246267c50f834b147d05760068ecf02ba05dc14085e312b6140c8ae428182ba05dc14091df13b50a060ae817713b907f604b838502661ce42b38739001a)) (q (ReplayFast.packedGroup 6 0x5e45a4404182f22cb2003c00d0c861064003807116722d342638040800f001c58e405186ce05f2003c00d16620c4440a827f214220cc00381c4800b0004277800505a201c402885450a72085c0cd4051801a01c45a682d10c8610640288b4920ba210c59b819b008210142ef4051801a01c45a6864308321314020c1390192205c3c3822b0789001659382d1000a151429c819b10862cb2002cb190862001413f800796320b440068b310df6138c05282f30e22278c4e581931515001659783ef2142106400684490ffa393c0e24001883213bc2158001000a01e402082d107b201c41d38b39169a470c3be80ab0a6e1514223853903362d240038b4b0a6a0cc459b8b3d04ba3c7a003c3a7098e014430484070f4e0c6441c87e90b7210d41e78647000e120438b82d681570e9c8e1880d0ff601c4168841901be30d45a586f30dea20fc0cd4041800a10ac16883d908a601c459c8f57169601042a2853903362d2417f823507322d2c2dc82651fca41548748ddf01563f145348eeb065d010609184c708320fbc06f87d90ffa11543bf8f8d25422cf2002c41916662a9c58c8b27163a014c26382d1000a2cc418c87e909da2cbc0208545088e14e40cd83d30cea2cb436785b709020fe417682230c0501061d391c3101a0c42002c2d1166610ac002854503360e645938b331eae099430a8fe5165e18f482a82a721d216e464280ab1f8a29a4120832e800b2c9c58c841901820eaa000c4ef00020b44002905d00f20f640388b37005601047f38b4c808341740388b37005604d4229816b083201043be87810efe1f9c3c887fd05520fbc8a180df22ce001c29b819b073206a411a80db253a2cf206fc3ef2305010682e8b370742078459e400189de00142158b3316322c9c168905d02d62c6c06f8b3103e614dc2a2819b0732069c0d4811301b6039c59886fb088e1824023805308322cbc27684350fd21394727878f0002071431482b9008206d413091e883e72cc420c80c1165e156c073d05d163605ac26d8f1501ce2c844178831026e1bec12d82bb00621e443e5835906b60c8c1c081111dba06a2073cf1503ba2c8206fc2d102d62c6420c8f57165e030429b8545033609941d08399054e41540d4827b219900161688445085601e41ec8453074e001402880711692428c59b813501be19045a640df8552131429c83a708320fbc22490530ffa181c407834501be0994821400580f2106458c8b2d00a614e48518b1b01822cbc7ab80051661030627683ef2099003e1a78f2d001e13bc16880c100f20e4404181f3027201c45a68b4904be1bec29c84c501ce037c1e683e9102a2cdc419803f08e643741ff41f396622cb437d82f301be205441990a10389020e18a8082838b2cc45908b2f0df6096c4b340c1801a01e2007cf2d001d027e016825d106a0712007c4ef0c86401c168800f00e2027c0418b48813f01c459b802b1fce03045a6400f801e0b4432183d71662020c04f8b2c801f401c0078071166e00ac7f381f316990aa67ab8b4a83e701c416880c11e562d22060c071166e0b4429c84c507e6030459e82bb026609640cd83cd07321594379875b1485003e168900716322c6c029835f16620aa4002c6fb0c1204dc20c864101be00140078815102236cc41987911002471c0ee8629211a0934590857707d201040da853303e611548d543ab9eae2cba1afc2d1013e0aa67958b2c813f401c58d8b1905a2190c29c83f301822c8415d8f57165e0d7c59a83990aca290c2429059013e0aa21afc4c50a7204dc21784190df20eac1af8719102a203441e881b0fee1d3c28f85dd00d219321ebc6fb0c1210bc321841916322c740928083165a058c94f80de878b43cc59e43af8c2a25321d4cb4d00e22cc204bc03f1e3a4adc04b80be83c719dc79b40838106078a1d0c2650c2a260a1b0c6b91e69078e1f9845d1e6a004c0268f85078903ae13e82a681070fd421f845d091a156c4b0804d01d605bc90d8082831b06344cc89f7187103ae21f855b08ba12340098e61206502962b283991b760fe436792250e4e1c7c0f1858d014a03ac8328d8f0b864bc20f1c399244a1c7c39386cf07f215946dd81e30bfa03ac2de8360862b110c18a83f312c10b1e08f82c6862b0fcc38584410ab6123479a83690b8e419418a9144872311041f989610b82113471583a8840b0fcc8b28dc51e6a08148a8410584c64c2c7a08105032d0e1e76c8386869f38f41c883a101ee0d3c79c8bc6869f38f41a783910742098c11b8b9d04b6077441588c723850e8613180e316e50e5e138901300c600dc0a8434f9c7a2f240068bc707220d3c5b984c70df6049413190a126163d045ce8323028e096c5ad82bb1c923b441ac434f9c7a2f241a7839196820e2603a8b88870f1104141836f87ee25821a7c13d1e810a0e2e0844120360ea4975801b05060f5c7158659082631f21a5c3f72032123402682ed8ab61b3c64982ed20c9072613281c883b3107c30a826b03b218f42bb86f321a60ee219dc6fb083e160c81883170fc610147bd43358e72021a18bc41f217640c2189c53b098a1bd41e6430b8afa000a087c539021d0c1e415896685cf1e243f383d30cea16dc240830723290866216821885cb04fc19490b11f6102d62b0813f20e64ac48af8f9f08da1c0405a42158df6) (ReplayFast.packedGroup 6 0x4941888641101a2ee43fb851d12e102ae06f8bb700ba2ecc000810d176230fc055908d16e21ff409e87dd1b6203fe7558b9a80bb000406f810d176e2ec41d883a509de017411e839b088e3b6479580c917722dc45ac91c3101a481a02ec001021a2ec461f80ab16e2136c09e905d02d62d640858f93002a1f8c3f0805d106636cc1268bb100022d6422c80df021a2edc20b834d0df6471c27c82b3177102ae0008bb101560bc45ac40ab9762000406f810d176e30fc01b814700ba04b405540df976230fc00080df176614e407f8b59167e04340588b71020304f47ea40ff869230fa06fc00d177230fc6e68b9b000204346e9834d16b20aec07f83e9047a037c35940ff9762000422c8c3f082e3dfc17883b717762dc406d855d20c5037e0098f9a819310fc1b79196818b1be494b922f0ea1030638392710abe18f48c989f90a0e15b418e40ad8aa6133c921864f1c2a06fa052c14b1caa41143518557099e110c0c48e7f045a070204ac707075d024e2ab82651fca0ebc8c68f9f0bf21c0409f850505560a947198f6501260e34010819e809348640634031827a05ac26d810b002a3cba012c2dd05be15943698f8a801300f407781a9036a06f2000c0091756009401d800900020b140864025801230fa00cc1f302e900260048b4100022f0400c8eff0711006671e80099e5a000404a80ff09de0024168800d075200641ca81c5004a01c45a58b3707de0ab45a4841b21422cf41b1825d0356106c3c2877f10661ff41ff83c70de62d44065846b1fd5009600c8395038a0e9c00683a916322cbc58d8053008e0fbc1568b2d08d6452458e8163010a133420d827f0c36428459080310afa00940cd83c70ffa1e8c0088f3102010096850827f001a032c7f58f210e0a1ac46ef82bb03c50066229800d1822186c13f846b07f238d405285610786167400b8ef50496397c28340098002025407f82d100f210ac27780190752413c132830d072a066c8a4861504ca3d5c012809f083a01c48c88aad15522d2c59c8b37167a43cc1f785b90056021415d82590f0a1df43c0877f0f6220f43e687e70f221ff48a183cf014e0f1c06f80090092112c3618303039e202c32385790afe1834333409f874e2c6458e8b2f16362c84029804709da0474042803105761fa43c787a30022029c41281ad08aa2cb40728c850aae141a04bc071169900662778097229201e4304842b072a114c04f8019015a2c6459b834704be215c2bb8f06815b1a44304841b00e22cbc27680c10c921fa429b80c8813f182420d80ad16322d2c59e8b390242027a056c60900e22c84597825b02ca39142764097a29210ac03c83d909de18242298097074e3c5420d80ad16322cf459c8b37068e299c01692a10236021415d8da50f022d243798791099e155c71240ad89de18242298097074e3c5420d805300e22c8458e8b1b04b6047415d846b07f238d42b083c320f615dc2c6859d015a18b477a882b105e20c428384330f5e1f2c3798b2d00060d6c06282fb04260e0413e827b06420bd204bce6707d2025a07fcf2d0dc902567968001012a0b4400686e5029e2c645a6841d07e6401c8048cf522923bec59b801716922ce453384cd24f603fa0a7c6e500e2110400683f3200e4024235814f19ea15848a48efb1636004c01483dd165a2c745908d9307c602142488eb121c60aec08e80db236a209204ac4ef00021b9410b809524f22c6204ac09516323c3c16883f31df645248c88211166e2d3c5a58b4d245a2cf2108c211166e2d3c5a6839d16a106ae12f81aa842f13bc00086e5042e0b4403880951661085e00086e505a201c410b9149165e33d45968b330c123c3c58d8b1d010a0fcc77d8b2104b604740b2821b9d3a209210bc4ef19ea2cb45998f0f16362a9c1fa8d9b056e2c84804846b04223a5c2b083dd0a0e2cd405685750dc214fc38c8a44804b052478d82650049081635089f50e1907fe832876a83e7051426a92b1087e12342a99115047e39fc812901c82eb10fc24684cf03fe1d1c0df840f030239341bf898902ea0bbc2b841e383c616b452341c58032488a0dfc5532219068673e915b1d41064e1c090f0825f06d413090fd027e158492e92b1203a0914172827b0d060b0417a412386c20f92073c3f72032156c2468f35009a3b4c2f5859f10fe12e204bc41b1b9e025c2c6859d10663bd440191c51bb9025e6e781490b1a167477a80968193393c13b859508ce06fa062c46b1ffa38d41fc859d0786005400b8fe31d661b9c2ba40bd82d6468204bc4791b9e37c4286409588d640241f9814f0ac20f74043c5910b4611ac04a908f201d009630a8479012e0084072831a800300045d58025010e03245d68dc3049a2cfc0068bb7021a375c09e8b7104ce2e6c30d8113098e1bec0a680bd157613bc06285370a8a2eec9778725176a0b9c18340c9817a2aec2778204817b2cfc0068bb7017a2eca012c0011756021c01d8bb908322cfc029810d1b86375c1268113027a2dc42638f9b176e1bec8e389b5105647941f98024817b04346eb8dd3027a2d645b886fb058d02ae1338b9a810f000461f40418e32021a007c13d065204ba003c13b01de3c9c05e81a30342102c2b2831f251e02ec009821a800b04c40928b6c80030d3c0078f2d09de000400280070a8a14e40cd804100e2)))) (q (q (q (ReplayFast.packedGroup 6 0x41bc96f40318012001c77f83a9052a13bc004800704ca114c018804b00860b62025d191163a047458d40438002001c0048f5904ca133c0c1804b09de114c01883b10086003403c861503320aec06280ff0162096404f8093231a48cc52040c580020fac1ec40b184ca105c6d781ad01a5012e2bb8f828063185426781491f423f8472a84690e020bda004c04b0012001c0008031018a02c206fc4c50df6105c1d280df026e1164320831700a62cf206fc609098a2d5c59b81dd0d1620aa062c26301c502c60588be716f22fac266842d082e0e941318b471e8a058c5b08033023a03cc0428f7517d218245f682992432011c5e740b181621bec1d282631e8a042c06f83f107d6031459c8b7b16fa2dd4029864124322e02062c3eb07e2105c088816516d22d9490c8b5c81632fcc5bf853904c62d347a280b116cd00c6003804b0062001c0258009000213bc06280e707e20fac5e78be90213098c09540e7801213bc0008007009603145f580e717da05e48508bef17421bdc09340e7801213bc0008007009603145f580e716c200cc0848be91e06096c11b8ba08213042437986f7107e2fba084c0e716c200cc20b810904b62e8401c8227222e39f2084c60915a647c40848ba082574064009806081cf3d14976824d15a62e82062c0c501be0fac1f886fb082e098c7a2810b01ce04ac0b28b8116fa48645ba416588b2098c263831709ee20346d38e6306464c2c8898ba682572d945b48ed916b9039e1f583f107d218240888ab116a62df45ba828d1e6a160c2df8b6f044e039a088c609082e0e9426391c3105620348d7862881bf04b406f810f846e2dba085c125026e2d4a06fc2631e8a0bc411b8b5681ab08bc59c40c581aa0fc4062855b0e222ff42a2812a81ab2dfc1788a3516cd012e00480070002105c1d883a509de042c02580d502422cc458c8b2d057a1bec0298539098a037c1f88de9165e0e1c599860921be223c41583b30c51037e26285391662105c1d28997166611243fe87dd1b62043a06ac3b120ba05ac9458b3116322c6c218813708b2156c7958de9164e3e4c09680470fc61f6c3f089b3107a1f9c6d983d101aa120459a852f1cc2210c38b8f191e0a2cca025c001000e002408583b1074a13bc025811107e204845988b1d1bd22cb4597805501be190490c8b32824318ac04b4111874a4a2c5988b1d165a015406f8641025a2ccc087d0a11365042e595862b17d5012e2ad810b07e20fac025810f02aa1efc38884470716066a085d28b16622c7437d810b02222ccc8508127136504469458b190862131c02a8b310c1204b43f78275136615dc954805c821f03143158aa7164e0d2c59740c580462b2c1a58bf880970fc4025862b02422c9a025c02301922fe2004c00725c2000400384ef0012012c00683b1021e09941cc85651b760096153827b04fa41940128f0d0351012e004800109de001c06283eb1e560f62004c00109de001c025800d0762043c1328565022200240aa410f892e066a004c39922ae0022025c00109de001c06283f107d20ec40878aa71bd22cbc359801b0026007402582651f52463413e819e821f197c196800109de001c06283eb07e2099430a855b021e0554088819b0a8a1be44ba89b900e2096496f8b3c82230e6482a83051b760a9c30281a6821f01c41ec80c916950316006841702ca044410c810f16562ccc5968539098a074458d813b098a14e40778305166a459c38c87fd10061fec407881b0fee4754062410f8cbe003410c813900e22d2429c84c502d2043c1a081d1033611543798b370aca04ec107411182ca003420b905d02d6136c017807908a6059c5958b1b1f2604dc22c8f7f0fc22cd43c983990aba06a406d83b701460aec0408b21022209bc15582a704020dd48324167a0ba0cdc044807103e22cf4044800d00f217541d88f2b07b20fec2dc8a770c2a174478c4165801a05940b38aa716562c740858b2d024a05a459a8265001105a637c8340801303bc1cc8565055606a415382011cae0dec00482eb0465059e32f832d02ca0034044821900e207c45a48b39167a0d0429c839f0de6066c7718cff244d0596006841702ca2cac5998b1d021604942638167220e2cd20b3d1d901de156c553839905fe0c140d481e702de05b4132861503923d9482a827b03764be4341847517fd0596196865f001a01e4217807101122ce40f88b3d04de06d430a8f6505fe066c2a2839e829f125c59a412187e20324597411b9fe213da085cb2b05e22c6a07fcb2703e2022206fc125041501760448b2e800f043461f800700ba2dc40a280011e8e3aac5cd826b176e158406ecc4b22be115437980ab84b6160c06e405d821a30fc0038001082e0ec41d28dc71e8e3a0c5ac8013023a01745db8b3f086202ac1f4823d07361acc80d8bb31772058c8de40ab800230fc0038f471b8e2d640a58eab1736017459f8bb7023a021412684ef15a636c45dc87db014a369c4128bb280bb09ac61f4007987e000406f810d02162dc409e8bb100ba2ecc2628bb70df6001c5ac834d08b20c5c07f400782162dc400080ab047a01745d980df176e2ec42628539021a30fc55d841709de03bc003873f02ce05a422a838f09e24b745cd410b80ba2ecc00080df167e058c1d880ab073608f41f48bb10a7210c40298bb7074a) (ReplayFast.packedGroup 6 0xfc476c8b4a806315840a48de508de03bc911803d0172068c6c5802106e205f200fc007051604340038077003e00c40038009085e2d2402482030296010c7558b39167a15848fc80f88093001c00f8b4900621824004842f082e14e4262804900aa2ce409e8eab042a037c22a8fa680930e948f0404380aa13342908048803f001c145810d000e01dc00380310c120024021904508aa007c0a580499d562cf2021c00700ee00c40038b4700862ce482e8b371e562d0c1f585868087001c5a38031085e105c1d290788063001c10680198032010c01881010011010e063807f000d00c61298008805f01dc0034019800e0a2c0868019218a002200cc00704060064003828b001201dc6e6810d16922cf46e98539006a2cdc22c813703b10066003828b021a001c1458009001a00bc1f486b304d60062017cf2b0012001c03b82031ba6035200cc615003a01341248fdd1e99002627d8007800e0004004802f003200c41688237018e01d41d882631e722d0c59e806100fa081c12d801715a63cec2414019800e0024017801900633bf4168401989de00040038009005e0b4411b8dc7082e0e941318f3900e2018403e80171e76120c217804300ea00640184043885e015420b83a5170a096c2c18043099a00645c84031966e2d348d28b48805f00241b9802f00620024003800109de012c03d800d00fa02442a38075166e1bec14883f107d601245a14091818e2d541c38b9307e215ec19f404b8122120c10c902d075a024c1b6827100962cec5c88b5500a60672048c07b09060244049c07d0c12024c03a8b370df60ef41468b4b0aee160c0818b3c81272d5437d828d0aee160c2bd8b8502062e4a048c3ad0c2a44540638297009701d4025407b806e0504797404b966e00cc22c81d880930e1c5a5403180120014003800100620b44131807106e60e5c1b6807d01220fc41f586fb0622044440684831b4e4c2c024807b0095024603884c700aa098c1d28997025a0c44241880d21424c2c6d38b85167a01ee19190c880973ae45a5404980922e4a018c009000a001c000802f0062012c03c807d00e20dcc24186fb022101e61318443261633fc76b404b874a01f4038805506e6131c02581fb132e120c850812d167a01d45c2404b80e205e4025848280e32db403a8b38809710bc1d28055098e265c13a82970a8e04245c94005800a2e3c08b8b788063001c0178009072d00be16880098012001c77f8009006204fc26a8091005e001c00083b109de012c1f8807100f201ec3158aa71bd204bc597407b827e13540488023159604bc5fc40798002001c004803109de00bc025807100f601e421683f1027e03dc20b83b1074a024c5528aa1154e2c645988de9165e2c8458d80530ac20a0c12d858305762ccc0218ff90992132c41788310f5e1f7c3e591b9000640c40d781b108aa116c1a8850f0fea1ed437987c7043a0b3418082af06a5024e038812080f70fc41d88ff3012618ac6f4807b165d024e0118bf900f7496c7e5846f05b61cea03ccb2d0c562fca038c04b07e20ec4294800d09aa060c222813f1f9202d424b8acc809704fc26a809100964a2c5538b2d166201e485081b504c22ccc87e82250ac201c41cc839323be2cd417a853f0e321bdc13d807b1522187c91e4071854201c203cd28b1662105c4d9825b1b622b4c3f18b33106609fc9118b1b05760b541098f210125012e09f84d51f9201640254071954e07fa025c4d5027e3f240258df505b2105c01a81cd0335012e1d88089029d00c600480071dfe00c2021c609206a3fe2018c02f0012001c000841707620e94018862b163a2cb402a842d099a01c41f88de9165e486458c8b3302c6182486f882b00f22c84130804b0ac211bc021407984b63c02038c62b163a2cb4266842d00aa105c1d28b1902c601c48508b330c12265c29f8b3503ee012e0258f75163501c63158b19165a2c745908db10fb6369c147804b0cc22c6a018c02f0012001c00083b109de00c459882650182053a018c001000e0024017803107e201c404b86151ed64982038c001000e00240178031012e00040178009000e0ec427782650ac203040388497175101c612c83e9019d00c60188b3100e2025459a40718762125a018c4170062012c03c826121124a2c054861525be18fc2bb874b00e249cc3ef836b169101e604481f124c900c691181b504c2034c945402f8012001c00084ef005e34ec00a905d1dfa04fc2678091017a05ac193805d251600c403c80b1013e2c8203cc557240209841128ea11cfa1aa485b8e172251017605e83271a7600842ab816b240204fc26780911f5209ec83282f5072644a2018d28b166100be00480071dfe00040038031001213bc31580b100f200bc04f8b2121422c6459980c5164e039c02e91091eda284a073c5570c5602c404f8b2100f200bc0258b1b163a02148508b330c1209845538417044e415459a86f701ce48fc0f640e7899e0ae4073840d25be0ac428340e7899e061c76281811c5e0a043528506818b18ac058809f164209845538621076206fc3a383e519fe05bc0b68dad204e089413d861d0342004c0c240b187620fa41f88de902462cba04fc25b15a636c459987e302f220cc049d17b166901e63158aa70aae05249118261008611a423d8ec325be3952021c14923fa)) (q (ReplayFast.packedGroup 6 0x160c03e8251024202e422a86e303820242013c01301de1cfc2328037028e02347e6928f242e003405f835d223e3f1c16f82e105ba3ec434181bb004e013c2e38fdf25a20e8a05fd209002502de0098079016e051c7a040b7801a072403cc117001a01e40ba40af84b6095403a40ad817e4adc0f19175138501e616880ad00f202b416880c300fe053c009906902e2136c0a09015011a00dc74a828b04da02bc0b38093013e12340e980e905ea1cfc05b8455057e01c409881c4815f004c74a8093079602bc5e983fb01ba152453940c380263a5476c807f029e024c04f8191086e011c05e80c3101a0c3c06ec1790121030e0ad87891b4e01ac86482770646098c8a640afa0d2149406140ad801a02b402480af002601fc0a781210126057c81680bd02321314788880d1b4e098c14d40ad8026371c0244013801a004a052c1710ca9018601780768033021408e88248027045c0a7801300de004c00bc20300f9004e21083a50026014c024809f02d2039c21b810500fe005c05280930c36006405e84c7023e01847728323262e398a030c0e702d2041403f8017014a03ec049401981ce05a405280190125005e082807f0026027c21b80e708420e9409080170126018400cc13d1d5603ea00bc0170242041403f80e702d2059c0a585611d5601c4056809101ba02f40428019023a086a082c01700e601f207dc02f00e1018605e811f02c63dd43118f4e802f098c79d801700c102b62aa81c08027004c02b8c3f022e053c93780138026053c024811701ce01c42c180ad00fa09440828ed90382048404880fb0126116437140fb8c3611041f68197017a130c0428163023a006474e80fa820b01c40a781170b060e8c0c2823113fd02b690c814f022e01c42c183a508420e8c056802f012502b6220861b04c604147a08eff032e062405e817709fe01fc056815b13aa18944f040ad80fe082c05e80ad024210ec08a420b82d2059c95884d51d7e006c8d680908027004c02dc05700b5004e220814f0092045c073801301263a9c1438285041605a42bb857b1cee02a411483f707b5082e22c84011e2d081e039807e840706748c4420182561bec03a8231030a02c44b5857d13ee258a0ffc6f70df6049a0fbd25303ed07ee929810303ef15f403d41f384ba428403841ed8cde3cf20f3c95705d242520f1c0bf256e44ba0efcdc7012507767dd82cb0d5630e20ebc813077103f66d390a501f9074601d861504d63f6c0c28231053d073e11c812e839b160c818825b23dd07260ce8048838b096c19d41c1801a0cd200dc55f003506fe13492fa837306e47e741b1884a47820d7c4270c12097c61041ab884a0ad20d3d01f21a1068e3b78f890ee10686037807c833f109c3f640fd8f12369c035837901f906760a7862b022d066e04080851a7602f2069c26501a5066621481aa832b0b2c35286ab234d027675580708003000404e41878002077a0c2c0010679060600082a282eb00040eb416980022afa0b3c001158105960008c6482af00042a7414f80022f820a6c0011a9105260008d7e827f0004678412f80023562096c0011a9904ae0008d52824f00046be4123800234a2090c00117b9045e0008bbe822300046af410d80023582084c0011acd040e0008d6281ff000469240f78002338a079c001161103b60008cec81cf00045af40e58002337206fc00117c503560008d7a81a300046aa40cf8002343a065c0011a15031e0008cc8818b000468840c18002340a05ec00116ed02d60008d06816300046ab40a980022f7a04fc0011799025e0008d50812700045ed409180022f9203fc001171901f60008bae80f700046a040778002351203ac0011a7901c60008b9e80bf00046a140558002336a026c0011601012e0008b44809300045944043990a3ff200fc4d5003d00be12d8459026e0cea00fc1450a15006e23691ce8033096c8bd4009836a099c14e40078b5e3f3c7c240018032002400f80070002034410180070002007c03f80c71bae04f46e98dd70226370c1268007000201dc00d8b3703661bec26389b507f2099c5a581fd1679007e00380010516007c61f800700020a2c0178dd9021900be00d8007000201dc1018dc31bae2d241268113098a1bec0a68340803f001c000828b00ee043455580828037001c000820d001242f400cc00700020a2c8824007805e001a009c4410c36065c0da826707da0392003c00705160434004801b168e007c5a7814b00be004c00c83e907e20fac5a588591685006600c8b4d00362d1c004814b1d562cf42c180431692158402f802900c6093400f8b4f082e0c9491c87df0de61ffc28583c701962d4200dc0070516043400f8019000e0a2c5a780431692105c5a6804907e22d2c19a8b510dea186c1f58b432036004c00d800904aa012c59b8137032a0d948f38b3c8097051c0778eab01722cf422a80aa809300640218b49169a002484687fd0fba36c459e82671fae044c37d83408087002400c80070516010c5a38aab003e2d3c052810c80870064003828b00862d0c1f5810d00122d3400f8b4f025a2cf42ad920901aa210c26d816b027a0d547704043803e0064003828b169e010c0868009169a2abc5558417025a1bec59e855b091a3b6479581d306d22d2c59c80d501da15ec09284c7028e055c22a821e8087) (ReplayFast.packedGroup 6 0x4e82e82d080230a2c2778021029e109c0068053017a131c036807f033a020c04f91e5105606ba006c1210006039c05980310126131421380ef00de01f40b48167004204e400680bd02c600440488565073206a472b80130efa4a84038803d036a0984150817d037a0ddc1214013887a0efc304814f04ca03f2008c2cf0a76069a006c093027203bc090864300ae428c046813b022e072418280910e32252409986f9049a01c47d885e324221c3c4e940078af60a32001d1890026045c012805700060e8461f400380ae30fc0128013022e05a40b3800d000645242358561000e0f041e185a30b22021c00a8ef507ba3f8c2228ffa800f452c054800d01be02f4042846b0056014c1f483f3013e0e9c02391090fd21e8c00882650c2a3ee40d680430241000e03882590576003406f80990126067c3c2877d0f621f9c7ab80a900060fa41f99109013d000e30a8f5704ca3f942bb80071f76000c50885e1141900960098021029e045c0128093229202f423586090852097c0cc88470f0a04844198ffd0de618ba012c02b00423f9c0a740218012037a009c1a10c56053c0d0803f0112004c04985610042115483a896f04ca18540f8807121124b7c2834021834200fc00980931c821f943c38167051613bc21181e100e2162402c4013834200fc04480211f261f6c3f391090fc236cc09a845908460ec4009802b02ce027c02e862709ee14dc37c82f1012202f47958024807f108c1d883a5007e041c027813500ba014429b85650ab6115c07a80910242093440688810c0e016a02ec4c7098a02f4795812080b704d405483b1020e0fa4010843d0026369c3fb881900b602f479581210a761c641c1851f00d2095a02dc135010a3ee47b88121064610fc87740518342013c09a8459007e0ec40838021087a108c00983a50056014c02880bd010a131c132861500b6369c07e8f7100ce0be202dc7db101a046c1dc405182ce0ec47958065012200961cc828b09de0994012404f812600fc1d88107034202547ac8065012100fe1f481a1051613bc21183b1074a00ac04c805302ce00fc049907125660244038806503c2066c1f2877d013e011c3b981ad00ba034a01fc1a102ce0fa414584ef0762004c04c84e304ca18540dc918d007e013c1c680ea809f156c17a906502da123c25f84bb035214bc365847f0cf21d2201fc065012215941cc802d8d9e068c15340218762004c06f4009801a0024010928d02c900860068009002608e4796812e801301e4009800900ae00840c3802d007e40fc04986fb04be10a403880a921e615f48df8784805b002412f807900ae00840c3804f005a156c2148155011e1e143be87810f9a369c3c8803f0302024c05e86fb00e2039c15d80851e9e0d6c0508159032500b6090803f0026013c040800904be01e402b8021030e10a405e8c3f00e2024c13f802d026643cc04887850efa14d479087b11b4e02a410981cb104900fe02d800880430ab4009846b009e158403c8081007e03bc6ee91812442328420584130042218c02881a481030024214807904be023c3be8da7017a0204090408f8136384a040cfb91c25002602780491ba6004c027808f009202bc04080a5088601e400680930012042c37d80b10176039a058c1dd04620614072807504020aec0c689ec8013023c0048048815f11ac82240a5802600ec76c818f02ce4bba047c04f010201246e9804f00f2004c04780a5016e02bc04980b901ce061405880bb80e207f405440b1810a034403a80b103d2091a05cc0b5018e03040fe80ce816f3b9c00940a580761584235814b20120f24785906f0a1e05740f3408f802601e400683f9066a466c74580af03fe024c5eb810b136902060098f2d009101e60478057187e023c006928d0102110c027816b0ab6136c298872b1d02004c03c90c70912120405288431e56023c8a490a30126024407381f3013e1bd478f8437008e1e143be88330fce19d41ea85b7016e02a42ec83fe816f0a2c28c8d8f1e121802040c08f001a4a34009808107f2023c02791492146024c07381f301523c7c850878500e220cc37d89668103023c006928d00260a2c28c808f009e452485180b70aca0e6412f809301ce3c7c3c18db30102110438580b90d010206009804f229202dc04780932142097c85180e71e3e1e143d88071001a09fc0408f2101520aec109830a81731bcc2b283991b7610a4049812101ce131409a84f708aa48ac76b40818aca0e646dd828b0a32452404040b7811e004c02790a3016e048407381f30626024205bd1490125023e009804f25d20122040c3990aca20fc9128c110d9e1c7c23182e30e2501e626d8172809f0b4400980279e5a05d2009c00d004e004c02b81c90341009e8c4801380f2003401380b70092073c05f80131d2a051c82e800d009e06141d182310102032c0888103024a07dc4b14081846206149298093036e258a027c0bf0026045c077921701923a540a3855b20ba082405e8071013e04940e284550176447c25e84c109020fa49808674804f01e405b8049022e004c0a38037001a009c04780bf039e004c07780930026048403e80bd00e2013c09285830102086c8ff408f81de485c0a380371f961584237906d0526460404782c31e16328483781e50386022c8e986170b8e0fec0fc404f80e2))) (q (q (ReplayFast.packedGroup 6 0x98c50783a313ea40ec2d6856f200a3d92001c0070026154c00280210c12466c00486b701e6000c0fa8145002e3d5402640098026001c8cd82370026001c74a80e7022e133c00d84ef0aa6001401086090c4201c4165858304b60aec00b8263141e28cc0f685b30ade3b0c7b240018026002400081de801300040498005001a10841d280130016039c21d8009001e037c03f8609022a02f40a28f5500e2065409482bb04b6098c4b640178842312c00f801188aa1bcc0e6400f801605d2006c00b0026009c08b400b8026002c0038eff00f9002e14580050c421444005802100820014073864b017a20e43d180188017004c004813d00160034008800f000e158483a845501be001400ac0f901390046009800b0a220014004862100023bf416480d5024e017c38c8015002219ac131872f0e22096c51740159dfa07fc00240118002017c002862104c61c4416583850049003e002813d0c420004095856120ea457c2368e5f20ce0054741400b801600360039149022d002e009813d000a15940038c4b003e115437980ab0139001e0008092800b004c000814f01263f540a5815302e9000e1cc92248003000c024800500024b840034005801600740a4800f000a04fc22c800d006a000400382bb04c6004407180c48023058c1a182fc801f000400392e1001600047968bc6801b002c0068dcd029d0036000800700164b840a6400b800e003400780230042182421e80530022001437d842501da0154262800a801f00040038a350046003c0108609084a0004003800900a61bec1318f2d00f603dc12d800d057604dc00b84c51fee20ac3e4880d0c6232341ad84f503f604241c085370059008e11b8000801f000411b8001000e28d40008f2d074a01ec12d86fb01ee0aec13188cb254622f2003c0011e5a00140078007003a001403f800f000e04c408b814f1b9a039c0548121098a14f41698070802f043403080ec800f039c37d80210c1202a40038116801f0004131807f000a138c00b800f0c4210940738029022e00cc22c802f00e200e40da822703de07ac2bb859f090a385c01180910ab21dc43b787210e2500a6010843d00a600a2008c02f002201da014c11700220482007c1310002098c010843d00a6053c00780e70242045c0a784c50a7a102200bcf2d00010046262841f074a1824015400b874a40d400b4005828600060008037005201cc0028dd301ad00160008dd3005200847a9882b1032192c4188db30df60044304842500e609e400084e3205a048c002800a802305d40088029800200dc010843d00a63e6c09786090052051c0ba4029806e3e6c09786fb084a375c755812d00ea0e9407081cd002e11544158775098e139c05a808d01590006000817480171e2421e805300150006010843d00a600a40e784250c121bec00082791ea620ac41880e70f1220646d9800d026e192c090800b898a3fdc27a800b0a2e01aa000c029039e1bec0108609084a10f402980e5001a04dc06884c5000204f46eb812d074a00ae80684a88003131405a80011eea0efc1d283a7101a04b404b83b509ed00a603e8101001a04846e6807101ce0aec12781b3010a091c3d281d105121f7c1848116804b096c50a401d829e003e007801d004a09ac2718f9b1b86018c01480370226054407384db030601c408b807f057611647c181d90aee062c13940259b9a0072011c1d703b50076001800f0441004e0018048801f000c024800d802201f451a8013001a003c79c80c4801f003c009800d018e00bc087401784b648d2009ca3501ce131c010843d001e00441368053023e0bc41f4801307260e341cc8017087e25848ac401788b2107c1d28bd90df213dc1be880d0aee1dd43038609004609c431d4013801e156c22c803305e2047c0428099098e008421e841f074a05fc2888053002606a406d80a30f1a1e4c3c887951b4e1dd43f088110356398c7a786071e2e481c27b81610aee1bcc19983390df2055c40e8809002e18e401140178a220f2c246848703aa28ea009c00f002209b42ad845900660bc41f4811f010a131c010843d083e0ec41d2817f0a22014c0ac816f241e3d3c73687a50f4e369c3d58791080e20340d580a3014e182c27b80db0d260aec37986f912f2055c40e87d10b0a1754083817b1cd64562008c00f0012037c21e83a500a6003405e84c70362071c0a7400f822e000c024800f217a053a007c1690106027c1d3800901be10f400180490076059c02984251e5a01f400880a91d160fe47b180711b8a09442bb92e5098e003c05e401184f2182421283a7087a000c02480530b7239e426380bd001b04f4867823a8007003400180250126133c2a9846f1d6e4622001c0031c26004430a8013017a131c195816902ce109c010843d001a015c0598c3f0ab603bc13281b9002e01c495082590f0a1df43e680fd02b206a41c0839907260e3404882f50df2022c24780d906ae007479940178022185402b8c3f04ca06e4059800d0ab6004c7c08de7037e3b8c96f83bb022e09dc33b86ed0646117c054801702b2458c298401780260cac05e8021087a190c0068f230f4a1e9c3f5878b01e201ac04f80452045004e006805700250046012800d0022133c02b8553002e3774168401780de005a012c0031c2500460d08093001a000c02b80e70022) (ReplayFast.packedGroup 2 0x3403f8421029641140088e54801b004c0038eff01fd0026009800723360022005c0030026001c74a8005012246b40734009800e004c0028621007611ac1e482051ff9000e009823700e2000c0058007099e004c00d8e9505960024073400b8026001c0028577019a07ea004c2bb000a096c00980070c42)) (q (ReplayFast.packedGroup 1 0x52c8228455002900261038003800600060008120800701f40098237000a000c004800b00e2160c08b400b80e2000c0048013000e001401086090016) (ReplayFast.packedGroup 0 0x4b000e004c0018001001202bc08b40038042000400180050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26654 : (runProg 6 (evenMask 217) (s26654,get4 s26654 0) p26654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h30 h56 h68 h71 h85 h94 h102 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),(R (R Z5408 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z6891 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2696 u120 120)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,⟨Z1181,(R (R Z5824 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2170,(R Z7051 u71 71),Z2170,Z2170⟩,(R u121 Z2944 121)⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z6372 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,Z7303,Z2367,Z2367⟩,Z3192⟩,⟨⟨(R u8 Z785 8),Z5108,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1606,(R (R Z6777 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2557,(R Z7811 u104 104),Z2557,Z2557⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R (R Z5469 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u37 Z1911 37),Z6917,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2753⟩,⟨⟨Z480,Z4232,Z480,Z480⟩,⟨(R Z1248 u72 72),(R (R Z5953 u4 4) u68 68),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2257 108),(R Z7115 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u30 Z679 30),(R (R Z4636 u56 56) u120 120),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1446,(R (R Z6717 u4 4) u68 68),Z1446,Z1446⟩,⟨Z2414,(R Z7426 u104 104),Z2414,Z2414⟩,Z3240⟩,⟨⟨(R Z824 u72 72),(R (R Z5153 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1656 u94 94),(R (R Z6800 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2583,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1079 85),(R (R Z5613 u56 56) u120 120),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1996 101),Z6972,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨Z511,Z4328,Z511,Z511⟩,⟨Z1348,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1348,Z1348⟩,⟨(R u108 Z2275 108),(R Z7165 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3074⟩,⟨⟨Z702,(R (R Z4720 u56 56) u120 120),Z702,Z702⟩,⟨(R u30 Z1511 30),(R (R (R Z6738 u4 4) u68 68) u71 71),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2444,(R Z7523 u104 104),Z2444,Z2444⟩,Z3270⟩,⟨⟨Z896,Z5180,Z896,Z896⟩,⟨(R Z1759 u102 102),(R (R Z6842 u4 4) u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2626,Z3572⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3883,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1122 85),Z5705,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2144 108),(R Z7011 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2858⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4448,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1382 91),Z6088,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,Z7233,Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨Z735,Z5081,Z735,Z735⟩,⟨(R u27 Z1559 27),(R (R Z6758 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2474 108),(R Z7743 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3303⟩,⟨⟨Z925,Z5301,Z925,Z925⟩,⟨Z1813,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1813,Z1813⟩,Z2657,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5431,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6898 u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1199 u71 71),(R (R Z5847 u56 56) u120 120),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2197 108),(R Z7066 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z665 u69 69),Z4544,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1403 27),(R Z6540 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2377 u102 102),Z7337,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3201⟩,⟨⟨(R u8 Z794 8),Z5113,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1626,(R (R Z6783 u4 4) u68 68),Z1626,Z1626⟩,⟨Z2567,Z7850,Z2567,Z2567⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z1030,(R (R Z5503 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u37 Z1915 37),Z6926,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R Z2774 u56 56)⟩,⟨⟨Z485,Z4264,Z485,Z485⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z5957 u4 4) u68 68) u71 71),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2262 108),(R Z7133 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u30 Z683 30),(R (R Z4659 u56 56) u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u85 Z1493 85),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2427,(R Z7463 u104 104),Z2427,Z2427⟩,Z3247⟩,⟨⟨(R Z828 u72 72),Z5162,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6805 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2587,Z3447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5649 u56 56) u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2032 u56 56),Z6978,(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u27 Z531 27),(R (R Z4356 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1356 u94 94),(R (R Z6018 u4 4) u68 68),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2287 37),(R Z7180 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u108 Z3090 108)⟩,⟨⟨Z710,(R (R Z4962 u56 56) u120 120),Z710,Z710⟩,⟨(R u30 Z1516 30),(R (R (R Z6743 u4 4) u68 68) u71 71),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2451,(R Z7543 u104 104),Z2451,Z2451⟩,Z3277⟩,⟨⟨Z905,(R (R Z5187 u56 56) u120 120),Z905,Z905⟩,⟨(R Z1763 u102 102),(R (R Z6846 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2639,Z3598⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4068,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1128 85),(R (R Z5743 u56 56) u120 120),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2150,(R Z7015 u104 104),Z2150,Z2150⟩,(R u121 Z2930 121)⟩,⟨⟨(R u108 Z595 108),Z4464,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1387 91),(R Z6152 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,Z7253,Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z753,Z5085,Z753,Z753⟩,⟨(R u27 Z1571 27),(R (R Z6762 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z7755,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3312 u120 120)⟩,⟨⟨Z929,(R (R Z5323 u56 56) u120 120),Z929,Z929⟩,⟨Z1818,(R (R Z6870 u4 4) u68 68),Z1818,Z1818⟩,Z2667,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5438,Z985,Z985⟩,⟨(R u101 Z1899 101),Z6905,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z443 65),(R (R Z4176 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,Z5852,Z1212,Z1212⟩,⟨(R u108 Z2205 108),(R Z7090 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z670 u69 69),Z4564,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1423 91),Z6556,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R Z7374 u104 104),Z2382,Z2382⟩,(R Z3208 u94 94)⟩,⟨⟨Z806,(R (R Z5123 u56 56) u120 120),Z806,Z806⟩,⟨Z1642,(R (R Z6788 u4 4) u68 68),Z1642,Z1642⟩,Z2573,Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u68 68),(R (R Z5517 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1962 37),(R Z6938 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2778⟩,⟨⟨Z499,Z4284,Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5968 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2266 108),(R Z7141 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u30 Z687 30),Z4669,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1503 30),(R (R Z6728 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2432,Z7475,Z2432,Z2432⟩,Z3259⟩,⟨⟨(R u1 Z840 1),Z5171,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1712,(R (R Z6823 u4 4) u68 68),Z1712,Z1712⟩,Z2591,Z3495⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3862,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1108,(R (R Z5676 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2102 121),Z6995,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2847⟩,⟨⟨(R u91 Z548 91),Z4396,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z6038,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z7192,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3096⟩,⟨⟨(R Z720 u94 94),Z5066,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1520 30),(R (R (R Z6747 u4 4) u68 68) u71 71),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2461 u44 44),(R Z7652 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,(R Z3288 u56 56)⟩,⟨⟨Z909,Z5191,Z909,Z909⟩,⟨Z1787,(R (R Z6851 u4 4) u68 68),Z1787,Z1787⟩,Z2645,Z3613⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4092,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1137,(R (R Z5757 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u108 Z2157 108),Z7025,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u108 Z607 108),Z4488,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1391 91),Z6232,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,(R Z7269 u104 104),Z2350,Z2350⟩,Z3155⟩,⟨⟨Z763,Z5091,Z763,Z763⟩,⟨(R u91 Z1585 91),(R (R Z6767 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z7763,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3316 u120 120)⟩,⟨⟨Z933,Z5361,Z933,Z933⟩,⟨Z1830,(R (R Z6874 u4 4) u68 68),Z1830,Z1830⟩,Z2682,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1012 u4 4),Z5443,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1907 37),Z6913,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u101 Z2740 101)⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨Z1228,(R (R Z5863 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2252 108),(R Z7109 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z675,Z4596,Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R (R Z6713 u4 4) u68 68) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z7399,Z2401,Z2401⟩,Z3219⟩,⟨⟨Z813,(R (R Z5134 u56 56) u120 120),Z813,Z813⟩,⟨Z1652,(R (R Z6792 u4 4) u68 68),Z1652,Z1652⟩,Z2579,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1069 85),(R (R Z5594 u56 56) u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1972 37),Z6947,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨Z507,Z4304,Z507,Z507⟩,⟨Z1307,(R (R Z5982 u4 4) u68 68),Z1307,Z1307⟩,⟨(R u108 Z2270 108),(R (R Z7150 u71 71) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u30 Z691 30),(R (R Z4696 u56 56) u120 120),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1507 30),(R (R (R Z6732 u4 4) u68 68) u71 71),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2437,Z7488,Z2437,Z2437⟩,Z3264⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5176,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1735,(R (R Z6827 u4 4) u68 68),Z1735,Z1735⟩,Z2600,Z3514⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3868,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1112 30),(R (R Z5694 u56 56) u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2135,Z7000,Z2135,Z2135⟩,(R Z2854 u120 120)⟩,⟨⟨Z560,Z4420,Z560,Z560⟩,⟨(R u91 Z1378 91),(R Z6072 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z7205,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3105⟩,⟨⟨Z724,Z5071,Z724,Z724⟩,⟨(R u30 Z1525 30),(R (R Z6752 u4 4) u68 68),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u108 Z2467 108),(R Z7664 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3296⟩,⟨⟨Z920,Z5256,Z920,Z920⟩,⟨Z1799,(R (R Z6855 u4 4) u68 68),Z1799,Z1799⟩,Z2650,Z3620⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4112,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1158,(R (R Z5783 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2161,Z7035,Z2161,Z2161⟩,(R u121 Z2940 121)⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R u27 Z1395 27),Z6328,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2355,Z7282,Z2355,Z2355⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z774 u71 71),Z5099,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1592 91),(R (R Z6773 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2545,(R Z7804 u104 104),Z2545,Z2545⟩,Z3337⟩,⟨⟨(R u27 Z941 27),(R (R Z5378 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1858 108),(R (R Z6878 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2689,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R (R Z5412 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),(R Z6895 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1183,(R (R Z5839 u56 56) u120 120),Z1183,Z1183⟩,⟨(R Z2193 u44 44),(R Z7058 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z647,Z4528,Z647,Z647⟩,⟨(R u27 Z1400 27),Z6454,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R Z7312 u104 104),Z2371,Z2371⟩,Z3195⟩,⟨⟨(R u8 Z786 8),Z5109,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1620 30),(R (R Z6778 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2560,Z7836,Z2560,Z2560⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,(R (R Z5490 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u37 Z1912 37),Z6920,(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2758⟩,⟨⟨Z481,(R (R Z4240 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1249 u120 120),(R (R Z5954 u4 4) u68 68),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2258 108),(R Z7116 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z680,Z4640,Z680,Z680⟩,⟨Z1447,(R (R Z6719 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2417,Z7432,Z2417,Z2417⟩,Z3241⟩,⟨⟨(R Z825 u72 72),Z5155,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1658 u94 94),(R (R Z6802 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2584,Z3443⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3837,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5634 u56 56) u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z6974 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2806⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨Z1353,(R (R Z6012 u4 4) u68 68),Z1353,Z1353⟩,⟨Z2276,(R Z7167 u71 71),Z2276,Z2276⟩,(R Z3075 u44 44)⟩,⟨⟨Z704,Z4724,Z704,Z704⟩,⟨(R u30 Z1512 30),(R (R (R Z6739 u4 4) u68 68) u71 71),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2445,(R Z7540 u104 104),Z2445,Z2445⟩,Z3271⟩,⟨⟨Z898,Z5181,Z898,Z898⟩,⟨(R Z1760 u102 102),(R (R Z6843 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2627,Z3579⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3891,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1124 85),(R (R Z5713 u56 56) u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z2145 108),(R Z7012 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4452,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1383 91),Z6092,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R Z7249 u104 104),Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨Z739,Z5082,Z739,Z739⟩,⟨(R u27 Z1560 27),(R (R Z6759 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R Z7744 u104 104),Z2477,Z2477⟩,Z3306⟩,⟨⟨Z926,(R (R Z5308 u56 56) u120 120),Z926,Z926⟩,⟨Z1814,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1814,Z1814⟩,Z2661,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z5432,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z6899 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,(R (R Z5848 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2198 108),(R (R Z7074 u71 71) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z666 u69 69),Z4548,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1404 27),Z6548,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u102 102),(R Z7354 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3205⟩,⟨⟨(R u8 Z795 8),Z5115,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1631,(R (R Z6784 u4 4) u68 68),Z1631,Z1631⟩,Z2568,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1033,(R (R Z5504 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u37 Z1959 37),Z6928,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2775 u56 56)⟩,⟨⟨Z488,Z4272,Z488,Z488⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z5958 u4 4) u68 68) u71 71),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),(R Z7134 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z684,(R (R Z4660 u56 56) u120 120),Z684,Z684⟩,⟨(R Z1496 u94 94),(R (R Z6725 u4 4) u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2429,(R Z7466 u104 104),Z2429,Z2429⟩,Z3251⟩,⟨⟨(R Z829 u72 72),Z5163,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6819 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2588,Z3449⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5659 u56 56) u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z6979,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u91 Z541 91),Z4363,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1358 u94 94),(R (R Z6020 u4 4) u68 68),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2290 37),Z7182,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u108 Z3092 108)⟩,⟨⟨Z712,(R (R Z5038 u56 56) u120 120),Z712,Z712⟩,⟨(R u30 Z1517 30),(R (R (R Z6744 u4 4) u68 68) u71 71),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2455,Z7643,Z2455,Z2455⟩,Z3280⟩,⟨⟨Z906,(R (R Z5188 u56 56) u120 120),Z906,Z906⟩,⟨Z1765,(R (R Z6847 u4 4) u68 68),Z1765,Z1765⟩,Z2641,Z3602⟩⟩,⟨⟨⟨Z326,Z4076,Z326,Z326⟩,⟨(R u85 Z1131 85),(R (R Z5747 u56 56) u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2154 108),Z7022,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z598 108),Z4468,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1388 91),(R Z6160 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R Z7266 u104 104),Z2342,Z2342⟩,(R u121 Z3143 121)⟩,⟨⟨Z754,Z5086,Z754,Z754⟩,⟨(R u27 Z1572 27),(R (R Z6763 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7756,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨Z930,(R (R Z5348 u56 56) u120 120),Z930,Z930⟩,⟨Z1819,(R (R Z6871 u4 4) u68 68),Z1819,Z1819⟩,Z2675,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z5439 u56 56) u120 120),Z989,Z989⟩,⟨(R u101 Z1901 101),Z6907,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z447 65),Z4180,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1213 8),(R (R Z5853 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2209,(R Z7091 u71 71),Z2209,Z2209⟩,(R u57 Z2953 57)⟩,⟨⟨Z671,(R (R Z4576 u56 56) u120 120),Z671,Z671⟩,⟨(R u91 Z1424 91),Z6564,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z7376 u104 104),Z2388,Z2388⟩,(R Z3209 u94 94)⟩,⟨⟨Z807,Z5127,Z807,Z807⟩,⟨Z1649,(R (R Z6789 u4 4) u68 68),Z1649,Z1649⟩,Z2574,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u68 68),(R (R Z5582 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1969 37),Z6940,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2779 u56 56)⟩,⟨⟨Z501,Z4288,Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5969 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2267 108),(R Z7143 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u30 Z688 30),Z4672,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1504 30),(R (R Z6729 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2433,Z7478,Z2433,Z2433⟩,Z3260⟩,⟨⟨(R u65 Z859 65),Z5172,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,(R (R Z6824 u4 4) u68 68),Z1726,Z1726⟩,Z2592,Z3496⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3863,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u30 Z1109 30),(R (R Z5683 u56 56) u120 120),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2112,Z6996,Z2112,Z2112⟩,Z2850⟩,⟨⟨(R u91 Z550 91),Z4404,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z6040,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2310 101),(R Z7194 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z721 u94 94),Z5067,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1522 30),(R (R Z6748 u4 4) u68 68),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u108 Z2462 108),(R Z7661 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3291⟩,⟨⟨Z911,Z5192,Z911,Z911⟩,⟨Z1788,(R (R Z6852 u4 4) u68 68),Z1788,Z1788⟩,Z2646,Z3614⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4096,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1140,(R (R Z5770 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u108 Z2158 108),Z7026,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u108 Z610 108),Z4496,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1392 91),(R Z6262 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2351,(R Z7271 u104 104),Z2351,Z2351⟩,Z3158⟩,⟨⟨Z766,Z5092,Z766,Z766⟩,⟨(R u91 Z1586 91),(R (R Z6769 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z7765,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩,⟨⟨Z934,Z5366,Z934,Z934⟩,⟨(R u108 Z1846 108),(R (R Z6875 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2683,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1013 u4 4),(R (R Z5450 u56 56) u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1908 37),Z6914,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z471,Z4200,Z471,Z471⟩,⟨Z1229,(R (R Z5865 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u108 Z2254 108),(R (R Z7110 u71 71) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z676,Z4600,Z676,Z676⟩,⟨(R u91 Z1428 91),(R (R Z6714 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R Z7403 u104 104),Z2403,Z2403⟩,Z3233⟩,⟨⟨Z815,Z5135,Z815,Z815⟩,⟨(R Z1653 u94 94),(R (R Z6794 u4 4) u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2580,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1070 85),Z5600,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1973 37),Z6949,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨Z508,Z4312,Z508,Z508⟩,⟨(R u30 Z1324 30),(R (R Z5984 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2271 108),(R (R Z7151 u71 71) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z698,Z4704,Z698,Z698⟩,⟨(R u30 Z1508 30),(R (R (R Z6733 u4 4) u68 68) u71 71),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2438,Z7502,Z2438,Z2438⟩,Z3265⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5177,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1736,(R (R Z6828 u4 4) u68 68),Z1736,Z1736⟩,Z2616,Z3564⟩⟩,⟨⟨⟨Z272,Z3875,Z272,Z272⟩,⟨(R u30 Z1113 30),(R (R Z5698 u56 56) u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2137,Z7004,Z2137,Z2137⟩,(R Z2855 u120 120)⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨(R u91 Z1379 91),Z6080,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),(R Z7207 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z726,Z5072,Z726,Z726⟩,⟨(R u30 Z1526 30),(R (R Z6754 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u108 Z2468 108),(R Z7665 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3297⟩,⟨⟨Z921,Z5261,Z921,Z921⟩,⟨Z1801,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1801,Z1801⟩,Z2651,Z3632⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4116,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u85 Z1175 85),(R (R Z5803 u56 56) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2162,(R Z7037 u71 71),Z2162,Z2162⟩,(R u121 Z2941 121)⟩,⟨⟨Z640,Z4512,Z640,Z640⟩,⟨(R u27 Z1396 27),Z6332,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z7286,Z2361,Z2361⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z775 u71 71),Z5100,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1596 91),(R (R Z6774 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,(R Z7806 u104 104),Z2553,Z2553⟩,Z3339⟩,⟨⟨(R u27 Z945 27),(R (R Z5399 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6880 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2693,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R (R Z5413 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z6896 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1187 85),Z5841,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2194 u44 44),(R (R Z7060 u71 71) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z2946⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨(R u27 Z1401 27),Z6536,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z7333,Z2374,Z2374⟩,Z3196⟩,⟨⟨(R u8 Z788 8),(R (R Z5111 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1621 30),(R (R Z6779 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2563,Z7839,Z2563,Z2563⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1026,(R (R Z5495 u56 56) u120 120),Z1026,Z1026⟩,⟨(R u37 Z1913 37),Z6922,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2762⟩,⟨⟨Z482,Z4252,Z482,Z482⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5955 u4 4) u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2260 108),(R (R Z7129 u71 71) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u30 Z681 30),Z4652,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R Z1473 u21 21),(R (R Z6721 u4 4) u68 68),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2418,(R Z7445 u104 104),Z2418,Z2418⟩,Z3245⟩,⟨⟨Z826,Z5159,Z826,Z826⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6803 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2585,Z3445⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5637,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6976,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,Z2824⟩,⟨⟨(R u27 Z518 27),Z4352,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1354 u94 94),(R (R Z6014 u4 4) u68 68),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2278 37),Z7176,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3076 u44 44)⟩,⟨⟨Z706,Z4728,Z706,Z706⟩,⟨(R u30 Z1513 30),(R (R (R (R Z6740 u4 4) u68 68) u71 71) u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2449,(R Z7541 u104 104),Z2449,Z2449⟩,Z3274⟩,⟨⟨Z901,(R (R Z5183 u56 56) u120 120),Z901,Z901⟩,⟨(R Z1761 u102 102),(R (R Z6844 u4 4) u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2630,Z3589⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4056,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1125 85),(R (R Z5734 u56 56) u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2147 108),(R Z7013 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4456 u56 56) u120 120),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1384 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2330,Z7251,Z2330,Z2330⟩,(R u121 Z3137 121)⟩,⟨⟨Z749,Z5083,Z749,Z749⟩,⟨(R u27 Z1564 27),(R (R Z6760 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2480 108),(R Z7745 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3309⟩,⟨⟨Z927,(R (R Z5309 u56 56) u120 120),Z927,Z927⟩,⟨Z1815,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1815,Z1815⟩,Z2662,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5433,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6901,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1207 8),(R (R Z5849 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2201 108),(R Z7083 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z668 u69 69),Z4552,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1421 91),Z6552,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u102 102),(R Z7371 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u8 Z797 8),Z5116,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1640,(R (R (R Z6785 u4 4) u68 68) u104 104),Z1640,Z1640⟩,Z2570,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u68 68),(R (R Z5505 u56 56) u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1960 37),Z6934,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2776 u56 56)⟩,⟨⟨Z497,Z4276,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z5959 u4 4) u68 68) u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2264 108),(R Z7135 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u30 Z685 30),Z4664,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1501 30),(R (R Z6726 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2430,(R Z7467 u104 104),Z2430,Z2430⟩,Z3257⟩,⟨⟨Z830,Z5165,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6820 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2589,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5668 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z6980,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u91 Z544 91),Z4380,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),(R (R Z6028 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),Z7183,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u108 Z3094 108)⟩,⟨⟨Z715,Z5063,Z715,Z715⟩,⟨(R u30 Z1518 30),(R (R (R Z6745 u4 4) u68 68) u71 71),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2458 u44 44),(R Z7644 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3283⟩,⟨⟨Z907,(R (R Z5189 u56 56) u120 120),Z907,Z907⟩,⟨Z1773,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1773,Z1773⟩,Z2642,Z3603⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4080,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1133,(R (R Z5748 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u108 Z2155 108),Z7023,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z603,Z4472,Z603,Z603⟩,⟨(R u91 Z1389 91),Z6194,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,(R Z7267 u104 104),Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z757,Z5089,Z757,Z757⟩,⟨(R u91 Z1580 91),(R (R Z6764 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z7758,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3314 u120 120)⟩,⟨⟨Z931,Z5350,Z931,Z931⟩,⟨Z1821,(R (R Z6872 u4 4) u68 68),Z1821,Z1821⟩,Z2676,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z5441,Z1002,Z1002⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6909 u104 104),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1215 8),(R (R Z5857 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2222,(R Z7092 u71 71),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨Z672,Z4584,Z672,Z672⟩,⟨(R u91 Z1425 91),(R Z6606 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z7384,Z2389,Z2389⟩,(R Z3210 u94 94)⟩,⟨⟨Z809,Z5128,Z809,Z809⟩,⟨Z1650,(R (R Z6790 u4 4) u68 68),Z1650,Z1650⟩,Z2577,Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u68 68),(R (R Z5583 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1970 37),Z6942,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2784⟩,⟨⟨Z504,Z4292,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5970 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7144 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z689,(R (R Z4680 u56 56) u120 120),Z689,Z689⟩,⟨(R u30 Z1505 30),(R (R Z6730 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2434,Z7481,Z2434,Z2434⟩,Z3262⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z5174 u56 56) u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1733,(R (R Z6825 u4 4) u68 68),Z1733,Z1733⟩,Z2593,Z3509⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1110 30),(R (R Z5689 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2117,Z6997,Z2117,Z2117⟩,Z2852⟩,⟨⟨(R u91 Z555 91),(R (R Z4408 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1374 27),Z6044,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2311 101),Z7196,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u108 Z3098 108)⟩,⟨⟨(R Z722 u94 94),(R (R Z5069 u56 56) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1523 30),(R (R Z6749 u4 4) u68 68),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2464,(R Z7662 u104 104),Z2464,Z2464⟩,Z3293⟩,⟨⟨Z914,Z5216,Z914,Z914⟩,⟨Z1791,(R (R Z6853 u4 4) u68 68),Z1791,Z1791⟩,Z2647,Z3616⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4104,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1147 u94 94),(R (R Z5775 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2159 108),Z7030,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z612 u68 68),(R (R Z4500 u56 56) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1393 91),(R Z6318 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2353,Z7279,Z2353,Z2353⟩,Z3172⟩,⟨⟨(R Z771 u71 71),Z5095,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1590 91),(R (R Z6770 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z7767,Z2537,Z2537⟩,Z3319⟩,⟨⟨Z935,Z5370,Z935,Z935⟩,⟨Z1847,(R (R Z6876 u4 4) u68 68),Z1847,Z1847⟩,Z2687,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u4 4),(R (R Z5460 u56 56) u120 120),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1909 37),Z6915,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z475,Z4212,Z475,Z475⟩,⟨Z1232,(R (R Z5870 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2255 108),(R Z7112 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u30 Z677 30),(R (R Z4608 u56 56) u120 120),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1429 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,Z7424,Z2404,Z2404⟩,Z3234⟩,⟨⟨Z819,(R (R Z5144 u56 56) u120 120),Z819,Z819⟩,⟨(R Z1654 u94 94),(R (R Z6796 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2581,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1073 85),(R (R Z5604 u56 56) u120 120),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1974 37),(R Z6951 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨Z509,Z4319,Z509,Z509⟩,⟨Z1331,(R (R Z5990 u4 4) u68 68),Z1331,Z1331⟩,⟨(R u108 Z2272 108),(R Z7161 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3052⟩,⟨⟨Z699,(R (R Z4712 u56 56) u120 120),Z699,Z699⟩,⟨(R u30 Z1509 30),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2439,(R Z7504 u104 104),Z2439,Z2439⟩,Z3267⟩,⟨⟨Z883,Z5178,Z883,Z883⟩,⟨Z1737,(R (R Z6839 u4 4) u68 68),Z1737,Z1737⟩,Z2621,Z3568⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3880,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,(R (R Z5702 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2139 u44 44),Z7008,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4428,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),Z6084,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z7230 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z728,Z5073,Z728,Z728⟩,⟨(R u27 Z1554 27),(R (R Z6755 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z7685,Z2471,Z2471⟩,Z3300⟩,⟨⟨Z922,Z5297,Z922,Z922⟩,⟨Z1808,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1808,Z1808⟩,Z2655,Z3633⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4120,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u85 Z1176 85),Z5805,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2163,(R Z7041 u71 71),Z2163,Z2163⟩,(R u121 Z2942 121)⟩,⟨⟨Z642,Z4516,Z642,Z642⟩,⟨(R u27 Z1397 27),Z6340,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2362,Z7297,Z2362,Z2362⟩,Z3186⟩,⟨⟨(R Z776 u71 71),Z5101,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1597 91),(R (R Z6775 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,(R Z7807 u104 104),Z2554,Z2554⟩,Z3372⟩,⟨⟨(R u27 Z954 27),Z5401,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1873 37),(R (R Z6882 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2694 u120 120),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R (R Z5414 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1888 37),(R Z6897 u71 71),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2700⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1189 85),(R (R Z5843 u56 56) u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2195 u44 44),(R Z7062 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z660,(R (R Z4540 u56 56) u120 120),Z660,Z660⟩,⟨(R u27 Z1402 27),(R Z6538 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),(R Z7335 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3198⟩,⟨⟨(R u8 Z791 8),Z5112,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1622 30),(R (R Z6781 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2564,Z7847,Z2564,Z2564⟩,Z3380⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1028,(R (R Z5499 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u37 Z1914 37),(R Z6924 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2771⟩,⟨⟨Z484,Z4256,Z484,Z484⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5956 u4 4) u68 68),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2261 108),(R Z7132 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z682,(R (R Z4657 u56 56) u120 120),Z682,Z682⟩,⟨(R u85 Z1487 85),(R (R Z6722 u4 4) u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2420,(R Z7462 u104 104),Z2420,Z2420⟩,Z3246⟩,⟨⟨(R Z827 u72 72),(R (R Z5161 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6804 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2586,Z3446⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5639 u56 56) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u8 Z2029 8),Z6977,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u27 Z522 27),(R (R Z4355 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1355 u94 94),(R (R Z6016 u4 4) u68 68),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2285 37),Z7178,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3077 u44 44)⟩,⟨⟨Z708,Z4732,Z708,Z708⟩,⟨(R u30 Z1514 30),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2450,(R Z7542 u104 104),Z2450,Z2450⟩,Z3276⟩,⟨⟨Z904,Z5184,Z904,Z904⟩,⟨Z1762,(R (R Z6845 u4 4) u68 68),Z1762,Z1762⟩,Z2632,Z3593⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4060,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u85 Z1127 85),(R (R Z5739 u56 56) u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2148,(R Z7014 u104 104),Z2148,Z2148⟩,(R u57 Z2929 57)⟩,⟨⟨Z592,Z4460,Z592,Z592⟩,⟨(R u91 Z1385 91),(R Z6148 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z7252,Z2336,Z2336⟩,(R u121 Z3138 121)⟩,⟨⟨Z751,(R (R Z5084 u56 56) u120 120),Z751,Z751⟩,⟨(R u27 Z1566 27),(R (R Z6761 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u104 104),(R Z7747 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3311 u120 120)⟩,⟨⟨Z928,Z5314,Z928,Z928⟩,⟨Z1817,(R (R Z6869 u4 4) u68 68),Z1817,Z1817⟩,Z2663,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z5437,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z6902,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z441 65),Z4172,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1209 8),Z5850,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2203 108),(R Z7085 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z669 u69 69),Z4556,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1422 91),Z6554,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u102 102),(R Z7373 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3207 u94 94)⟩,⟨⟨Z804,Z5120,Z804,Z804⟩,⟨Z1641,(R (R Z6787 u4 4) u68 68),Z1641,Z1641⟩,Z2571,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,Z5508,Z1037,Z1037⟩,⟨(R u37 Z1961 37),Z6936,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2777 u56 56)⟩,⟨⟨Z498,Z4280,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z5960 u4 4) u68 68) u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),(R Z7140 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z686,Z4668,Z686,Z686⟩,⟨(R u30 Z1502 30),(R (R Z6727 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2431,Z7474,Z2431,Z2431⟩,Z3258⟩,⟨⟨(R u1 Z833 1),(R (R Z5168 u56 56) u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2590,Z3491⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3861,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u30 Z1106 30),Z5670,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2096 121),(R Z6993 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2843⟩,⟨⟨(R u91 Z546 91),Z4384,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),(R Z6032 u71 71),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z7190,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u108 Z3095 108)⟩,⟨⟨(R Z718 u94 94),Z5065,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1519 30),(R (R (R Z6746 u4 4) u68 68) u71 71),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2460 u44 44),Z7650,(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R Z3285 u56 56)⟩,⟨⟨Z908,Z5190,Z908,Z908⟩,⟨Z1786,(R (R Z6850 u4 4) u68 68),Z1786,Z1786⟩,Z2644,Z3604⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4084,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1134,(R (R Z5749 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u108 Z2156 108),Z7024,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u108 Z604 108),Z4480,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1390 91),(R Z6202 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R Z7268 u104 104),Z2348,Z2348⟩,(R u121 Z3150 121)⟩,⟨⟨Z760,Z5090,Z760,Z760⟩,⟨(R u91 Z1584 91),(R (R Z6765 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z7762,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3315 u120 120)⟩,⟨⟨Z932,(R (R Z5359 u56 56) u120 120),Z932,Z932⟩,⟨Z1824,(R (R Z6873 u4 4) u68 68),Z1824,Z1824⟩,Z2677,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1011,Z5442,Z1011,Z1011⟩,⟨(R u37 Z1906 37),Z6911,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u101 Z2738 101)⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R u8 Z1218 8),(R (R Z5858 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2250 108),(R Z7108 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u30 Z674 30),Z4588,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1426 91),Z6700,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z7385,Z2392,Z2392⟩,Z3211⟩,⟨⟨Z810,Z5132,Z810,Z810⟩,⟨Z1651,(R (R Z6791 u4 4) u68 68),Z1651,Z1651⟩,Z2578,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u68 68),Z5587,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1971 37),Z6943,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2797⟩,⟨⟨Z506,(R (R Z4300 u56 56) u120 120),Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5974 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2269 108),(R (R Z7149 u71 71) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u30 Z690 30),Z4688,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1506 30),(R (R (R Z6731 u4 4) u68 68) u71 71),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2435,Z7482,Z2435,Z2435⟩,Z3263⟩,⟨⟨(R u65 Z866 65),Z5175,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1734,(R (R Z6826 u4 4) u68 68),Z1734,Z1734⟩,Z2594,Z3512⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1111,Z5691,Z1111,Z1111⟩,⟨Z2126,Z6998,Z2126,Z2126⟩,(R Z2853 u120 120)⟩,⟨⟨(R u91 Z557 91),Z4412,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R Z6070 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z7198,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3100⟩,⟨⟨(R Z723 u94 94),Z5070,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1524 30),(R (R Z6750 u4 4) u68 68),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2465,(R Z7663 u104 104),Z2465,Z2465⟩,Z3294⟩,⟨⟨Z918,(R (R Z5254 u56 56) u120 120),Z918,Z918⟩,⟨Z1797,(R (R Z6854 u4 4) u68 68),Z1797,Z1797⟩,Z2649,Z3619⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z4108 u56 56) u120 120),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1148,(R (R Z5779 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2160,Z7031,Z2160,Z2160⟩,(R u121 Z2939 121)⟩,⟨⟨Z618,Z4504,Z618,Z618⟩,⟨Z1394,(R Z6320 u104 104),Z1394,Z1394⟩,⟨Z2354,Z7280,Z2354,Z2354⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z772 u71 71),Z5096,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1591 91),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R Z7803 u104 104),Z2541,Z2541⟩,Z3321⟩,⟨⟨Z936,Z5372,Z936,Z936⟩,⟨(R u108 Z1852 108),(R (R Z6877 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2688,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1015 u4 4),Z5463,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1910 37),Z6916,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z478,Z4216,Z478,Z478⟩,⟨Z1238,(R (R Z5871 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u108 Z2256 108),(R Z7114 u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z678,Z4620,Z678,Z678⟩,⟨(R u91 Z1430 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,Z7425,Z2406,Z2406⟩,Z3239⟩,⟨⟨Z822,Z5147,Z822,Z822⟩,⟨(R Z1655 u94 94),(R (R (R Z6798 u4 4) u68 68) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2582,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1077 85),Z5607,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1995 101),Z6956,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2804 u102 102)⟩,⟨⟨Z510,Z4320,Z510,Z510⟩,⟨Z1347,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1347,Z1347⟩,⟨(R u108 Z2274 108),(R Z7164 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z701,(R (R Z4716 u56 56) u120 120),Z701,Z701⟩,⟨(R u30 Z1510 30),(R (R (R Z6736 u4 4) u68 68) u71 71),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2443,Z7509,Z2443,Z2443⟩,Z3268⟩,⟨⟨Z894,(R (R Z5179 u56 56) u120 120),Z894,Z894⟩,⟨Z1758,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1758,Z1758⟩,Z2623,Z3570⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3881,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1115 30),(R (R Z5703 u56 56) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2143 u44 44),(R Z7010 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z588 u44 44),Z4432,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z6086,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z7232,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z733,Z5076,Z733,Z733⟩,⟨(R u27 Z1558 27),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2473 108),(R Z7742 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3302⟩,⟨⟨Z924,(R (R Z5299 u56 56) u120 120),Z924,Z924⟩,⟨Z1812,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1812,Z1812⟩,Z2656,Z3635⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4128,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1178 85),(R (R Z5812 u56 56) u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2168,(R Z7047 u71 71),Z2168,Z2168⟩,(R u121 Z2943 121)⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨(R u27 Z1398 27),(R Z6370 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,Z7301,Z2365,Z2365⟩,Z3187⟩,⟨⟨Z777,Z5105,Z777,Z777⟩,⟨(R u91 Z1598 91),(R (R Z6776 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2556,(R Z7809 u104 104),Z2556,Z2556⟩,Z3373⟩,⟨⟨(R u91 Z964 91),(R (R Z5404 u56 56) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1876 37),(R Z6889 u71 71),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z2695 u120 120),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26654 ok26654)
