import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s32417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8117414159328276348964) (lf 57349)) (node (lf 99517145063587) (lf 1117015865977405536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119008) (lf 7084360466799689891884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608413863) (lf 15570722920) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 122891) (lf 3227993) (lf 9445804944504986124382) (lf 122891)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9150539925943575281722) (lf 1958095) (lf 1958095)) (node (lf 16980484269) (lf 108860778528776) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 1144019866924613660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 9298122900026426048596) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 8117459182130410602508) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 1135014320024813612) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 9371720700947792756776) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 12013633548) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 9932832788) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3490077) (lf 108864268189756) (lf 1335443)) (node (lf 8412526037914533249156) (lf 900803493189877784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 130853897093208) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 113261375774854) (lf 3440993) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915460010125) (lf 774711497837576220) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 9298059838636526469184) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 7305550241306580729868) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929289) (lf 107214061027356) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 1144031961552699420) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 9371954913417183887446) (lf 14832853147) (lf 14832853147)) (node (lf 70926621024345) (lf 6936669404126758780942) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 122606218076303) (lf 1008913530995081268) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 7084387486198430908456) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537184) (lf 9530433550) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881521099734106302) (lf 7305757414586021543962) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 738671712145571973) (lf 3506485) (lf 14764703832) (lf 738671712145571973)) (node (lf 8486285992611741450374) (lf 7822194189957278826520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 9298167914032467279916) (lf 876611) (lf 876611)) (node (lf 16712016073) (lf 6936606350433440595976) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 4362461229) (lf 864785690750451740) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206549) (lf 9298185939426093072448) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 693631314334793740) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 878307491057238046) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 6420223629252828135454) (lf 16711622837) (lf 16711622837)) (node (lf 105181121517887267174711324) (lf 9372081023002843512934) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389615675) (lf 108861181181966) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830105) (lf 963877535526600768) (lf 2214830105) (lf 2214830105)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 12013748250) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421270592) (lf 8191345245313766752282) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 4899151881) (lf 3211591) (lf 140753058660456) (lf 4899151881)) (node (lf 1044936279962468516) (lf 9371810764144247308312) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241755149) (lf 9150593962542034059310) (lf 6241755149) (lf 6241755149)) (node (lf 2056427) (lf 8117261021547782684680) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 864790088797028380) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 9371909869724328706120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 8707601870102859120652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 963877533915988008) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393243) (lf 7896161313535881281566) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 999897532694511624) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 5903651739295679725588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453079192) (lf 1008922877850550356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8657575999) (lf 9298167911833444024360) (lf 8657575999) (lf 8657575999)) (node (lf 134706081112293) (lf 1062947929088426016) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 130852622024736) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155655) (lf 3227925) (lf 120957285662756) (lf 155655)) (node (lf 99517413531813) (lf 1117018065000661092) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 7084387488397454164012) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 15973376110) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017453136196747268) (lf 3244381) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094009357) (lf 9372062965723380514840) (lf 4094009357) (lf 4094009357)) (node (lf 13893165199) (lf 9150548933142830039098) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 127552476479496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1035937872303685660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426767385) (lf 9150593983432754987092) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547829) (lf 990868890010189836) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798350) (lf 963877534318641198) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311917) (lf 8412499016312405999656) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 135799081992204) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 129752305074196) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3195173) (lf 127555966140476) (lf 872488965)) (node (lf 3154452519) (lf 6641584554839210524696) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745223) (lf 9150485875051465343020) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257893) (lf 1112518865097424988) (lf 15638257893) (lf 15638257893))) (node (node (lf 122893) (lf 3391845) (lf 122893) (lf 122893)) (node (lf 1062952877763625100) (lf 864783491727163420) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 8486457142587358347328) (lf 14698602707) (lf 14698602707)) (node (lf 17248936169) (lf 8559928838321111941132) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715631349897) (lf 109964249595932) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 9372081014206750490710) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950812216) (lf 8707556835206096961550) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 1135014320561684532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 9297996775047603634216) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 1062947927880466446) (lf 15101321437) (lf 15101321437)) (node (lf 2105473) (lf 8781496940485470027802) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 15972810840) (lf 9597689991)) (node (lf 7046766629) (lf 9297933715856727310360) (lf 7046766629) (lf 7046766629)) (node (lf 1679555) (lf 9150620983040286703660) (lf 1679555) (lf 1679555)) (node (lf 9150634525732254580904) (lf 8117197971152999383048) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 532527) (lf 1026915279751708700) (lf 532527) (lf 532527)) (node (lf 134154714497172) (lf 9372062987713613070400) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007251) (lf 6936696424625011425292) (lf 2007251) (lf 2007251))) (node (node (lf 119859250946194) (lf 1035935127282958366) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416524441) (lf 9297915704756752678942) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 806222407751811080) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 127552879132686) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293661) (lf 1116999922857476160) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 8412670153098246389800) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 1062947928685772826) (lf 15504007331) (lf 15504007331)) (node (lf 17249067261) (lf 9445804907121590779930) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 1044943972181147718) (lf 110511187370119)) (node (lf 11745468579) (lf 9150485864056349065240) (lf 11745468579) (lf 11745468579)) (node (lf 1679501) (lf 7822284277342989189172) (lf 1679501) (lf 1679501)) (node (lf 13429720636300764741676) (lf 6936696422425988169736) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 1008908577555300380) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 9371954905720602493000) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131093) (lf 846753701665669132) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521677) (lf 1035935127954047016) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 8265105202209998159902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 1062947927477813256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768189) (lf 8117261028144852451348) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15235063971) (lf 1135023667417153620) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 9298185926231953539112) (lf 8657575969) (lf 8657575969)) (node (lf 1099008067021611234) (lf 1062947929356861476) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17248821441) (lf 8560181050895361425440) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548899) (lf 3490073) (lf 130852890460196) (lf 548899)) (node (lf 125905424130181) (lf 1135033563021803622) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768226848834) (lf 9297996777246626889772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755045) (lf 135802974306374) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13691617421) (lf 3162463) (lf 13691617421) (lf 13691617421)) (node (lf 59926403915789) (lf 837756396002066460) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695945) (lf 9298167921729048674362) (lf 1695945) (lf 1695945)) (node (lf 13503584176538181550126) (lf 1152996279988191240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84626873552489231146975240) (lf 1026927927625547800) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515671) (lf 963886874261880860) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297449857048) (lf 9150611997831264501844) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 974951) (lf 8707854071681992327180) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 1116999921649516590) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 6862999535715749363752) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 1112516660705427468) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 1153002877057957908) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 990895278289256508) (lf 2483134469)) (node (lf 11745435815) (lf 7822176175558769311768) (lf 11745435815) (lf 11745435815)) (node (lf 1477237858288345096) (lf 9150539918246993887276) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 15638257865) (lf 1062971569863491678) (lf 15638257865) (lf 15638257865))) (node (node (lf 270349) (lf 3408231) (lf 270349) (lf 270349)) (node (lf 16040452263) (lf 1026913080728420380) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8265105220901695832128) (lf 1744981) (lf 1744981)) (node (lf 1941737) (lf 6936642381429482881036) (lf 1941737) (lf 1941737))) (node (node (lf 828746454143238280) (lf 125357412614172) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 1135032458745249820) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 9298194964217533874272) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284712) (lf 7305631307199385174030) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671898730668) (lf 8412580081105698816040) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15101321377) (lf 12013699092) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808609) (lf 122056126218266) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 129757136912476) (lf 10134610055)) (node (lf 92919941079177) (lf 9297996766251510611992) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 8264979110216524578862) (lf 1794255) (lf 1794255)) (node (lf 8255283307) (lf 6936615357632695353352) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532521) (lf 1144008871808172060) (lf 532521) (lf 532521)) (node (lf 52232775721031) (lf 8412670170690432434248) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 774711499381112872) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051482) (lf 9150359766565317345310) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1008927827197329612) (lf 806234502379896840) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816699) (lf 990869989521817614) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092321) (lf 963880284506996808) (lf 6510092321) (lf 6510092321)) (node (lf 17114341567) (lf 8265105207707556298792) (lf 17114341567) (lf 17114341567)) (node (lf 64328745951333) (lf 12013797408) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358969537) (lf 846764696781946912) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 999920069864292440) (lf 110512261243017)) (node (lf 12550791331) (lf 8265096191712208519192) (lf 12550791331) (lf 12550791331)) (node (lf 6375989319) (lf 7896161325630509187124) (lf 6375989319) (lf 6375989319)) (node (lf 16980484331) (lf 6936714436824497684488) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 1135009369000722460) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 9150620998433449492552) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566517) (lf 9395961868) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 878297596391964716) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 9372062969021915398174) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 1112467182681440268) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 87970862596116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 1026938375871692886) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 9371981909726180720680) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 1112510066856788028) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 1071944679627096096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1062939679261392932) (lf 1597573)) (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 8265006130714777223212) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500754985) (lf 1153030368271532102) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044522893318) (lf 3293535) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218149) (lf 1026907583170199580) (lf 15906218149) (lf 15906218149)) (node (lf 1843405) (lf 7822320312737077985344) (lf 1843405) (lf 1843405)) (node (lf 16040943791) (lf 5682236762817187397644) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252200188107210760) (lf 1144021517937393688) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466519) (lf 1117009263874179100) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 8412724221582542372950) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 5903624714399380570126) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 878307492533633076) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187757) (lf 8412526037910170271784) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313305) (lf 1153019920293822476) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711704186634616894) (lf 720660608680460314) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 127556637229126) (lf 11074084997)) (node (lf 15503515811) (lf 9150341748868272947224) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 9150548925446248644652) (lf 15638012041) (lf 15638012041)) (node (lf 15638241481) (lf 1062977067421630568) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 1144006672784883740) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711230546) (lf 8486511185782886891584) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007733) (lf 9445399575458545303564) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 139651063988252) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 1144040757645852700) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 9372081019704308629600) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 8560009904213916385294) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846489) (lf 1135014320964337722) (lf 2214846489) (lf 2214846489)) (node (lf 4362592315) (lf 7822320299542938452008) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 1112518860265586708) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 140747824168986) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 129757271130206) (lf 13356032135)) (node (lf 128105521160357) (lf 8265006119719660945432) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 8265096203806836424750) (lf 1925339) (lf 1925339)) (node (lf 1941739) (lf 81372987424776) (lf 1941739) (lf 1941739))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482931) (lf 1026916379263352860) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 8265105225299742343240) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 6936714439023520940044) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069845) (lf 878304193193394216) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819341499) (lf 8264979101420431556638) (lf 12819341499) (lf 12819341499)) (node (lf 1135030266232471756) (lf 891811141637423112) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889607277) (lf 8560280120191559106574) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454617) (lf 1117002671837872200) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 9298122875837170237480) (lf 12819226783) (lf 12819226783)) (node (lf 13134604255219359170596) (lf 1112510064977739808) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304224751841) (lf 120957017227296) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7379454317793297612932) (lf 3391829) (lf 1153043558988234840) (lf 7379454317793297612932)) (node (lf 128654538801314) (lf 8412679151501408124952) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989263) (lf 9371846811632964010042) (lf 6375989263) (lf 6375989263)) (node (lf 16980484325) (lf 7305757404690416893960) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671562903) (lf 3211649) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 1008911876090232860) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 9372081006510169096264) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663781805736280076) (lf 1008913530458210348) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 8264916056523206393896) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 1112477078286237708) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224522429) (lf 9445471637450629873684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044227608610) (lf 1144031961552699403) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695649) (lf 8264925065921484406828) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 2023512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 8707854082677108604960) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 8707709969688055742500) (lf 155653)) (node (lf 125905424130211) (lf 1135030264486920288) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620096901280) (lf 9150395803058917769260) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407143297191) (lf 16577790056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3277145) (lf 221195) (lf 221195)) (node (lf 4094009381) (lf 9298167903037351002136) (lf 4094009381) (lf 4094009381)) (node (lf 1695887) (lf 9298113878533520130106) (lf 1695887) (lf 1695887)) (node (lf 9298226494919463764140) (lf 9127526408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546503) (lf 878297595049787416) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 954873077803057180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 9371909876321398472788) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549845) (lf 8191246158425383026700) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 1144021519279570988) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 6862972514117985091624) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 16577036300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 120956211920916) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3522845) (lf 12617187388) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954846689523630104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 9371810775139363586092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 140749501890648) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113261375897743) (lf 3490145) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304812884133) (lf 783718697226534940) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 9371846814931498893376) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 639588118806249484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954912905) (lf 107214463729692) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023591) (lf 1026943867054456860) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 9150621006130030886998) (lf 14967070931) (lf 14967070931)) (node (lf 66527500640313) (lf 84671925010446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218043535) (lf 1026927929504596020) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 7822257249148155150376) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450695200) (lf 16577052686) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881521099733975230) (lf 846761398247063578) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3522869) (lf 14898937944) (lf 1105927)) (node (lf 1384489) (lf 7895981166252251250712) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 9371954890327439704108) (lf 876635) (lf 876635)) (node (lf 16712016041) (lf 76974940848136) (lf 16712016041) (lf 16712016041))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 385069) (lf 954857684640038940) (lf 385069) (lf 385069)) (node (lf 134155184283858) (lf 9298194946625347829824) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 8117261023746805940236) (lf 2023669) (lf 2023669))) (node (node (lf 102265185853586) (lf 954870333990141982) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526441) (lf 6862945487022662680606) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715324264476) (lf 9372081032898448162936) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8523833403) (lf 9530179598) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342732825) (lf 1008913531800387648) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 16577151002) (lf 15772459235) (lf 15772459235)) (node (lf 14167680482238152835136) (lf 8560280126788628873242) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 4899282953) (lf 3227975) (lf 130857722298476) (lf 4899282953)) (node (lf 1044928033423917192) (lf 7822320290746845429784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315496973) (lf 9372062977818008420398) (lf 7315496973) (lf 7315496973)) (node (lf 1941613) (lf 8559982879317617229832) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1135006070465789980) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 8486511190180933402696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 1008898681950724136) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325083) (lf 8265096195010743402526) (lf 12819325083) (lf 12819325083)) (node (lf 69825364418591) (lf 1112511162878771208) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 6936669407425293664276) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123158188531864) (lf 1026937276360065108) (lf 123158188531864) (lf 123158188531864)) (node (lf 4362575905) (lf 9371954888128416448552) (lf 4362575905) (lf 4362575905)) (node (lf 130307766132901) (lf 1112518861070893088) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249018081) (lf 140748226822176) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286727) (lf 3277077) (lf 122056797306916) (lf 286727)) (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 7822257251347178405932) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 16577839214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11543879812) (lf 3277149) (lf 11543879812) (lf 11543879812)) (node (lf 7315365933) (lf 9372080980121890029592) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 8412724206189379584058) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 129751499767816) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 48930482233365) (lf 954870333587488792) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515699) (lf 1117002666804314140) (lf 1515699) (lf 1515699)) (node (lf 103972048137830297584173128) (lf 9298167936022699835476) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16443416757) (lf 1152998479011446796) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 1008901980485607470) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 1112510063635562508) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 130851816718356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 129754989428796) (lf 1409359877)) (node (lf 6912548903) (lf 6862945483724127797272) (lf 6912548903) (lf 6912548903)) (node (lf 48933166964745) (lf 9371846803936382615596) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 1071977669606621276) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 122889) (lf 3457381) (lf 122889) (lf 122889)) (node (lf 1433647) (lf 900812289282998300) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150539929242110165056) (lf 14430134419) (lf 14430134419)) (node (lf 1958121) (lf 9445372553860781031436) (lf 1958121) (lf 1958121))) (node (node (lf 6789122479188201341064) (lf 116561319460892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 1144037459110920220) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 9150612004428334268512) (lf 16846119067) (lf 16846119067)) (node (lf 113643491687329514818043960) (lf 9445426598155821203470) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104918) (lf 1144021519816441908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864795044787683500) (lf 9371783751342576058408) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 141302345490653) (lf 1153019920428040206) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841401) (lf 108861986488346) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 17180917848) (lf 10134560903)) (node (lf 57727112224777) (lf 9371720692151699734552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 9298276000423524368428) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 8190984947447971807240) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362444841) (lf 1035922479140667420) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 87970325725196) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 1116999920575774750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 7822194193255813709854) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 806229004821676040) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 129751902421006) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346521) (lf 1135014321366990912) (lf 4362346521) (lf 4362346521)) (node (lf 12953575611) (lf 9150539916047970631720) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 1112479278651703328) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 6936714450018637217824) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 92919001325701) (lf 3457353) (lf 8707854103567829532742) (lf 92919001325701)) (node (lf 12550791341) (lf 9298059816646293913624) (lf 12550791341) (lf 12550791341)) (node (lf 15906611405) (lf 9298023803242437673012) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845393964) (lf 87970057289736) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447589) (lf 1026922976333217820) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603545) (lf 8486529204579442917448) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131061) (lf 8117414146134136815628) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384602653) (lf 1116999921246863400) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 8412724190796216795166) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 1071955126732570632) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180253) (lf 9445426601454356086804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 9371972902526925963304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041039229092) (lf 1153019921904435236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506747171569856) (lf 990879885126467616) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 140748495257636) (lf 1106053)) (node (lf 99517413499013) (lf 1144040762276560998) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 7379562415175108132908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 990900781685899334) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112161729912964) (lf 3211615) (lf 112161729912964) (lf 112161729912964)) (node (lf 59927477723149) (lf 954849988058529820) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843407) (lf 9371954898024021098554) (lf 1843407) (lf 1843407)) (node (lf 110621361574202983892762670) (lf 8191345235418162102280) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84628054144109948558278664) (lf 1035935126880305176) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 2023609) (lf 1008922871206674460) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 9298185950421209350228) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 9445723834631716569100) (lf 974935) (lf 974935))) (node (node (lf 88521357582479) (lf 1135014320159031342) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 7084360464600666636328) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329689) (lf 1062947927746248716) (lf 70925010329689) (lf 70925010329689)) (node (lf 69827243663455) (lf 9445723839029763080212) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 13288276038) (lf 2483200005)) (node (lf 11342766215) (lf 7895963151853741735960) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 9298113870836938735660) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 1071978769118249054) (lf 15638257833) (lf 15638257833))) (node (node (lf 270345) (lf 3309929) (lf 270345) (lf 270345)) (node (lf 12819226767) (lf 1035920280117379100) (lf 12819226767) (lf 12819226767)) (node (lf 51133264076883) (lf 8486466149786613104704) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105581) (lf 81373255860236) (lf 2105581) (lf 2105581))) (node (node (lf 828750302635278472) (lf 126456924258332) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 1144039658134208540) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 9371981940512506298464) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445854497302812360888) (lf 720654011610693646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1318945) (lf 1026927929907249210) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 9150449844055423057960) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345490593) (lf 16577101844) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 127553684439066) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 130856648556636) (lf 11208351879)) (node (lf 128104447402149) (lf 7379562404179991855128) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 9150422825756193669166) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474180087848) (lf 837765192095219740) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 52232641470535) (lf 9150539933640156676168) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 878296496611885096) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751533025091634) (lf 9297933719155262193694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232520916) (lf 1112492471180820488) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 999877188910776334) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1008916280780783688) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 8412679160297501147176) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971941) (lf 16577200160) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067201) (lf 8117414157129253093408) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 756688309476966532) (lf 3260747) (lf 1044956066809086040) (lf 756688309476966532)) (node (lf 15772016803) (lf 8412670144302153367576) (lf 15772016803) (lf 15772016803)) (node (lf 7449731143) (lf 8265096207105371308084) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838675991) (lf 3441023) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 1144016568389681180) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 9371981927318366765128) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852564565) (lf 120955675049996) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 7084324435803647606824) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 806229005090111500) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719037) (lf 8117288049742616723476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29140078370853) (lf 1035945575126450262) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171361) (lf 9298275998224501112872) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611172) (lf 13289021510) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3383707) (lf 1153009474127724576) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1071946878650351652) (lf 1204359)) (node (lf 6641602578041397330052) (lf 756688302966538264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 8412580083304722071596) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273269289) (lf 120958292295768) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 1116979577059786780) (lf 12684992653) (lf 12684992653)) (node (lf 1843401) (lf 7896107289032050409536) (lf 1843401) (lf 1843401)) (node (lf 17114718439) (lf 5903597691702104670220) (lf 17114718439) (lf 17114718439))) (node (node (lf 84628054252200188107194376) (lf 107212987154460) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564839) (lf 1135023662652096540) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 8486511197877514797142) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 6936642382528994508814) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 900827139937992756) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 9150395800859894513704) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800609) (lf 846775145766289422) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358756543) (lf 8117288053041151606810) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 129755660517446) (lf 10000375941)) (node (lf 11745419399) (lf 9297915701458217795608) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 9371909854331165917228) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638241449) (lf 1153052358504087662) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 783720896249823260) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 9150593972437638709312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958563) (lf 5903651734897633214476) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 878294296917508126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1135043453861691420) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983244) (lf 9150621013826612281444) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 9445453619753585475598) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 1144021520219095098) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 8412616109902717845544) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 1071955127537877012) (lf 17248821409) (lf 17248821409)) (node (lf 70926889394241) (lf 990876586591584282) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 140752387571806) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 8412580072309605793816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398220994) (lf 8412670156396781273134) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16846282987) (lf 6051225685288554807304) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 1532083) (lf 1116988373152940060) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 8412679177889687191624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 878307491728326696) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 9150422816960100646942) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 98415418212360) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 8781641049076476379150) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105563922088088) (lf 1135017070347386952) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114325167) (lf 8412724196293774934056) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777316) (lf 1112511164489383968) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 141304224751809) (lf 122056528871456) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 900812294652502150) (lf 3490133) (lf 9445732885811436437596) (lf 900812294652502150)) (node (lf 128655344124076) (lf 8486466127796380549144) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731087) (lf 8265096210403906191418) (lf 7449731087) (lf 7449731087)) (node (lf 15906676941) (lf 846751502642413576) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893319) (lf 3309953) (lf 10268893319) (lf 10268893319)) (node (lf 6936804533563976614036) (lf 1035933474257109020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 8265105231896812109908) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114405) (lf 130851279847436) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127663781805736230924) (lf 1026927928967725100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 8412490009113151242280) (lf 33539064438813) (lf 33539064438813)) (node (lf 122609976598687) (lf 806234502648332300) (lf 122609976598687) (lf 122609976598687)) (node (lf 139104664527069) (lf 103364025614356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274378863047984037892) (lf 1144031966183538774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118368) (lf 9150368781461153497132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214755541699262988326) (lf 16577691740) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195149) (lf 8781641058972081029152) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 108862657576996) (lf 286725)) (node (lf 99517413499043) (lf 1144037463741677664) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 15839158380) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 9371954879332323426328) (lf 3020201997) (lf 3020201997)) (node (lf 14966972615) (lf 9371900854828492554298) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 1008916274136809500) (lf 466967) (lf 466967)) (node (lf 53332287234073) (lf 8412724220483030745172) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549813) (lf 8560181039900245147660) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 878307492130979886) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 7822203205952626606120) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 1112497969007476748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 122055723565076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597603) (lf 3359007) (lf 120958896275516) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1026904284635299864) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 7822320301741961707564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 999920075568562268) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130303739076749) (lf 810740295393411100) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 7896161332227578953792) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 8117206980551277395980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349909) (lf 107214866432028) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023575) (lf 1035951066443415580) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 9298194958719975735382) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943320) (lf 693632413846421518) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122608365592719) (lf 1035935128759353396) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 8264979106917989695528) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450662432) (lf 1112510063769780238) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445881518900173848766) (lf 8117414153830718210074) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 15570108504) (lf 4764803079)) (node (lf 2751782921) (lf 8412490000317058220056) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385855844362) (lf 8486529189186280128556) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15638012073) (lf 7305541231908302716936) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220629) (lf 3260783) (lf 1220629) (lf 1220629)) (node (lf 4362461225) (lf 963864884028997660) (lf 4362461225) (lf 4362461225)) (node (lf 120960574963860) (lf 9371981922920320254016) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056437) (lf 8191048000041778364428) (lf 2056437) (lf 2056437))) (node (node (lf 119857371898002) (lf 963877533244899358) (lf 119857371898002) (lf 119857371898002)) (node (lf 12953526425) (lf 7822176178857304195102) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 806221308240166920) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 120955809267726) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346525) (lf 1026927930309902400) (lf 4362346525) (lf 4362346525)) (node (lf 4228243487) (lf 7896161319033439420456) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 1112510064575086618) (lf 15369789603) (lf 15369789603)) (node (lf 14167680481138641207360) (lf 8781650062872800903194) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 79791760605869319544422404) (lf 3260743) (lf 140753327095916) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 7896107267041817853976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810637) (lf 7084387492795500675124) (lf 1810637) (lf 1810637)) (node (lf 68726792429613) (lf 8707556831907562078216) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954846693886673028) (lf 3375485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 864793387331960860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 9150593976835685220424) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 103363488743436) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521685) (lf 1008913530189774888) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845889723) (lf 9150539910550412492830) (lf 16845889723) (lf 16845889723)) (node (lf 105785658228184424664186958) (lf 1044933528968298504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658288700) (lf 84672327663636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11208532131) (lf 1035944475614822484) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 8486529186987256873000) (lf 8657575997) (lf 8657575997)) (node (lf 134705812644005) (lf 12013830180) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249018049) (lf 891800693055733792) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 127554355527716) (lf 286731)) (node (lf 125905692598437) (lf 1144039662764933220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 17181335680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13691363460) (lf 3293533) (lf 13691363460) (lf 13691363460)) (node (lf 7315234829) (lf 756691601501437980) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 8486511182484352008250) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 130851011411976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48929945329673) (lf 963877532842246168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564857) (lf 1135017065582231580) (lf 1564857) (lf 1564857)) (node (lf 103971162662587912732344344) (lf 9371954912317672259668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991351) (lf 8191345237617185357836) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 1008913530592428078) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 9297942731852075089960) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051161) (lf 1112511163147206668) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445872510601273245884) (lf 140747421515796) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 130854501072956) (lf 2483101701)) (node (lf 6912598055) (lf 7084306412609045069848) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 7896161321232462676012) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659625) (lf 1153042462899437660) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 270351) (lf 3539301) (lf 270351) (lf 270351)) (node (lf 7449468943) (lf 954855485616750620) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 9298113881832055013440) (lf 14698569875) (lf 14698569875)) (node (lf 2105583) (lf 5682263784414951669772) (lf 2105583) (lf 2105583))) (node (node (lf 720660063086346376) (lf 117660831105052) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825639465) (lf 1035953265466703900) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 9298185957018279116896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445145505848) (lf 6051252710184853962766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 878307492936286266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 7379562412976084877352) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212065) (lf 1153057303823384590) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 10335485978) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 122060555403356) (lf 11208302727)) (node (lf 7046766601) (lf 7084360455804573614104) (lf 7046766601) (lf 7046766601)) (node (lf 1925325) (lf 9372062976718496792620) (lf 1925325) (lf 1925325)) (node (lf 7449976939) (lf 9445363544462503018504) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (node (lf 368681) (lf 1116987273641295900) (lf 368681) (lf 368681)) (node (lf 134155184283796) (lf 7896161336625625464904) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056439) (lf 7305631306099873546252) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 1135014319085289502) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 7895981169550786134046) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 1112473779482869768) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 130851414065166) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509830169) (lf 1144021520621748288) (lf 6509830169) (lf 6509830169)) (node (lf 12953575599) (lf 9298113868637915480104) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 846775146974248992) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 90170691190816) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110511187370117) (lf 3162443) (lf 9445723866517553774662) (lf 110511187370117)) (node (lf 15772016813) (lf 9371846792941266337816) (lf 15772016813) (lf 15772016813)) (node (lf 14832738445) (lf 7822320306140008218676) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944442740780) (lf 7305631303900850290696) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 954862087250813060) (lf 3539325) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447573) (lf 1035930175722176540) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 9150611991234194735176) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566565) (lf 8707709956493916209164) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 9298167906335885885470) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 1153019920025387016) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 6051252713483388846100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15235080355) (lf 1008923970718318603) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421857) (lf 9150620980841263448104) (lf 106115691421857) (lf 106115691421857)) (node (lf 1062977070778040484) (lf 12617932860) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3318163) (lf 999887084515426336) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 891802892078989348) (lf 1204357)) (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 7822284272944942678060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1112510067527876678) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3244383) (lf 1171471) (lf 1171471)) (node (lf 12684992677) (lf 963857187447488540) (lf 12684992677) (lf 12684992677)) (node (lf 15101173961) (lf 9298276008120105762874) (lf 15101173961) (lf 15101173961)) (node (lf 16040943847) (lf 8560280116893024223240) (lf 16040943847) (lf 16040943847))) (node (node (lf 84628054252200188107210772) (lf 1116999920173121560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564851) (lf 1026937269984591900) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 9298276022413756923988) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 8560289126291302236172) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 1144021519413788718) (lf 122606352326807) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 7896017203845363302440) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690018337) (lf 1112518859728715788) (lf 53332690018337) (lf 53332690018337)) (node (lf 115457138711704186634747998) (lf 6936696432321592819738) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 120959567364166) (lf 9463472261)) (node (lf 15503532199) (lf 8264898033328603856920) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 8265105209906579554348) (lf 13490512009) (lf 13490512009)) (node (lf 136904835915945) (lf 1112519964743286878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1116985074618007580) (lf 16040583343) (lf 16040583343)) (node (lf 64327672078421) (lf 9150548936441364922432) (lf 64327672078421) (lf 64327672078421)) (node (lf 2105577) (lf 666609716570521612) (lf 2105577) (lf 2105577))) (node (node (lf 828750302635262088) (lf 136352529055772) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120705081) (lf 1117019159478976540) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 8117288046444081840142) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18144022470681) (lf 1035935129162006586) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671898681516) (lf 9298023796645367906344) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 891811142442729492) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 129752707727386) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 140752253354076) (lf 13355835527)) (node (lf 128104447402121) (lf 7822284261949826400280) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794243) (lf 7822320302841473335342) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 8117206978352254140424) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 954858784151683100) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 9298113886230101524552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 8560009903114404757516) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 878297596123529256) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 9371720695450234617886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520908) (lf 12013600776) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9372081034554964132026) (lf 1152999578523074574) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 1026930679290298440) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 8486466136592473571368) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777378) (lf 98417028825120) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358772929) (lf 108862389141536) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 900803497552822404) (lf 3293515) (lf 1153042459476590680) (lf 900803497552822404)) (node (lf 15772115119) (lf 9150539907251877609496) (lf 15772115119) (lf 15772115119)) (node (lf 5302181903) (lf 8412724202890844700724) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 8117306057544056471560) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 3506559) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 900825483422728220) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106505241) (lf 9298276015816687157320) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852564533) (lf 122055186694156) (lf 7852564533) (lf 7852564533))) (node (node (lf 85835946946058649289785356) (lf 900827139401121836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504365) (lf 7379472340983537303592) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 1112473779751305228) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653533) (lf 8707583860102396117012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728441) (lf 9372062974519473537064) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 16577511494) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8191345248612301635616) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3293467) (lf 8707854084876131860516) (lf 1335431)) (node (lf 8412526040113757855906) (lf 774702701744455704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 8486367059599694495788) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738633) (lf 135804450734168) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95668115988614) (lf 3342687) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906349229) (lf 1134993975837704220) (lf 15906349229) (lf 15906349229)) (node (lf 123159128408264) (lf 8265042170506912530496) (lf 123159128408264) (lf 123159128408264)) (node (lf 16040911023) (lf 6936615359831718608908) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 107213658325020) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 1144030862041055260) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 9150593984532266614870) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 81373390077966) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 9297969753449839362088) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010313249) (lf 9529876494) (lf 70925010313249) (lf 70925010313249)) (node (lf 140203773386943) (lf 90170288537626) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 130855172161606) (lf 11074117765)) (node (lf 15503581351) (lf 9371702677753190219800) (lf 15503581351) (lf 15503581351)) (node (lf 630851) (lf 8412724198492798189612) (lf 630851) (lf 630851)) (node (lf 136904835899593) (lf 5682227753418909384712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664227982) (lf 810742494416699420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623764) (lf 9298167925027583557696) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007699) (lf 6936669403027247153164) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776339) (lf 878296495940796446) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 1144050653250650140) (lf 12416622761) (lf 12416622761)) (node (lf 105180088500219139439820828) (lf 9298276032309361573990) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523849851) (lf 90169483231246) (lf 8523849851) (lf 8523849851))) (node (node (lf 4362346527) (lf 900827140743299136) (lf 4362346527) (lf 4362346527)) (node (lf 4362592287) (lf 8486403086197690269736) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 1153019920830693396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926620958785) (lf 999883785980543002) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3547567) (lf 129757942218856) (lf 1122313)) (node (lf 128105521160329) (lf 9150449835259330035736) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 9150539919346505515054) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 6936669400828223897608) (lf 1958123) (lf 1958123))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466531) (lf 1135002771930857500) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 8486466154184659615816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 7305649320498383061004) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069837) (lf 900827139132686376) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107355) (lf 7822320294045380313118) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701911) (lf 990890333439754248) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492541) (lf 9445723835731228196878) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123156108132504) (lf 1144024269602144328) (lf 123156108132504) (lf 123156108132504)) (node (lf 17114325151) (lf 8486511172588747358248) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 1044933530578911264) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249050849) (lf 127554087092256) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 900812294652502148) (lf 3359063) (lf 8781695136252470034526) (lf 900812294652502148)) (node (lf 128655344107682) (lf 9150548914451132366872) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695943) (lf 8412670162993851039802) (lf 1695943) (lf 1695943)) (node (lf 15906676909) (lf 8117414143935113560072) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 107212584484888) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 1116998268757737500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332377) (lf 8412679184486756958292) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114389) (lf 140746884644876) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1035935128222482476) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 9150359772062875484200) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 1112479277309526028) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 8117414150532183326740) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414894044227608580) (lf 1026943873429831776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231151800) (lf 9297942734051098345516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777095) (lf 14899634270) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244301) (lf 9445723845626832846880) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 11006574628) (lf 548869)) (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 9371756731943835041836) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 16577822828) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3020136461) (lf 3195229) (lf 3020136461) (lf 3020136461)) (node (lf 7315234853) (lf 9298275989428408090648) (lf 7315234853) (lf 7315234853)) (node (lf 16040714439) (lf 8265105217603160948794) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 122054918258696) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 14429642887) (lf 14429642887)) (node (lf 516119) (lf 1026930672914726940) (lf 516119) (lf 516119)) (node (lf 66526963769369) (lf 8486511196778003169364) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547861) (lf 9445624755439914237964) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 8264925063722461151272) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 98415686647820) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345000124) (lf 127553281785876) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 873787397950718084) (lf 3178789) (lf 122058407919676) (lf 873787397950718084)) (node (lf 1368103) (lf 6346436649659320827928) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 1112511168515915868) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1006739465) (lf 3375461) (lf 1006739465) (lf 1006739465)) (node (lf 130304812884109) (lf 837761893560287260) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 1958125) (lf 8190993956846249820172) (lf 1958125) (lf 1958125))) (node (node (lf 101715094446217) (lf 107215269134364) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 1117015860944044060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 9371981935014948159574) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943288) (lf 8117261024846317568014) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7010483411371519295630) (lf 1116999922052169780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 9150422822457658785832) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976316444704) (lf 1044933529370951694) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 9408965512754617893054) (lf 8560136011600552755226) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 15838576728) (lf 4764852231)) (node (lf 2751766537) (lf 9150359763266782461976) (lf 2751766537) (lf 2751766537)) (node (lf 1695949) (lf 9150611975841031946284) (lf 1695949) (lf 1695949)) (node (lf 136904835670185) (lf 630578720528236552) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 385065) (lf 1008900880973791260) (lf 385065) (lf 385065)) (node (lf 1098999269653364884) (lf 9298276011418640646208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 6051252709085342334988) (lf 2007267) (lf 2007267))) (node (node (lf 119859250970779) (lf 1008913529518686238) (lf 119859250970779) (lf 119859250970779)) (node (lf 16711688377) (lf 8264898036627138740254) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 1112466082901360648) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 122055320911886) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830173) (lf 1035935129564659776) (lf 6509830173) (lf 6509830173)) (node (lf 8523341871) (lf 8265096200508301541416) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 999897533902471194) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 9445732849527552720922) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 140753461313646) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 8265042148516679974936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1941709) (lf 9297996781644673400884) (lf 1941709) (lf 1941709)) (node (lf 13429788191944845590572) (lf 9445426594857286320136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93091568025198314593337364) (lf 954865381221548060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 9298167929425630068808) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131109) (lf 7305757406889440149516) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 1026927928699289640) (lf 33537319477261) (lf 33537319477261)) (node (lf 16845856923) (lf 9298113863140357341214) (lf 16845856923) (lf 16845856923)) (node (lf 105784551419033653416149022) (lf 1112516660436992008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768221) (lf 693635712381304852) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1351843) (lf 1117009268907638868) (lf 1351843) (lf 1351843)) (node (lf 70922862567457) (lf 9150611973642008690728) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081079461) (lf 1112510065246175268) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956119745) (lf 8117459193125526880288) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 129753378816036) (lf 548883)) (node (lf 125906229469349) (lf 1117019164512288870) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9150422824656682041388) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 17181892736) (lf 1908841) (lf 1908841))) (node (node (lf 112161729912964) (lf 3342685) (lf 112161729912964) (lf 112161729912964)) (node (lf 33538124849165) (lf 774706000279355420) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 9150593969139103825978) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 140746616209416) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 48930482233353) (lf 1008913529116033048) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515687) (lf 1144024264971190300) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297584173080) (lf 8486529211176512684116) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1040503) (lf 8560280119092047478796) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 1035935128356700206) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 9371729708147047514152) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 1044933529236733964) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 990873288056700948) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 140750105870396) (lf 1409392645)) (node (lf 11342766243) (lf 7379454317788934766616) (lf 11342766243) (lf 11342766243)) (node (lf 57730333745161) (lf 8265096202707324796972) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 1112516666208354398) (lf 16712016103) (lf 16712016103))) (node (node (lf 106505) (lf 3359079) (lf 106505) (lf 106505)) (node (lf 11745419407) (lf 1008898681950502940) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 9371900858127027437632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248919785) (lf 5903624713299868942348) (lf 17248919785) (lf 17248919785))) (node (node (lf 828750302635278484) (lf 123158389325852) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639449) (lf 1117018059967332380) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 9150621011627589025888) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 87970459942926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140627843072142) (lf 954870335869190202) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671898730676) (lf 8265006128515753967656) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 17248821471) (lf 1112492471986126868) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841345) (lf 120956614574106) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 127558113624156) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 9297969744653746339864) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695939) (lf 9372080991117006307372) (lf 1695939) (lf 1695939)) (node (lf 7315742819) (lf 5682236760618164142088) (lf 7315742819) (lf 7315742819))) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532525) (lf 1135001672419213340) (lf 532525) (lf 532525)) (node (lf 1761367) (lf 8265096218100487585864) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 720652912099065868) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1144021518340046878) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344076) (lf 806232303356608520) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 140747018862606) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293657) (lf 954873085252239432) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 9371900844932887904296) (lf 12953575583) (lf 12953575583)) (node (lf 59930430972003) (lf 1112492472791433248) (lf 59930430972003) (lf 59930430972003)) (node (lf 17249067257) (lf 103364830920736) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 110512261111941) (lf 3195211) (lf 9445732873716808532038) (lf 110512261111941)) (node (lf 15772115117) (lf 7896161310237346398232) (lf 15772115117) (lf 15772115117)) (node (lf 15906480269) (lf 9371846808334429126708) (lf 15906480269) (lf 15906480269)) (node (lf 15906726117) (lf 8117288043145546956808) (lf 15906726117) (lf 15906726117))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1116994970222805020) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 9371972920119112007752) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566549) (lf 108861046964236) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 1144021519011135528) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 9298275992726942973982) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162959) (lf 806222408020246540) (lf 123710025162959) (lf 123710025162959)) (node (lf 139105067049149) (lf 6936696429023057936404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1859747) (lf 1008923977362178134) (lf 1859747) (lf 1859747)) (node (lf 141300197744829) (lf 9298194933431208296488) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099005867797004452) (lf 16577429564) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3514795) (lf 1062937480238137376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 8191246171619522560036) (lf 1335429)) (node (lf 125905692565637) (lf 1144050657881211000) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 1112511167039520838) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154370575) (lf 3277151) (lf 3154370575) (lf 3154370575)) (node (lf 11611185293) (lf 1008893184392282140) (lf 11611185293) (lf 11611185293)) (node (lf 1679561) (lf 9372062984415078187066) (lf 1679561) (lf 1679561)) (node (lf 17114718443) (lf 8560289124092278980616) (lf 17114718443) (lf 17114718443))) (node (node (lf 84628054252196339615170568) (lf 1135014318682636312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466535) (lf 1035944469373550620) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 9372081013107238862932) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 9445732841830971326476) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 878304193998700596) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 8264952085320225423400) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 1112519959240359948) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 87971265249306) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 122059079008326) (lf 10000343173)) (node (lf 11745419427) (lf 8412471985918548705304) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 8412679162496524402732) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 1153043562411065438) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 16040452239) (lf 1134999473395925020) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076821) (lf 9298122889031309770816) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753462198504) (lf 8117234002149041668108) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1269787) (lf 138551552344092) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 1135033558256893980) (lf 8120639529) (lf 8120639529)) (node (lf 51132995575837) (lf 9372063005305799114848) (lf 51132995575837) (lf 51132995575837)) (node (lf 1121531563521933496) (lf 8191075022739054264334) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342749213) (lf 1116999922454822970) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 9371810772940340330536) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 1062947928283119636) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590881) (lf 130852219371546) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 127558247841886) (lf 13355901063)) (node (lf 101716168319113) (lf 7896071238244798824472) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 9371846805035894243374) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 483379) (lf 1008901980485435420) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 9371900862525073948744) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 8707583855704349605900) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 878300894658461736) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104751532957909018) (lf 7822257243650597011486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763703500) (lf 16577003528) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2072701) (lf 8191345238716696985614) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1035937878545055816) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 13134568226422340206628) (lf 135800424169504) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 17249050873) (lf 10738139168) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 900812293645844612) (lf 3342667) (lf 1062971565098647640) (lf 900812293645844612)) (node (lf 102266259734690) (lf 8265105198911463276568) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449862223) (lf 9298023806540972556346) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 103363220307976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3539327) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460757) (lf 954868679756480540) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882073) (lf 9372062992111659581512) (lf 66526426882073) (lf 66526426882073)) (node (lf 7852433461) (lf 127552744914956) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736280084) (lf 954870334929666092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 7822194198753371848744) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 806232303625043980) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653501) (lf 90169885884436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528894341157) (lf 1135024766928781398) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728417) (lf 9372080988917983051816) (lf 141300197728417) (lf 141300197728417)) (node (lf 61029942616135) (lf 1466456) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 8560280130087163756576) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3326235) (lf 9445732855025110859812) (lf 1597575)) (node (lf 8412490009117514285188) (lf 864774695634042904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 135804584968280) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113260302033030) (lf 3375457) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906218125) (lf 1144001175226662940) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 9150485886046581620800) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 78074720927756) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122774184073) (lf 107213926793244) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023615) (lf 1008923970718318620) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 9298167937122211463254) (lf 16846135515) (lf 16846135515)) (node (lf 66528306077785) (lf 9445399576558056931342) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 105014032031887) (lf 963877534721294388) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 9371756729744811786280) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010280481) (lf 12013649934) (lf 70925010280481) (lf 70925010280481)) (node (lf 9445881521099734106334) (lf 103364428267546) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 140750776959046) (lf 11074183301)) (node (lf 15503515783) (lf 7084324427007554584600) (lf 15503515783) (lf 15503515783)) (node (lf 876621) (lf 9150593961442522431532) (lf 876621) (lf 876621)) (node (lf 136904835899561) (lf 5903588682303826657288) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 3154485289) (lf 837764092583575580) (lf 3154485289) (lf 3154485289)) (node (lf 121510330785941) (lf 9371954901322555981888) (lf 121510330785941) (lf 121510330785941)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 878300893987373086) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 1144052852273938460) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726917660) (lf 9372063008604333998182) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389615707) (lf 103363622961166) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830175) (lf 954870336271843392) (lf 6509830175) (lf 6509830175)) (node (lf 8523358271) (lf 9150485872852442087464) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1112492472388780058) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421467232) (lf 1153006175592841242) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 130857453863016) (lf 2751668233)) (node (lf 828755251310133384) (lf 9298023787849274884120) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315628109) (lf 8265105211006091182126) (lf 7315628109) (lf 7315628109)) (node (lf 1925347) (lf 84671522357256) (lf 1925347) (lf 1925347))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466515) (lf 837768490630152220) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 9150548940839411433544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 8117306059743079727116) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 954870334661230632) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845873339) (lf 9371846796239801221150) (lf 16845873339) (lf 16845873339)) (node (lf 53332690001951) (lf 1112510063367127048) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889361469) (lf 8560289127390813863950) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123158188531870) (lf 963886881576763476) (lf 123158188531870) (lf 123158188531870)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 1112516662047604768) (lf 130307497681061) (lf 130307497681061)) (node (lf 17249050817) (lf 129753110380576) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 106507) (lf 3408215) (lf 9445777922907221852254) (lf 106507)) (node (lf 128655344124066) (lf 8412724187497681911832) (lf 128655344124066) (lf 128655344124066)) (node (lf 1827023) (lf 8486457139288823463994) (lf 1827023) (lf 1827023)) (node (lf 16980484301) (lf 8560136001704948105224) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 1135012667535654940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 9150548947436481200212) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114357) (lf 891789697939456012) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 1116999921515298860) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 9297933724652820332584) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 1112492471449255948) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 108861583835156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552483) (lf 1035951072684589152) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231151776) (lf 6862999537914772619308) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777063) (lf 16577708126) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260685) (lf 103365099356196) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p32417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477c0b9815f1d75477e768815b1f352f5e38a8bd6a3bb1b5432d86090d49476e16d8368a3b30adc32e8278a3af02c478951d58cc21b828e9c29723a3079c13e44df8e36137a8e7c1df03ba0d141fe51c9802647228e6c34500e5472e32e916e919b233436051c9803a086a8e3c14b238b006c04f518f897e46f43704833856e463a40ac8331029470e07c915ca3830c741fd51458e3645128c6c57f0e36041426f480991a22022450c8d7114116262c48581013e128c8c651bf83ce08828dec40b0cbe116a8ddc6610cbe1b828a9c51b22a5450e01a807690f31c6c8a1480f901e21e28bdc19122f546e623285b7093946de011845aa36b149c0a351b383de09fa8d8c79d0b0946be01c812904ae01f28d6c6c70daa1e2a8d5c03d052e024a8d4c40b0dc1469e32e845aa34b0a5c5d051a383ce086a8d0c469011946668cc808ca33f163c29f519d856e466e024909ca333112c0a25197824601d28cac0130119464e14b90de90a3231c428480390a6200a8c8c2b7014120ce4708832906b20d4443c8e3110d463e32e827f004a116a8c6c05109bd462e8bc91898026027a8c3c2b70cba2e828c2c7030f09460e0b5853ea30302ec3c6517f8092027a8bec65d04fd45ee2938144a2f311b404645898e361c5c2c451778896111c8bac71b0e2e15fa8b9c3170dba181a40dc8c7103545c60f382a8a2df079c13f516d833216123b4c7690ee61b828b5c29503ce087a8b4c66b22cf161c446516587e20fe419351638892458616f82dd004d457e850866a906f226c41b4423880e42441938421084608bc24280270956137285ec46b2179457603b8075069204ba8adc193032e0c9a45ec22b0bf1161e44d88bc8b07161c22885828d3f114c22c85808d2f1a7c34b845aa2b3040426e48458e2e0f5c42247a38e2e1e8a8abc3a10e961e128aac311061a06c28a9c5ad0aa921de43b84448e6b1c5439a50cf8e2a433a88ec7150c82435239cc7150e7123be88e88ee916f238c45b50b78e2a42da8a8c34d216d453e1e887d308010d5616b813906a9453616b8354a29723c44775149863a10028a3c13b21461fe2867c647219d451608291438946137a42dc85b10ba23b241ec8d91079450606582e6909323c4424513f82ba3d92885c63b221544f6319913b846a182289ccf711d66053c7b25137835a0b9a87cc715069643e289ac7150c7e1cca899c71521f144c638086790f05443e3868331221d44be38a834b0df2190c399512d8dae1e1a888c701222144ae31d8222a2530d0c893c3d107f9425606f855090fb1c3437490950e56447443e51258e0a0c02421c1711d851fc63f8884285cf0b5417351238e2e1d143cf512191d221e288fc2d9074a0cec38282fea23b23c44694831919620c288dc6810f11446642c88d791b2235a88bc7010f0d44563f788dc86070b6418151138d021e12888c6790f09443e39582e5035b20ec46a41a983520c740d6510d82b23aea885c7010cf217a436a87829ec73d8c0ae8f7ca2131c143c351078fe2216a882c5c10bd1440e38a86fb21fa0c3c39951018e2a1bfc1a08732901f23a440750ff9076203a87ec5c10c1120ee474883a908b1d443d147f38fe6211418448af91e222ba87dc23d0d3a182a87cc6f90e653d860b48f60a1ef1b6419350f58e120c02408c15d029e3dca3f7c7ef102143ce16d87170ea21b8217ec2d905f90c0616c830086a70b5c1a950f191e221f2877c7450f4143b632c8ba183ce09e2405c8c710152e4e25184c88f1b14840a242fb85b20bea3c4c78d0d8a1e22554caa917260ddc5d050e98e2a1bec8644bd18e2a43a22f9c7030f1517b638a8bd08b931c6411c85c90c0d100e36286d7098d04d62f686c70be504b609a831102590ffe201830d07fd43ae5db8baf0f622eca874c34b0dfa1cda873c0bb028930de61b84ef1879439638385e8a1c730643d98c42a1c30d2413250df807a427a459d0d702611fb63f688b2a1bb0a94237803d011d436e18d83fca1b311b486bc03b011943561a38738a1a72f7c38a8a3517ae2f7a210c4070841434638a90cf86961ce2266c34306920782262c4c50d921332866c6c50dae130a133c2350c15098e131830f04cd43261a5873694eb432453a8a7d09ca2a02865c0df09912f5e1a6873897a30d3439b4bcb97a22f5c5ef84e517952f468658bd109d22f1a865c4ef09f62f12864ca6f14ee13a45384a6f89de13ec53750c7847a170430350c58df61cc23fdc7fb11c620d2861c09f014201dc03a810507b20d2484848b9917219a2860c53f217f1ffc445c8c7111542f632c845aa177048c07150b986b6063c0a150b78df21cd285ac29f213d42ce0c6809ea16301dc03a90af86920982856c3450801217e470885ea157007400b8076a1530c2441c88f11089429e12d8076a1270f743a29092a14b048419350a391c22052850c8bd1136200284fc469011d20ae468882aa13b120c050509b889a114c24e5099860a0c1c1f550978a621bbc3b248a3914a228a84ac49f09a9424e38b85750f961e8a848c719046a0c9a847c3d70ea20da2101c2030422009a846c34901fa137c8428131090a013c03884208c1b08f4306508b846a181a843c4fb0a0e13bc843508986560b540fb838105c9421e5398cfd210b03f426e45f98b7e17e2841c1ff0416009a392c70d0e49) (ReplayFast.packedGroup 6 0xaac051482d905a22fa959c4150c9a21c2958c51710dd48ce05b9232a46b066491a52af8b561552956c601064d495e2428420835f149c0d748cf8e12233a865c65d24ad21b6865886c8347068c04f52ab803a09e2954c5250cc2116a953c58710d921c64318870919f085417e459d8912013c46745438eb616742a152a586621c9a951c5550aa21c0c3a386e0a50702dc94152a18ea20f5c3d05243902e490a8e1d1c300e94a7e4318818a53b041427051fd84aa47f294dc80d0a794a6623b8846919f107c4678420a52f053c28c81810ace224c44a881710c604ec0048412a52b0cfc17f529381a22036406888e85730ae415d8326a52312fc932528f83ce0a6410f51e3855e478a946c1a3034a0c9a945c0bb02914a2628d854ea50f081c0135285861a06aa941c1812403146409d441588e610520cfc19f240121fe24f84d50976448443f5281824e481a93fc01d044149f602c83268cd3193433441ef83de172a93dc33f026549e613c827d04620f4c15e45fd890e17f293bc58f0a75202e40587fea4eb202440c524f8dfe493a939c187118d49c6268841099bb17dc66e526f86860982936c201004d49ae071870b01c949a60cc848d22fd499e247920522b645fa208c4730bee1042932c6570caa1b82931c21b043e179c17f526190c6222292fc4d10825497639085931a39496e8ff86e10cae116a92cc61d1569495e15b827ea4ab21bc44952538db61372928c52b06ce0522927c3410e6903b6010821e81cf03b400a80e6a49b147c29091daa49714a437052498ef647de3b591ff23ee1b82923c18d21cd487e0aa921ea48b11bc01a829f011d490e4498566a48312240505191891e464291fc33d0e160bfa91ec3d70ea21e9a91dc5c10c0d48e604f8051064d48de25184dca46b12342c252338a3248c643b881f0275429609490a4a42f145490b522f8b321c84684522d87a6476a915c5672453225c43247f590be1fd2913c0b702b204ea912c75306d1488e193922181fe040c013521f816e04ea90ec46d0121486e22f875b0cd9486600d8074a42f163429e52138186009a8efc45f0eb619aa8eec881111146c69038072a31f1c3c36088f2a2e31b5c26f515983ca009a47bc84f11ed451e0b7802f0111443e01f9212a1972324346400fa146145c09d800f108d10562fb8414a1872324433508d8246477a7e0c519118d29be08e8125064d23ee24780a290b7216c3b248f18912015405248e981760392473c65d22fa45c413d48e38c9a0ab434745fd8bfa1082470c48900aa027a46cc04f080e4842468c2db231d16262468588919f012486148cd8d9a4772465c4a32119231e0179146917b1bac887487d89d221f2452c48b2361217638888bc9023055440847998e16432a389c50714dd17e638885f88bf71c442fd435785ae0d5a1a8c2d706a1135638984d48e531c34394472d8e1a1cb2393c70d0e4d1cae386872a8e1f1c3c3cc47958e1e1e523cbc70f0f2d10462028410882b101420a413b810604ea172c2d505c90ba616a82e88133020404c4413880a104a044c07f0111214e2468fc0909f2174427482390ba208a409c85d10251b0646c86c0905b214c416481f90a6207a406c8531019201e429880690df238c437482991c620a243dc8a510f5208645288209157232c455486b919621aa460c8e9119922a647488e6913723a4454482591e22092448c89b11f5220e463888291032344440486391a2218a423c8e1108d21d647088c090e7238444846c1919e1b02222c873088921c6438844490df21bc222486d90ea1112423c86d08890c264238308a2a31c548a8511d8fca447289dc719227544f638c913ca26b12ac8ac50ef8e2e43ba881c34b226943ee38c90fa8c5718ac88150fd8e3243f2894c7d32251431638a90c4a1ab1c5486a50c98e2a4322863c719218d099e38c8266884b101c212479f8e2e1e7a3d3c7170f4d1e8638b87a0895f102425747378e2a1cda399c7150e651cc638a87308f4b1c5c3d240c385be030a17fc2d905fd182638c86088c1b1c6430646058e321812844c6f52111422e38c908a8c0f1c64303460b8e32182a20fc407083d172e20585caa10b1c6c84244db8e36136a271c71b09c5137638d84dc89c31c6c2705205891e48128b9c6d322e544be241917ea1db1f5c89750e9853243b231fc63f21d148563478569118b231444bc8c7112d451e03f8155016e451c0445213864e049417780e2a3ff147c8ff52118072483e0f38026a41b1344222841310de238c430520b888e11442a848c991362322904c7910d1d481e025804d064d1fde01a808c80fb214c3fb407b80f6004c03e42258ec214fa10ec225002e0872902c05305720282901c4a50a5948060ce8326a3ff147437051fd84ba0c9a40bc8e3102d46ce32f91b29f83149c0d08fc09f2b3e547648ebd02a63baa7cacf95029e05a47d24f959fa605747ca51fb841a098a8fcc75b197947de204845aa3eb40943ad902ea11f0b6c84751f3938627343d889c8a3e3146c2a84fc1a38a0512762cfc11e1a057c7624fc182b605cc7e051ef8e9e1e8a8f6c7610cd547ae01a9178a3d32fcc5f087b117ed479e2cc84b71a154796136845aa3c70acc19351e18092477e01b8072a31f15542a8874b0e06463a1b4c2db07aa0da275dcebb02ce05440b58ec29d77)) (q (ReplayFast.packedGroup 6 0x7543198a3094c7298c5dc834911660c8412f53d18b6212729e5c7df03c52dde9e5805d26ca403c5bb93c9815e3be25bbcb77275702cc7ef4b77892e435c7c493ab048e01745bb80ab1e96125c86b8f890922162c82393d120ca1ad421d88e1031a3ed40f18a1b07ee055c8154b77892e435c7c493c9048e411c9e9921d20a2131425b8b76a7a7411c24b90d71f121244123805d01563d2c9e890650d6a10ec470818d03263ed4459833f053640ac171815715494f462c9859920b241440cc918aa79f02ac7a553cb80ba4d948078247015e3be4234849b21ae3e249e48b79279628d49e7829b20554f3e1b582e3172e4f3619f82faa79711a486b93ab1f114f2614080908b3b10d492088e107b201542448e051c0e107c210859d020a1a7411e8035064e3be49e5807b04ba422c36d84dd03324f229e5ce051c0e42949e4c0b11fbd4f1e0278076a78b011c20a450d896e14329e1c44d04f94f0631c8134a77f115c01353bd851e02229ddc0bb21ce14a43c693b9a4d6130c07253b7803a172421053b58f22164c69b53b38bea17dc81d93b188fa10d49d7c04f08414eb62e08604a757043482347f58fea01929d4c035213d4e9e05f818b02894e9619e82faa7470a545d053a180aa17f29cfc3f707694e76151865926fd4e6e2f385df0dc1485604f80a102fa0aac90a539988fa10ea9cbc7610c9a457a9cac33f01be04c29c9c22b0bf716fc2fd5391874e1e228dbc52b06c246da9c7c4670f0216dc34185550bce177c8ff538d853247429c5c21f043a07a417a86e0a71311bc1538090882710ac02284d12456104a9c3c16b0b22145422f8224a70b00d49c1c29b213d4e060be92b4a6ff079c1ae827ca6fb11ac22c86710aad4dee2d4849ca6f3079c13b53778946431e08284dc8c5318a4863515d886a01d420f80fd22b94dd6225849c81830304257453d8a7a0222675c19911c10c1628d90bc82370cbc675411382360c14089527d86621ca23fbc4690fed015e02b927c994f329c27f84f9197532ae27d8c9c994f329c2818caaa6e711942a8536183ce088a634d1bf0551295624f84ba949b4b1c1744a1fa6c2287c06480c718d1287e50f8a4d019a29529b8c0550912107a9b7c0fd09bd4db618e830d026546de8db8148a6d700fc07493698042088293fd27f00e54d9e2db8550a6cb1914131532788ea4c9a9b1c6cb0d86456c8975361943e2b840658af6a6bf120c04f535d8f021dfc2f4535b8a021ba439453598a961c0c3c153578aea4d561ee87a4a6a73cf47a585d31e914d462368092a4af137c92b84dca69f037406b8026a69b1374389534b83ca115401c804d004d4d261c3838d06f631925ffcbff268e2af41b68ac0a68f2ffc1b883771801302626e842497ff2afc5ff83831811299e5348a66a68b4d146108c0506da30429a2d34518120de4600534586e60e145ff487f8abe21fa9a1c0f9036129de06f8a768cdb10ac81c466787ee077a07bc0fb01ee009a21fc667087e19b2908c69d0841400e15882b5064d3bb63bc855294d30a345344ee188aa484266fc5d31ded336e1718f1c950304040134a7d89a2174c66d4a778e160c02534c289050a400a533ced91dda0a0c7704a6587b20f548be45058a0a299453b8a6709de29a253bc4f709e23392532c50519b229942838cde8a0b2a042828a770a0629f2282c5090a0a3472540c4ed09e613d45405341a296227a10bc21702690266023847501313b66146828705163b62952c6eb25494cfe42488e4a67b055c558533b807e038a99cc0b901c529d62e98de48e2729d4389933909e213ac684533999fe13f468e47138a021c4c27b8cfaa66f118c7025335851a19aa2acc15d0a2e04ea29ed0bf0a79154e2a9844b0ab14cce22c814104fd040e08180f900e94cc603a8077046242ba997c4d10b1a33ea996c48309394cae00a808ca2bf118c8af8088a6531344993c04708254c9611a8260a44f145c91353238cb209f2990c4b7242d4c7e21a849ca63b1fe4044531b8f222caa98cc18d22fd4c5e24190b2a62b0a6c0485313861e04c2988c18d225d4c3e23490d6a61b049c17680e2a6171134225835d26130524983c02104f94c161ae8148a60708ac30a824ea603086c10f863722014bfe3d2879f061a1b1439a50c98c8e432297ec6e70e494bee34e92f9847a181a97bc02722c208dc19352f58e8e1d2422d467b8cf618e42f44797878e1e5a979c013003a088a15dc2bb032e028a978c46d0aa11f2e3a287cb0f054bbe375872aa5db1d0c8a652eb8796476a920c05524814ba639e8796a5cf1bbc199838522814b963e483db0d4243ba88ac6e90a02045488a8728a5c71c143a591db061a0f4c87482fca5c31ebc1df83eaa5bf1a6c3d252dd877a0faa96dc6970f414b6636186d109914b5e27d872899db03c42808ceb819604525dfc67f0a9a1e225decceb177e2ef43088bba99d733b430f861919d533b6678861519d944663dc83350e5244641f552d58e8a1e8a8cfc515233d4b4e28d848b08b54ace20292b28c4b17dc31287ed10cd4b463a5827ca59f0f743d352cd807a45e2965c5510ab2144c3ab92c9908e22d4335469f88a61a7c2bf83dd0f414b1e418883ea58b14842a852c388b21542960c52102914afe3ab8554a57b111495dc88b0a754ae60c890e6a56f12340cc809ea56b) (ReplayFast.packedGroup 6 0x528e01d9382a94302ec0d552af8a364abaa4fc64d0cd552762d5854e85d7079c14a82eb04450bbe09382eea92f0004a4b5233810648caa4dc6db0bd106b61c281ac817f02fc013549985b20b741104a5b83a2073452d549790be497aa4ac2d905ba1b2c36e94938bd20882a48c037023e02e4072548f84ae0944193548d89a24e1aa45c0f9064d0bbe177933aa9130f541d75487804e02e48f144538142113c229848d004e09fc04e813d81fe04f2a42c295230d4d8614a9360a8ef1224a3b51ed851647b28e3c48d0342471a964c64d25914e1e0c085190acd45a69c3876122d14c2e14d930aa90714840a35471810651c2a40d2a308b5236689a88d8a8ff0adc920413d87aa04f40d5547d8a424a2a7cdc049007245827b0c04900aa10ea408c8111ec205840b78f9a9ec320447b08f68a50f086494340ed802a03b2a3dc60d0866181aa3cd0bf0111068e02881a2a8ef1c6438d8055084951d60c68146a6fb11ac9be86829edf51d40b9816f1edd51d67e9816d1ee551ce84286df2149478609191e0a4b711ac92d54718a32211aa37c2df05b60522428c48d0342027a1cac08910a20e52a36c5f70f22134469351c5831a47143c6546b83ce48b2a34c25700e5519e38384c8a8cb01248cb522d84fa48b413c53078cb24c1a9b0c03f05e64d82a31c44b08b21a0a288c7210a21518624681990145517e00c80250435517638482fca8b71b1436a85eea473456c91c54598e360414193539788d61e048a9520988ee48229a4c0f9025d4d1e1499396a52f11c494b400f8106003a2c4c8e10b11104e2388412a66b118c99a5329a6924d1a939c51924e5445619c911499db0cbc67648cb8e36232a0d6c33103593ed62d98fb488eb11d4994466d885e19b2986c03726194b5e37492d69067123c41948bd85aa22f2a1fc29d287d50f6237943ca8070cc4a0153eb87864faa9c9c61527254dfe14a937e9ddb16e4776545788d202425dfc7dd177d4b8e1cf92e2a5df0cc497752ed87864bb215dc48f0575451e230914690bb185442e5401874a50029c6c65927191f663ec915083df197c0f74a77867e29daa2ac0fd10f144d638d9134a2071bec881468f91861a3aa29c6590d055146203845aa89f14842aa544d879a0af2a25c33b0801512612d807aa88f14542b354458c9a1a32983c35d260e050aa21c7090bd123a601b812311d118b623e8435237117062e0862d211522e628d85ad0aa120ae3198076901720ac45c40cf9016033aa20c5210aad50fe32c835904f550f6153808ea877165426884710acd465e01b9196a14f00e485345e38bc6087aa1cc34d0e6950de0cb91fca86b11f420f515d806a013c23e915ca8670514228809ea86311dc436542f81aa009a2a3c54708b550b622d91a9881246a2a15c52108d2120c8d08091002a00640a4826f08b54a0e0a69282a853197413d54278dfa1cc2a12c4050a2a11c442352b98a4e4ae2a11c65904f1489623692c48283050491254218946136aa0fc1d500e94a6628a9298a83b10b420a53d188fe4f42a0dc483014506b6a0181ad254946268d084832311506605d8142a2b3101c02c9158a4bf11c492f541781fa04baa0ac7410ec93e5637a82e69d773aec7ca54138e16037c94a54118dce187ca07c3370e4d4d6e19c935aa7cf0f0c9f3540d837a4b72a05c105036150260798114a1931bf486454078de20b9aa02c64321a1500e37582e4a8030cec9ffc70505f94ff63ed8347216d4fee283927d8dd649f29fcc6f90e614fde3a0914ca7eb0f6c3d253f38e7a1c3a201c40326b14fc692782229ecf056c0b68f66a2331b9488c53ef87b64b529f6c7790aa94fae3a1870e9f7b060c7de53e9867a1c241078300a7cf1d0c2b0870ea7671bfc9d953e586820bfa9d9c3410e6d470e1a086ff05f9214642887fe9ea7470c79981811ea5470e0c3817f1fd946762318088a24f101c204936ea0c70d1c3e89126a0bb06348cc808d0036111c04f410387b201d403b81032386049c1188326a0771bf42f64fb58f36066c2c248c58d2223142b24e0584c201ea518cbd721a201ea2ceca311d163814703919d20c64f9477c80b101523f7c7a5859d0906012404f919b262249a481d817d03263ed482c84730a324fa47c48037024601cc9e4807504ce08c482e93e722b64ecc82384e110ca0d2c268889714f6159c2838d22a7d328c474593e51df202c47ef80a91e964c447da926920b214642418049013e05f40aa921f1032428c431888527ce46e482884612642411a9f3d3e51df202c47ef8a311d1602a47a5926920b2167481d919d20c6109c21c904724e241729f2ca310fee3a2a8ceca311d1646747a580a90fee3be28ceca31233a3a2a9f1d0cf17ae01ca3e0c3e50ebe1f029f0d02b05123be29e4c0750c8a01ca518ca3127914f7e2909304a7bb1dfc37053cf8a3611fc9e753ab8a424eaa9edc32723c60d6413b53d9a11e160a9ebc5550aa2116c3bf876f097e46a29eac2eb04b2086a9e7c5a90b094eae1ae8146946328c49e7530ba6160242531c03d275528c60598fdf14c6464c5184a638b6e298a9e9c4570d494eae150809291a323440a44b7786861002531c46923562ddc518846d265928c69d5905116ee403c123805d090611a424e90d71f121314823810d096e298c215842f2076417402a88e10842))) (q (q (ReplayFast.packedGroup 6 0xd941e682bd214a17f4937807a86cb4ec421a9563047a1c64027882b245a09f41b282bd214a17f403d81db03c609842d8915490574ec421a804f002e20ac9984607a76208f438c8435088e013c20f9269225e1d0c0c984dd0db61b7c852807b23fa0adc30355998b3a0a1c76d55978b3a174c76d555781523d22a66c0372775494e9b8805509061084470909d020a494c97d543b87e6078a351c09f0146004c11d8a6f299a48e2295c6a3047a555a1b0c52b06c148a692f92292875565632c865f0bd5564e32691ed88be47b29bdc47f26f5564637e8736ab1f023c00b922ca90f2384996857326e14c9e0f39486a45711e4268922b264d56363f286370e65562e11c8026835b1ee40d6558983764b72ac3c1d9068a505a963c2e5258e093aa86c62f0e621ce4363830f0c0d483e31b90c485df0a241428ffe823f131405d82ef265236fc8668039240e483c06f811f064e523c0f28221004e1c1c8d4520f898a02ec9948dbf219a49ac8d4920ea6531b0ca864dbf8dbe1b2c2614bff82ba36fa572c4b720492b865ff932915ca2b7c1b78ae095cb0e041ba8ae4aa7f0a0c171953f180a0e2c6005585815202bc72740fb81f203ec04f4ebd9dd63ac40ac8ebc970f56145bc82c3170d561616382cd17f1195632a85caa6270c84989474381420f6404f44ab8e860d4a05fc039043e0cf4a479207017d040625581010185560e37e8734ab030b6c9c6557f889e0282abec05509121082abdc2db05be06340a155798d961b7c16c82df2aef130c07550bb806e42eaabac7810aa50a9616e82d9007a0a9410d556f854655baab9c65308d64b4aab8c281264555be16d82d90f020ecaab6c2dd05b6432aab5c2dd05be55a60358067004d557616d82d92aba2b82ab3c29d26470b7416d9322aacb0e0c5c85563862e0c5416e82db04ee09f432e82bcaac3196416e82db053e09f2aafc4430a81471e29391c6aabb2bfc1bc8ae4aab71bc4a0a45e18bc2496a1b0c0bb06c2052294cd2990ff1527e2318293293d556691b8556aaaf171c303555582ca3bca178c2f10bca0872aa9c14f1f5d52e619f94b8a83b0114a0e549d8a3652722b4c181250614642b455519dfa1e4477a554f88e61344a5887912a9b219444b856490e3101428a88712961540622f95008feb10b4022824b0fea1052aa5c51508255526206866d08523a22aa3c72109a23472932d2652a1d490e3f68626913b2274941521f8a32490c90f4305891a0c12aa2c16f228e42fc990554388e61e442c984d10ad54ef601893bca70f1a042aa489da70e207c44e5271885249c2aa0c5d3188954ee7c3953b1efd54fe55e8aa103ea2b22a9ec6d70f0954ee2148bbc9b7303f42704db79b6e3acc0198eda9b6f00c40178f769aeb36e46db8326834712340d14d738d9e17ba40bcd751ae60c9a2b4c817112615a2622cc4516f61864623553982aa3e92a97d52f24161b5c36284c8a25b06340ed4f698d9244b2604c6df22e630227b1cf6302b605cc7b44de19bc2378c193553781f206aaa9ac57309b94f763bc944e8edf1dbc9ee55338e2a1c6436186cf29fd43de36690f6aa630e14567552f88a2111c90591850aa954b61a2812eaa5714544635529897e02f4072552788d61542a41d0e50db613220d7c1af029130de61b8c4694d7017c53545118b32144258bcaad162e186458c435b831e0d6ca41552589361c4aa91c3d903bd50d6027843528695486190830f025d547e97b823b064d51460278435232d4b46968922ca7334e64a28843aaa3b45449fe81e2a92300dca4880eb05be0c9aa8dc17328f254663af919eaa2f1344a8ac5930f223482a89c4590aad47c62d491f0aa2302ec071550f8f0211ac341550d8da2130a9bec78126f94a0601b8077250201eaa85c34d025d542692787350df60882a83c325062604baa82c2d905ba086a9e3c435278d540e85b87350dfa155aa19c2d928652886555805f1441527e3ae949eaa031d6ca4f54ff8be21922a7ed151187d53ee00e801700e953e644585409acf1b5c3c14d659ace359419354f78a021caaa7ac5b708ca1552a79c64d29e31d740b6915ea9df1ebc3d58c9ea9db05b404454eb8d9e17a2a74c19106ba46d2a73c1e301f2077aa6cc4d1288d10de21b93c6a68f048c0f151d582e64d1a081c0492336040c8974e15a8ee38528d9c27f23664752944c4650b524a2298ec15529b24c72a46c59529194066142828d2031528605c94a0a9cb05bc3ad915ea8e311c4a3854e38092429aa70c40b03d2009aa6fc29507f5537611e860aa6831c3c9a085a0a9b7198413c54d1831a5342a19c33b064d461e1409186a863020c28c9430854300f4150505da8664172a6cc47728e1535e086815901a1535605e84c2a9a712340cc80a4a9a34dfc1ae94cf88b2051a436c64d10d910fe8b3843ea867004c00a818d2865533604f801b01c60cec0ed54cb856e5182150c2a10115532638d87170b05531e1458761087d53168fe90a500f5530e3b0815f0a7d530613f827905520e640f154bf8f9a43ba3c6c18d0f1952f626889dea9770ed413583aea973504c17f87050aa552de25384c8a8d300e40949468a96b08c413054b3879a0ff2a58c04524bd52be3269298a95b19342398846a9571934239886ea9531fa41ff52c985161d8496454a787a21e92a52c29b211d) (ReplayFast.packedGroup 6 0xbc2657c105195d485623b9214918b11dc462522b85464e3a90cd4992715484e23992b2a3a31164951517d8e9a116a861d35727ea028a3fac42b296100b601687f499bb10a466e450d8b1a1432860c20901c5407e2479205057648e2346c64d08ee1a32438c42b10e1407620294ac8bc34ae47cf443784b610da2eec5dd0bc1405e14f8659011e116c00b814104f936de22f8daf8c9a4a9c3344d0f850e07ea681c3e9205d3406326933499ff120c8c8865d056e007400f845b014605048be46298d3a18a2669c1dd03be0d140984ccd89064712657c573246d329e00a921898e70a548e84c7185b20cf48ad4c6da25e0124a0f4bcf8246076a5dcc49901a12b960b790c1228d29a68978f44914b02a47a7480982e64ef2211d3c506cb430c15ac5f70c9a11cc34642718a2e16340f0c18724550346234844903c204a413882312ad60344ac3912f1bf2456a068ccaf03c21124138956b0462019c06880390242048c85286d1056a1ab415e931103ce484a15ac1e1024609c4224956b0462429424b8465098a1c5438d86070da20484094806701a200e47078365056a113422481e726fe484a1b2c36b07ca52cc65342b595ca36ba138c36504e2034401c846503c2048c26281290242125c233844b292a42ac03b8049009a4cc43568a31056a202490384230d861b3c94a949290130f341ec88a509c22ee430342b58072525415a94b32a4637e490342b5856a108e01c9495240e1b0c36785e922d509c60688497214e538c355804d266103460f08129092e0d94233844b088e09c421180d10d6a1aac534873510121834a7f48098db61b544044a698d921b14404d36f14fa15fa068c365084649a424b827118da0784090812308ca11a406893632b361ff425b8bce8ffb02a478e40d188ce167409a90fb08ca131424b80d1208a31cc80340d188ca125c26290fb08ce04d42ce880908d21ff46db810914d2137c36485ed2a7656748bd80d090134024639904e8ffb3bdc76d8cdf1a1d03468a3816f0ffa202406880b716c302a47914a7d8d420f6c3d04a698896111c2bf86070f9e2f5a211c27108ca078409184c50242125c1b2846708d2117427084230b3a29a487d813516c229f425b860717ae1f5c6389057201631ce2e98d0e98e312dc2c695a11a0a309666f8eda94fb40d4804904f14fa41325b0cf871f0a3dfc7bb8a7d885229f2534c42303c2048c232846914d2566c53486ab0d6a078409184691b6e119c2ce8423092e09c4636846508961174ace8b61225e30940a28c711e8a3e0c7d79273209931c625b913e984b022440087ff1192222c5e784b7203a3e147c68f8b08f61e444714bcf81523d125b0c4672b3a29a424b82712a661aac35a859d084607845e7863716c12f3e1b281e10242125c13881d314d2108c2708465024613145dccbcb05a2329a5b0c1d3024611a46db812908ce1194225924f22a21cd43658b61268630941548bb915ca3dea5dccbb9202254fc7c54bb9a3aa193482a94f11f052d86094959e94d31ad435593f5092e09c4233953308460784090836509c2119409184c5025211a422586070c5e18dc92791510e6a2ee43658b6103a62f3c5348c2523c64d0a5e7cefb2aa22f3a5e2c32d258d29a61548a69178a30ba303c60718e233342818cfe98e313b42778cd298db005400d8076984b0d740a381d3075d2f1661684ed18492ee65dc8d071a0a34345e38c7319f6333c20781f50ac6405a5dccbc509da157c5dc8cd118da335c80f8cd4978b33f45e28d0318e234042b0901f83ea1eb480f4b6196ba2d8c2768b60a6870f649a155a18b1a551468286651a15567e09091e29a1f33445e4861b1a1d108e0f0812326c64c44897817d08ce1194234845d08463bc2a95caf705a22ab2211d59d08454d8e234958684e30784094844900ce08c4035956b296a1ad43558271266140767a393211e39400e142828d203937be7ab80a91e19181e67d8ccf09e63422138c1290242048c23384650892111c988912f0e864d8c91c81d321ee0c043c186d10186009c1348271076a2b846f741e1892e0d9403d823103c2181c12e86430d560af4934912f032613842828df91bee0c9a6dfd3291b7e523a303c49700f60d940f090030c0e54aaacec28d0b39566e77984b71d65561e77880a91e8554ae38d807b296a00e403a804b240e458e36f84dea007125c03d952b0d5a50142829163007246bc03a804b1bf237dc801552b83c2125c03d8231057a012403a803922c752d4303c34303c5108e7788f812082410ca958fac83c30f341ec81e086cb4ec438c8435088e013c20f8365214e00e48d7807500ee458c090842307b20f6c24c844b088e161497d84cd8db642121b2c607276208f421a836500f61264266869d28e70f6415e546f87b251621b2c3650c0e4ec411e8719086a111c027841f28a2119c2328469025251bc2dd85b12b0e51cc84283d30d921b5c1808783075e0aa2a37c23d0d3a4cc615e8caf879a548a655c7ab0f6232f2653cca71956327a5e7ccaf05a22f3a2fec3190dbe1372266c4cd0c6652d21b2c5fd06c920ae1a194b28bfb112c2fe83d907a6051a2fec44b28de4e9c9d8823d0e3210d419390a500f60d0c24c81e286cb181c9d8844d06ca1a749d8823d057a0d64415827c86cb181c22693b1047a1c6421a804f2ac6)) (q (ReplayFast.packedGroup 6 0x21f619b80f50ac621f26cbcd9723ea40aa6cbc75f0eba4142586cb03161a14c458241a7879e069a33dc55322221b5428f867b0aa12c962c18a95204d2c2658b84fb164a18645574aab9556185c3118ab295572aac30c8b088eab12bc3aa86e09b131c5c1e89432966b074c9a448fb80d2106c02d88fb0c1506be1e68719047a50ca0d3c1af034d2c2e5858ab50c362cd26b8c33f025d210e6b888431d5a057c75b484382ae210a6b8c16d1ec50e4e1c98d47954e2adc1be8aa08727160c7628b4d07260dec5d44be59556187c5854bbd97ca2ef269dc2ff0d92030a5f6c16d1f052f965f286130c4218745f64be597ca185c30d8be697cb2f943118d3a9a432cd430a8ab499f72ba457787b115e506be0d7814296d308e45b44c5f88ae009413f439587960e549e6833f05fa1b0ca1986c503d64bac06a80db07f60ff40e9919921ce115422c942f047609e435982a896d308fca17445383d6014c2294b219d12029c7a44395867e0f2c1ca83fa8ea70a4c3b08ace8a6f14dc6bc8d8b02d635fa29bc5371be2059c6ec453782d205cc6e74395879607640e991cf01b603541ca87531642317c29b8a9516d250cc8c98d8c96d3074c09191931c964d7c0558ea68ea70f2ca648e7922b250ca29bc395282607640e991cf2b4a048c06a80db067e0f2c0f38b2118be1d4ca1990f725d6439c8cc84550896362c6c68d471b1250bc29b88e1015635c2343c7911a7114de2c68d470e32016c6c28cff09a211c46cb8d211a3627b467d86870a6e21c23a9c395282607640e991cf2b4a048c06a80db067e079c16c832322b21d4c97591931b4a536c8f18b689b4b464c135958916d32da45d0cea5015639225b4cba102be2da48134ba19c7a02ac74c4b6982be3ba474e8e411dce10ac138475386460be416c90e708aa1d4c2948ba1285e1b8410a823f03dd0e56a0981d903a6473cad2812301aa036c0f3808516d2369471391591cf20e540b9815b1d8a439c22a8ba11ca250ba73cd2b91cf245c49754395a39e504c0ec81d3024656945b48da51c4e0e5474980a726be3d5a73cd2b927b10e5623091cf02462da46d2834f07be0b8473c839500523a1a73cc28916d12e8622a8459285e08ec5d04e2787960d3c1ef82e1286653246b18e27005211840b98289072936965b4941303b2074c8e795a502460f2c0f3855b1642317c54a817302b639e4a198d5f1b8a439c2288087169a09ac05180a71b4939e654a815b02e639e472880871699394617c82d9042a394273cd42f089e115404f8e789ca30c8c029823f1ca21d4c73cd0e71cc2029c7934e51a5d6439c0f7924a98bf1f4c4224b21a39e074c1e5871b2ab650ca54aca9516422c7c2b18b2a964315842af8b20952b2a5c54a855d153d2da6a0981d903a6473cad2812301aa036c1e581e72b4e409c0578d531cfa39eca19858d22b24d7caad8e791ca213445b489ef012e50bc11d8c5eab4f11fc95c92eb211e1d4c2c2535f80a64d7aad2d1810aa6568e3a592eaab4305c458d559f9d3e563e0558e42ab1b02a40578e52ab13014c04e534b88be118c77951cf867e0bfc36182d9079607640e9934b239e09ac109820928661b1c0f38131240e09049e386ad0d6a181220bc41709bd561e0578e7ca6970f2c19f82ff0d8a1b0c975870903ce0b649a58023017e04c29f0d3e105160a34772534b83a60cfc17f83cb0d8650cc36292eb028a4d2c098556b958e2b3c2988ac2aab7036c06a915909c61b5c25490e725d55546943945ca85f036ca1752c384664b0aaa2c8490785535e01584b729ad4be697c8424a99b048ca66454388be150aa9fc75b233d54ee26d8cd8a423015423e9211248116262d4851b033251849e7858925ca4a2289bc209226d502627b9408a90701c41a4864504c94b0e1178026a3a718e4a414297852e474c226808e9f7b1d343cf450b89a2164c2854f9984620af27a9c44d25853c96470809f00a2138274acf531f323ef479241fd868e540a0fcc65904f500160fe800503f139fe3a9922c9ceb3a5473f8e749d2b09241238e94aa67174c8275523880e10eaa7fd4ad1fb953c62b9929ca9c71b6c36a852ca96353e445d4cb98d8a1b542f84ca9997232a42728cb2a927101ca4954ada8f63f7aa4ac483013e007c97a549388fa116aa3dc5d31f9951c6822866d1d11107689a8027083a041c270542d8ed619c43bd942ca8df11f421991b8a8d70f3c1fe541f88d24f429c7cceb271712340cc81a328c216c49c784df27154ef632c946aa71f1b5c2918a7d0b094e2e2c085830a4a29f21c3c38727160e4c1c68c6aa7170e1c610839118010e1e1c3838b070630123b1c7410ec64cfe99f914c835b187c0fa81aca26f0cf49ff4c67846251ba632c62f25f52b8e16c833d064d2b7e56f8375071e0e345784adf95c62b7c1c98c6695c70df41bd8ae2986b0e3c1be8c6486cf0d9c8d94b558dd644dc9524b4d969a30d45a7856318852d369c58b4d0aba2d529c5c55f0ac230ea1b7c36f07120e04633537f9db240aa80bc46f202d4dee14f958ea487490c4334e719ce24d8e1238e7f849a4032738ce7f049239c27bec16902c23df2655c7b319554cd61bc955aa6630cccac4530788c25512959c40528e14a9e14e9306a54708f4a3d48e388f6238a255c3472b190f0e1e184aaa4e711949bd42f184b2) (ReplayFast.packedGroup 6 0x7a4a0988170aa6033c3078d3b00420a5c1e7831f1b1a36241ca833f119e12bc20d867b00d21244051805b08322c948fa83930c322bb459b837d159519ee19f870905fe517410394131d31195622793d2883743f4203841b2aa112be38480cf0c1e008455591050d4e48ea0f4c7e1223e033c6b88d3b00420a5c1e7831f1b1a504c3ef83ff03d2444433c874926e61e220f4c60f067e048c1328621160e548c06d833f27fe1c14a0982d903d2125c24892f52211033e06787df019e1f8488f80db067e4ffc3828d71153a34ec0108297079e0c7c6c68d8928260b641ff812303d21e2488484670e921d1ca498a95095d07a623285512416127428f91ff0cf61e14a7081e90d6223ec32a47e183b21f841ff44af8f124424338867f0d621d24a4a939927a239ea1abc561095d033ea0983951b120a5c1e78021067e2a3c467881706ae033c55d4add89f640c255dcaeb15322ccc58a8b2f164615848e78aba819f0d5c40b8021052e0f3c6c4839528262b740678cfb15aa2a7c7738b2695bb1b9c3798b18895f1c9455d88d315e2452c9f94205841218cc13040cf86ae0e546c48d8d052e35c454e8a8f102e34ec25780cf040a048c15486b307fd2b5659f8add1635033e1ab8d71153a504c40b8553151e0a040108297079e36346c48395067e042417082ff025e1b8c1f880cf1d7a2b545828b3f15bb49645948abb1675033e7df8f0b1f2241d405b802f019e451a257ca9d052e0cfc09983f1095e3a440578f0a895f0a5c19f813307e2504c2a98021079e36346c483951d7a2b7456a8b0516750816a09831f040a3a6402784ae95bb504c2a98021052e0f3c6c68d89072a0cfc09983f115aa13ec5828b28895f0be41029413063e0b6456e827f236611642574add879e4dbc6dc84a908fe161254ac55b1b722a521abc33f0dfe1f9439a4185830a0d5a569c05d02652a3e1ca8d8d00422a746c48add15a60b0c5474abb89f61ec45f24a8fa5d6504c1ca8021153a36246c68add1b4a1bcc14b83cf076e2a3c55d91f520f2205c5635079959e2b443d5856109f641e256ed41327b24dfc5678ac315a22afc56687410f5640bcaa288e5212e2b729bfc1f926f24dfa55dd1c3067e1bfc17f891f15760b1c5508201285e019c3218264a5d700846c6839525d54f669bc91c2a5d70cfc9758ad905862b22975d37928b9492e31e93b2a3eb2bbc59d837d15992b763f48ac695a72b4c56e837d1575473e37486ef167546968a593eaa0f32b3c5688acd27e623bc3924a9d953a11b486c91ce9eab0cdc96b4a9d953a363419f93ff0e0a43743c5874723492a760108297079e36346c4839528260cfc92583ff03b22a749278ebd15aa2c1459d84fb16512c16927907916562b5c59384ff0f562c14817837d058e2b1c7aa8aaea0f313ec2988a9b167a47d43d685611eba518483d4ad5a49e2c4c56a8b1b163a2c643d68503205e2c0c6d282c7155a3d56104864504c12a761ff81d90366504c54e8ae715262c4c58d8b1d0f5a15849f388f51146169254ec3ff03b22a7492792eb16762cfc56e8b2924b21ec404b907928c23d52975d24f25d62cac56b8b27012e1eac8c48f54a5d714c483a8a9f8f6e1eb459e4a9d953e2a7454b87ad0a6241d292ccb29153a158459f4f5f95d23d7c594524b867e0b6414b831f22ca1fdc0994b0b8c422c1a555caab161547d654d809715b518868fa862124b147d659786231561473e8d593cc9ae30a5c1e78395299e35c28ccc60f0c122ef28b7c5210a9d2f9639288ef27d52c1e5f28b069ea72c9c591861f155d35c66c68395052e0f3ca0c916f27990086010881783b252a2010c297079e36341ca9413067e008440b94191ae23aec2a98f5322de4ffa74ece9d0a6614d46894e9d9a0a14e46964e9985f2035406d82d9285e538422a8457224e1d526b8d30f102f00846b84447a9724f348da84471a76210c0498205004e113c22a858480430a5c1e78d8d072a205c9e691931be2050c0a3802108b209fa40bc29707e20f3c18f8d8d072a506409188171c7a4c3c720ce41015e02aca0d8ea49c833984724815b1cf938f6091930f1c7a39040ae80af1cb9390672080ab28363a7271ec17302be38f4055941b1d3121f66968b6d1a72342c69a8d1f0c3e21f28b8cbc70a722f827b1c4fb0f6e41d2223c44708961612762cec5204d205ea09833f05b2154c38293ff102e07a48ff9372902f504c90580a32826482c74b8f530aa6205c28f9372902f0cfc9ff87050246504c16c878508d6549ca17851d23fe016c9cd85cb0836127214bcd8d1b120e54a09833f07f650cc0ec81d30d860bf417f80db2832048c0f3829704fe358c7a988169b1b0e54a09833f079a0feca1981d903a61b0c17f80db02460f34a1986c305fe506417e94b31b120a5c6b188170fbe154a6b1d4c90e362a546c680af1ac539ee73d8f149a770cfc06a8d3a834f074c0d34f5f86fa2b1a7abc7b1167d3c9e5938b291dcf1eac5954ebd95ce2bbc27d8ae89be352e44214dc582ce056c7cb40eda832050c07693cc97ff079410f4817902e37145ff8df09b8b05cc0ad8dc4902f0c8c18f8d8b102e057c6bf4e97889211542a8484390863a5c7b1816f2a713a5e4218ebc9d2703540974e7b9d2e029c7af4e79a15609da728c16f1ef5389e22695129b4b2b0c573837d1635)))) (q (q (q (ReplayFast.packedGroup 6 0x106e179812e8833554c7ec421380a6084a1cac1390ec50e4e1c9815d02b23ae21c9cf1302aa3e4a109c31b0646084a1bdc02107460e94233945284a716642c68f168467112422b868284274bdc05041e5a2e221f429c82cd185d0626029809e81db02c40568ea480d707643f4840080b72cc458a85311645008619f839500420c6c1fd81d903a6016c03580ed279a094409840eda826154c118822f0466031406d80d52832048c07681891c7a009c22490d71c81062696191271256246c49b892f126a24b48e7853109f603d443f40eda386094c9d9406b80420cfc18d87df07f9016e19f802106360ff43ef805b067e008418d83fb03a607641ca94130aa601ac37f91c320c60bfca0c812301da38f48c98e4081db0794191823b1d3101ae19f802106360fec0ec805b07fa1ea40d9839500d603b40c48c91192a2ea429984188313016c19f802106360ff43d483fb03a607640d983950a72062464789b716b62e9c16682c7181e314c3e9823b046e325ca17837b279a0bfc27282130d92322422390848313016c29c833f00420c6c1fe87a907f6074c0ec81b3072a06245d28b4309f60dec3e98baa86f71cf42b083c92681062629c833f00420c6c1fe87a907f6074c0ec81b3044e0e540c4837b13620b341638c0d18a2233c3e981af047608dc6458c93191a50bc30f941107924f3417f88d304261b24457914b088e17ec9f9840d0ac6138c643437b867e008418d83fd07f606cc29c87a9083106263d4841916b103b6035833f00420c6c1fd81d92826154c02d83fd0f52074c07685390dde0dfc3a080cf11d6239447688d71092208c0c482ff0e120d541bd8add168e50445b5437b80b60cfc010831b07f6074c0ec83fd0fa6106c5b8813725d90d561e08354831306cc06281232b0e05ea076c2d700d6016c19f802106360ff43d483fb03a607640d9822701da34d45f08a0316da1c343748337078204e41bd80db01aa2da46988619281e234c46d88af104a1fcc41880f51a3e0e4c17e81f122b2093c6dc80ab0ab606221c9c6c90e12137c696840d0bf50dee19b833f279a0bfc0f887091a5a187ca0888db1062093c02e813081db01ac19f802106360fec0ec94130aa6016c0e9839507260a041bd84af279a0bfc0f28709043e03b401e8df0895f14cca0c8fa5206204e427d8b6e8727016c0358533067e008418d83fd0f520fec0e981b307262dbc5a4841989f607a47aa439380b601ac299833f00420c6c1fd81d92826154c0e983fd072a04e420c8bf316fe13ec25793cd05fe084c364841b0286051c8da83928837106c9e644afa8323eea20cc395067e008418d83fb03a60764a0985530a660ff420c94190246398412686b51f8510661ca833f00420c6c1fd81d303b2504c2a983fd279a0bfc36484190837464c6f844198a66050c0a391b5002a0e4e00d84510896027c0468def0ac2157c84287d31a5101ae02d833f00420c6c1fe87a907f6074c0ec8395282601ac6858d1519062d9c5e6813907260dec61988cf1a265044469914b27ce1f4c68b43938f521f4c68b93e711ee4bb2035c33f00420c6c1fd81d92826154c02d83fd0f52074c1ca806b178e34245b18c7b0dca0f0409c837f0e824534425884f059a235c4768c2f2822033c4678e9c80d7016c19f802106360ff43d483fb03a60e54a09853500d62d9464083c102720dfc3a0914d1f4a213ca0c88ed05fe1b8c067406b80b614d419f802106360ff43d483fb03a60764191839528260b64372806b066e0e4c30f861908320dfc06788eb0492093446b90011cfa1ca4903803902460bfc3648709210e1f4c2234419a8260cfc4d78c7d18fe1c245b482fe87271b9429a87a903a6503c46988d5229622a40678b570fa632140c2c56107924fca067c37f282901ae5a28ba3078204e41bf8741267e505202dc33f00420c6c1fe87a907f6074c0ec83952826016c03580cf030a2b9c5498b1316322ab4372940f11a6452c9f387d31639061619f802106360fec0ec80cf00d6016c1fe81d3044e0e543e9818486af13ec3928201914216820c2c757239e1ea4a09818515222bcc5748ebd15de0f241ab41858eae473c0d982d70e82080454b8b2716562abc1e0870d066e503c469884922961fcc0c2870e840314c41008a9b167a15849f388f51146168a100c5310eae473c27d872503d3237445185a6819f01ac02d833f00420c6c1fd81d303b20ff41ca94130fbe2bc458d91cf0fa62b52035c33f00420c6c3f283fc80b7183c9d9805b067e008418d83fb03a607641fe941306fa06bcac487df1ea6154c1c9841915462adc5468aad0a6213ec04b8f5080b7183c19f802106360ff43d483fb03a607640d98323072a504c384945d040e233c10c82ff01aa4ecc8ac87d30fbe2a5474c823f15561244035805b1a8d01ae592902709be148c2c2405b962e47d47af8b091eaa22842d24021819e183c9d980211ae234ec067805b0c1e0cfc13090e100d6019c038820f040207a414b861d126a009a14bc931004d07a6494802680b707a4067860f00420a5c1e7831f1b1a504c16c88170aa6016c3108f53160e0df447d809d072610645518ab7151a2ab43db8531012e06fc7ae91651e69106630f82c715b10e4e56d82c715690df61be8d21165d0df61be8ab10c222aca1bec6190c3e2cb202dcd71153a) (ReplayFast.packedGroup 6 0xe5c04e41a780420e941d184af01da4e540f283ed03a60b0c0d3409d813a50ca161c2c3028d09de1ca9433015e357a0d3cd8b034d079607684af00420e949ca855281db12bc02d8021074a0cfc16c827707da048c87a80ed0aa6079496c920683cb154c38484c90812129c94340ed84ee048c26285a305b20cfc010839704ee074c1f6812300b643d4103821901da12bc1d193a90b8a4fa41d281e51796106a2e2c71b224e481c0139135236a04022d1c02107464ea425783a5059a051c7798021074a0e8c25782cd028e1afa20dcf09015244bc7a8427780420cfc20d80210b460fbc02d870907460e5c19f82d90be2171400e804d0092481c36785ef0d520af413b45f1881617bc35785f08b8b0cfc02d90f501aa036c38480270b8a199403b863b0bdd199621c85ee8b470cfc010841b00b61c2401083a3072e0cfc20c85a32b2a09ea2d1c05b0b4618e4855833f083200841d1839704ed168e02d833f0b4512be02d833f03b21fa425785a3841e18ec200831b04c1131e21c8134895f076419f8133093600841d1833f03b21fa420c83971cf110661e6840086f7054c0ae8d7881db016c92580ec84a31064779423b8cca3b2caaa8eb2842720444128ec31d6e0534768417f891a0622033cebf1de60564759405b80b64e5401083a300b629dc0bf80df0e16019c11d8213286508ee010805b01be0cfc1f6812e84271b4426341a7847650ca0bfc03904a101a640b8b0c80b7208c06d80210746022c42582f30b460dec1d2805b1d960764acc814680b70dec2d1802110460bcc03480db0746022c02d8397067e05fc3f4833f00420e941cb83a306f6168c41182f301b6212c0458d8305b203541098edb1d7e3be477e8153050e1d6c567417f8366426cacb8ef70d6a12ba02dc021074a212c02d81d91046036c1d1808b00d203542d18397067e0b640998755034e50647658ebf1d3e054c0bf8a988427506494581a7033e114422a821290470cfc411812e904b20948868eae904b05940a98eac904720942d1802107460e5c1d281d907da212c0a38823050e0b340f28d831db650cc1189378909700842d180670746515c77948258b460dec01083a3072e3be4411c08b0122005c9e14817902e14e42998ce6902f335429a8cce8ccb19947c181611fb119960b4816f1ee1168e33281d9067e168c09747e181623f722d1c66503b201a406d85a305b20cfc3aa87d581621d8e0548f2e8eab1fa4200831f0205199601083a3074a19940a380670d7d07a60f492fc8d7f021409580af0152074c5348e848ccb0decace44b991b6235445591210bb21afc25c40ed8dfe1c54010833f05b24ecc39a83f707de04bc099943304aa4a02034c02107460e5c19f80690e2a1bfc39a83f707de04bc076943301aa02721cac0af01524d7c72a423b9c9202ac9af8ea4835f06bc05980b11c9106be76880af1cdd04ae7ec80b11de503b619f80db00da04aa02dce9d00b5027641181eb047609da034c75500ce0dec01083a3072e0e9419f80ed03b2074c034813101b60bcca0c808b013a1994166936503c902760a381af013a2d3c5a58b531ec62d420d7cc11181a302c7b18c0e828f55ac0a387d51881051e29c8535185d027604e813915862b345638f63159d027673080af1d8501a6010807100da45ac01083a301da4ea4091806900da01c41f681d303b21d54033837b072e0e9419f82d906021b0c36486c5214a02740d781470cca0b0e16681e583ca205c29a8531155907965e68be10a662ada0a3c12300d201b403882c30ec655ac0618147236a42148f78b4d20b6079437987d485870b0c7888edf2a8210e478742c3815210e49af9353188a3d6204ec09d05861f843d191b501861d8c5c3839510961edc412484b96fa0b1c5fd42c38cca0b0c1668b87154614d45c647e18fc22e1c1ca86f3104b2dfc1638bfc8de71edc3d68c4c872b3d740548f1281db1d54033802107460e5c1d2836b067e04bc099840101b601c403483b7079e0f441e6808b013a0e540764665a00620921cac2c3059a2e3c5c28b4115462e345c48b8317161bcc3d58665072903b6076849b0fc355ac3f08b8681db03b476880a91e691d56033837b00420cfc1fb812f0266036c06a807100d21fa43aa48259e220a1c76f47558746022c17983ef07ee0e5c1d287552866208e0f593bf04f9205e8b88aae8ec755ac3b187e18a6a1f562998c328ec72e1c4bc92f68eab1d5421c86208eab1c641be87551d3a1d8c2e98dcb016235f23b1cd9502d2378a3aac7191b1638a46f382852a811b5622a80268cf702b474f44af8cf61002033c4af03b20cfc74980668b43148428e80c280cf12bc01083a500ce16a4232908509525562033c4af067e168403346219bbe02c46c845a1863e07642da840080cf12bc0ec844700420e9403383d10faa16a423291ef0aad019e01084af03b20cfc03382f7025d07b67ee81611f0d019e01083a5095e076422386211c4e0e8c1cb833f05b21684033830101b607b433dc3cd04f507b620582d92866481c0f6802680cf1b5420586db0072019c90c4621895e168e0ec927a8b4347fc3aa44af80420e942a9939500420e942a98a77074600e4257825184a22ffa257c021074a154c06f82d9095e0fb496c90a4895f00841d284470aa5019e01c806724d9111e19f80df025d)) (q (ReplayFast.packedGroup 6 0x446418391148da70d1c39946cf868e1f9cac146bf839214d442d92e087b30f6491146b987b2522a357c6f1070a0b92354c49f019612f2332c6fd2871191e292857e89771ae435e84ba8bfb00dc03a45c581e604622d1c7cd074a0ff22bec333108220ec3f788572132044220dc6ff27c90c5637f83410601041e0838a8085bf03dc01042dd8c8e4eca08bc0f309d6045a152c6f503ea293412742778dde0b9c42087f110f623b425d86bd0ec906b60d6804d009653120d6c07500ee095485241a78b2610acaa740ed857a09fa04ec1d7013d022e0458281264615f404e808b051a0a14ab88de8813b022c140932301da022c04e828d0b890276076809d01160a0416e82d9035a18ec0d38222835b022c14082dd05b2086c0d3c03d1b0102760458281062e0c2c132809c81db07c4076808b050200e4a82825b034e38e414681ad1b1d03b60458281264603b4307808b05020c5c18582dd05b60a3414282771bd103b6307808b05020c5c18582dd05b603b40d381ad1af609deab1827d013a115c7cd8264835b022c140831706164ea4132809d1bc9069eab8808a81db022c14093230b3a0a1c045409d8dba1b2c16c85e90439022e076809d01161ac48b980db276255f424d81a681db0c2c04586b3035a1ac43658733013a45cc18b82db01da55849c6932304c219f41528bbd04ee00dc36586df0632126c03684df09921c4c6c380b11ba903b6185831501161acc0d684010d621b2c39986d9013a1e8406d82df0092458499195670d0203b216fc08b035a558413b42a59bba02c46c741ad81161ac418586cb0d661ccc06d831705b606b415282652ac24e3436e86cb062e0c5418583190bde46646b280af1b1d0a962418467093a0c5c185912f2b02075470241ad81b6022c358830b0d961acc3998467013a1b7418b831505ba1b7c16c82df09360a942d180492622560413086652ac24c8cab391e10d020ff426485fd22c21b5420d854f1086248c49a891d126e06b449345fd8d961b7c264831900da4d346fb45a381161ac421d41a786160c5c04586b104ca1b2c3598733062a1b6404e87a105b655849c693232ace069c34083fd0a7617f46cc453ba1d647a43d787b90f7634da152c6b32715022e06d808b0a76364c2d182a50b8b02bc6b442a5862e0c541858319225e4c44934817d266e37247188fc1054a35d22d1c08b0a76364c18b831506160c640588de08a77022c06d809d0a761ad435485a30d5e37422d1c08b0d523744045853b1b021ad404e8e0901b617148cd9269055638046fb85a310ce37cc9388dfc8d5f120c18c805519d63022354c0b11b01168e46482b51be514ee2be853b0162374229dc57d08c6027435b80db0a7638ec32685a30be217f60578d6c8be3120c8cd843901a212722d1c09d1c7601fc06d849b0b6216dc71b8e2d1c4617f423b930726e236f470c946510e235b229dc0db0afa0c5436c809d0f42120c36f85a30b16126424d85b10b6e17f49b880af0a7638ac7128d5d1c36384c3c884d123364c4461d89fb0a5a479229dc5fd26e2118c03f8317062a0c2c36982d90eb617c468088b5117622fc4458803228e1aa429d901d09623564a488db48d53145c28a8d612622371a2f8cd6b1c6638840249197260e36ea2d1c0db0afa168c8cd85c5815e35522d1c0db0afa027435b85a30be22ee42e245f1a65a10e42e2c0af1ad5168e15580db062a1b6404e87a1090619342d188c3241217c421c8433271617122f8c483093a112c5dc916d0b8b02bc6b045a38c9a22dc05791df0b4612748dc8bb91ab9168e21c8d548afb022c6c044af916a21d415a427784ee35140598d7684ef02bc0588d4e828f118c7e0408b88d24c548c9859d0fee37b436583170616097c36c831505b60b640a381a70d6a1e141fe827707ca022a13bc4af1ad9051e18a830b05b60b6413b8aa9028e0ff2257c2471bd503b670680ed1392272c3d589cc88371b6418b831506160b6c16c89b3138a268c168836d12ce098432186b514121e8481787b31419036e20d8d9f0fee036a20dcd9f015635521cac6810f56272a161c5bf1162226c2ec42a585b20b7c85d414785b60b6413b8aa9028e0a941bc837f15490a9616d82d917220e44553427785b60b6413b83712ac909de16d82d9154a0db455341e58a6a1d920a3c2db05b21f7c5d48b9d06ee2ada045c75d011503b61f283e91b99027604e956d1b3e036e0548d80813b1fdc04e40d58c2e282204ec6ad013a036c6a280a901a9036e05580af2ada35ba04ec09d01b602ac353956d1b51036e3538d68813b1aac185831704ca03b406d81a70d961ccc18a8319013a35b46b28d510ba6051c5f3409d8cc61aac36c86cb0156079413b8785054a55b46d5875d01390a96ab68d9a84ef036c53a829b16f50796055956d1b4d069e9b18317062a0c2c18c8d65049235420a3c7211ab503b6185831704ca03b436e86cb054a17ba076c6cb0dba17a206dc03d29310356ab68d48813b0c5418582db05b20ff46cd83e5011731ac63b83772ab9016e2be83dd020a1e8c36b84e2804303b419f813300b600841d1833f013a0a8404580db21e9027601080ed00b60cfc09882f3013a18ec131409d81da4e5401083ed03a6079425783a3074a069c13b8147010e027438b8d62813b00841d180ed07da0cfc09880d501b6) (ReplayFast.packedGroup 6 0x31bc7ca80c5161e2a3c201479399460b445e182c918ae0b3c6158aeb06662a7467483e107ca1ea43c986430c7633dc3dc8cf904d631e45768c6f15df0ea489b4aed8c1e33bc3408aed19ae152c866935895db1b9ca7b8a6d03aa2c3c5af8139151e20e442483508f27328c1688bc30592315c1678c2b15d60ccc54e8ce90f5208c44ee826104ca08341048cef18de501467b87b919f21a0435b87470b62124c34e8cd719e64ebc308879325de13a46704aeb86522bba199c33310aa212442c88d7107a328c1648c5705a22f0c1678c2b15e229b45758311067a0d2c6378cf727f64d6c93e8ce919ae13dc67085b1246d2bae579823104c208246378aeb15d92bce30786430c7633dc67786e70e4d2bc61648c5705a22f0c11882cf18560d241358c7915e62bac637820915e22b9a575c36d15d52bce1a4808b04620dac57986b916be2c146378aeb95d633dc876864319f209840f886ae960b0dac1d48b0f109e33e2579c3490d861c5467b8aeb18de08241808af18246097a575d2a52806183c0f882608667328c1648c5705a22f0c1678c2b03660ccc1a48aeb15df0cac19a8c6f19ee082432194b48667328c1648c5705a22f0c1678c2b036629b41998aeb95d62bb61358c7895d70ee41f5836b06da0dcc637913719f12ba678d80a91d612b9e10493a48fe70d0c1fe41b9978629b403d805f037239a2201ccd70a96100a1e2c785177e124c97a40dd81de03e41e287f281af0cc44ee927d25ae141c2778cd714da3384a0b94550e3603f425180dd01ae015c193958b24ad2b761628c5695b70cec1d183fa95b3089c11486b918ad2b561628c7904d6315a1e2c3c516bd12ae37d84aa9587146c2aa4abba7ee05dc410884c956f45f496d417982ee01040bc4ab5865e501a559cd2b14fe13dc68c4931923a248c0fa8930829b44e4020814d1d952ab637a81f5258d05360a68ebe8403080439445e58bca29a2395c5070e552aa619d83a307f92a9e08e802095471c6411e8326953b1eec3de82d119f233dc8768bc28d7705940b58eb08bb74144a99900880cb011408680648baf175c35d85da9537565c77b489fa34a227a54cc37915792a5e7e08f8295032a345404a7b88a24dd2408c2310d711e4e6dc94f103b51c8e15192648d7f0bcc14a939e8b731d8c9cd453b8fd64b3c0ef419b8b724fb20b0c193286d01060b7804102aa3eba068d32d01a2466a020c1551f5a05540578e5f08ca05840aa8f970b6e010421c932d16c101060b081551f2e010429d80a9018a066c3168f2323360aac7d58fb31f620d961b29270833711942db851b22a611fc8f8870309922e4c20486d70b0215fc0cd87c925b514ee0b081551f2e16dc0b680a91e463e7c6e08dc31f6e0aec9029267214a50ea020c0a9015e05840aa8f970a7601047d6453b8b6e14ec2f886b11cc914ee3588f28808305b40aa81611f2e02bc54c84650b6e031404286bf080e11f43168d4b1cc635347328e4f152e1e049cb932d00aa238492093651cb653d42a986a70d661d0c0c982490a3e0104a13879f1cce168429d83f32a3d1afe0aa8fab02aa3ecc0b6815502c23e5c0578a991e4605840aa8f97015e05b435f859c8a171c8428546bf8b6e16243c086a70d6653d42a9851d0a3e509c26d879f0e3e1afc7e288111f911c7e30590fb047e427235fc5f70e3e399c7e386bf225d1c7e3908d3d1a7e1eb469746bf8bee13446938d231a3634943d687930e3e1c8c28386bf14f6074c6594a999cba3c84815862d0d62466c89792690d4e1acc7d08fa31f4e43ec9fa929d204e3ea4a36902e952f1e04915845929e92a568ff948095271e043bc86b68bbb0a7432c90bd0bba543a548cd371a721ee465f4a8f819a0b9a3a4c4e914a91d1e9ac87490e8e1264249845a951b2a3461087ab183d2a363d987af18952a066278c230f7231322eec51d08a2177253ac29b26a129a619d83430441293622b802507960f3413f4a1d8536023a4d9c019003e01da4d8c4490032023a4d1c76d054608ca47dc33116a923d638184c28edb1db43be91a891d714543ad927683d707ac157942285ff1c1417f48bfa5ea4612450c577218d18ce319908a90ff145423b92bc90fb146c9f64871816e535a21fc45f0eb610fca9f485b828a210a3e8c7d10f41213e3a08354909708c412f40bf851a02fc7ef47638cc20d7c63940bd817a00fc17984bf01d502fe14093230cb202fc144828508ce3f349c685e71f9e374c1af939b23521d8c25680a91e5e212c0248ee08ec7116c24187628a4711fc291845a817f02fc1428fcc817f0a040f380bf044600e4425c0af1cd520963b58afd16021ec457c476b8ed62cf43da8b268ed71ecc3de8b2a817f0a041428289017e1dac9ce938d0cb24b8c412476b8cb23f2c3b5882588ce1a0a3b5c1e70ed6088c01c80af1cd11dae9c6874b0d66442205fc46b0cb24c8c341950f0ed61dec7e58dcf2352079c9c692d106c602bc7348039017e088a411d19b225e0acc0d5447988f20ab43c88690902f1d0c0d548118b26551a301c7f524c2485a02cc0590c06108221bc039086d1f9e28a845f24361d6c2c78765a57622ea3aad48724a51b7e550805f1439153601f9326877b0b541de90a90d5d151e2a685468dbb0cd40dbc1b725b91b6619a86e9037633b487f91408dab070c06485010f72))) (q (q (ReplayFast.packedGroup 6 0x2d7a078c34b17860c4437f8c6f0dfa335c37c8cf925ce21043f78839115e1bec67786c901fa338426f840d272633cc36382c518ca315a070c0df194629b439c80f102222d7c0dd80e082231bfc63786fd19ae1be467c92e7108221ec41c90f101961b8c3648111039e33a408dc0f719c213ac24f80f309aa29542ad852f0b79044637f8c6f0dfa335c37c8cf925ce21043f786c901fa338407b8ce909fa0ccc7f940fd89d603cc08d40f7820a54d2078c0df0225038637f8c6f0dfa335c37c8cf925ce21043f7832f01961bec67780f1022250143178bc319e607d412287110779037e37f8c6f14da0cbc37e8cd701961bec67786f919f2435430780df156a20fc41894050c5e2f0c67981f500be4c0a06fc32f06d60e3c1bc8c2b18f20f2c3f9826b1786315c114805f0549035ea068b5e819f037c06b8cf71946038467c80f718de1ee43728b0f066a033c393872902ee29b436a84f719ae33846578b5f0dba2154424884f18f20e7481780fd06220cf491b85b3037103f607e88cf19dd05de30786e5067e03f46778709042a19f40bb945d0bd629dc472839d0db6335c4248c7903d22c145af40fda82218445e18cf3046a0812067c7b90dca2c3c19a88d511be22a488381b716be03f453681d501f2111c66b8539019e2bc207ec7b9066a237c88381b716be23743f781c30daa0fac66b83b9195e31e4670839d2812031457380fc82ef085419f8a7728ba335c1ce8539019e31e207bccf71946038467c87b90dca2c3c06f80d7066a03dc3938b5511be441c0db8b5f039203f61688bc281ef33dc06b80df161e038467c808b19461ee437283350c1e05dc5af81ff19de03f407b8bc3041a072410391fb14da01740e1857c840f0d24a5a8aec81fb0b940f880fc83ff33dc65187b90dca035c19a82d10c222f0c679871903fe49f446a883b03920b9a0ffc1ff14da1b5427b86f519ad07fe1a4881115d9072606280c714da07540d4c349269105de3078cf701be2c3c0708cf919461ee437283350dba216441e82e505ce07c40638a6d01fa33bc1688611178633cc1a4932481fb183c33e813481c3035c4ee87dd0d0203843a38cd681c333dc65180d701be2c3c0bb87dd0d02038463786eb066a2a3c420887b074231e441c884907720d4407e8353074231e409c8b5f0d7a04dc06686eb035214bc3c186c9039207a628084e914da33842b9908483931bac25e41a98e9212ec67085010ae6041453681d5035606a4411936c82ef33dc65180d701be038463786eb066a2a3c420887b104220e442480cd0d021f744ee902f01b214bc1688749178633841f483e102ee05ec09b80850552082c0ff810701fa1e1436481c918f209bc1b4854716be15bc36c908514d9072609c953516bd03f639d874b06a631e2070c6810fba277438283a90789037e06b8ca306d603f467c8b0f06e20e0c63c8c6f0e961c143ee911281b31f7488d40d79946035c63780e11856036406f8cf901fb0e2c58740df95de2c3c5e1837115a903660708c2b01ae31bc06f833f19ee328c67487bd01b22bbc1d48b0f1786504c46781c919ae33bc27d85330c3e07a206cc0e1185633dc06b8c6f01b223544548ca319d21ef467c87eb0dca40bc1ce8c79161e14d4a0a40e1859e328a06fc0df17860b4465140df9946035c63780df04122c2206fc0d718de0cf46748ca314da073c67b850701b2237c88388dd0fde1ef419a80df06d60bf49ff870b19f21fac66b85310aa63d8a06fc3eb21320eec08c8c5700ba212a06ccca319d21ef419a89dd25ae335c06f8a6d0a0e1ca439686e70c1e33bc07e8bc327d20cf410780d901c24b0c13040fd866a1ca43738cef0e5a03de30c8cf30c522b7206fcca3066a33a43de92d719ae277419f8a7701be03f45e1941115d633bc6158207043203dc54e941119de0cd4396861919e618a41608c5681fb328c19a87bd25ae335c06f93e919de1b9c39484ef01fa338206bccf7194633a43de8335161a035c96b8cd681fb0d2407e8113025d035e67b8ca319d22c1c53687bd161a49f42778ce1254a2bcc375833505b620ec42b81d101ad0b6e30789dd05ca0b9c0f88249018a2f0c1a493251195035e6518af30f7a0cd41f58ca3077231e416d83b7160e29b43de811305a2035c1a48bc2961b328c6748cf7066a2bcc46f91070f7a07441f583bb0772315c63c826b16130b3c6154b0795e61bac3de83350a0e4fec0e788d511ba237c41d87ef220e0b941f5909903e20eec1dc811918ae31e402e824704d62f0c6158263211218ec6774af387020db46158af198f209ac576c2c918ad0cce3d487bb06652bae96b941119ae33bc10a8a76953b13bc0988ce100ee013ca2a4793869203dcab481308deb32bc6704403a96a09e2199d0b719f1044e65182d105920b3c5e18c5718562bac19987a9153a33a4201834b19ee1ee467c8681022616dc3c4411399460b3c61582d117860b2462b8aeb06660f9454e8ce908060cf4637834914da0d2c67b86eb0dea20ec46a88410fde06cc58781db018e50246708caf19ae039ca7b85010c1e044c02e80af0932098c5318eb48deb0b9c0638b0e8807328c1688bc30592315c1678c2b15d60ccc54e8ce907ca08c43c988d51076100c13081f1041a08246778c6f0dea0b92201c7a90c8618ec67b8cef0f721b9c67c868115de) (ReplayFast.packedGroup 6 0x37606580dc8abf25ac3db896489ab186430d89d886a31a9c1a84421811e0bbe1778ee505063b6a1a8d1030cf219f404585f5014e115c0128409080e0f1424f841306a21084142827d06be12f49cd90050bee404225ec4071bea17dc70544bb84c60994189939a894b045c4c2449f80320a2484f8420878b0f144c0897f12ea1edc24d8978888f102c204849f1372272c1c087b31352111c50c449f881610241c783890f5626644d689cd088f1c2487943bb877625b2210c4071dde17dc77d4413880e40842fb902c87c3102c012801926021bec2f743d58c2227621dbc3b714210f164bf861712f90ef64bf897d0c32254a1ddc95b0f7225aa1dbca0f0f72271a1cec46128f214fa13bc15d1f3d029e13b80b1014e3f8a13bc2771df90e4e224840b08121dbca20438b81623bf21bfcbd700e6548a1a8c019287909de3fb8e8f014e02cc7f141ff86da40ba074c70b0991029e05381ff04ee009400c8407207e3a3c825842b01d2273c1c5843b249e433c31e899d12be08841bf89e281d3101c81f904b04ee3a3c21580a703fe0064011835108760e4c1ce84fd0a0204345008f8d249e03a21ced04b004a006448784fb122a493c867863d120a0884480837f12210e4e13b8407014e412c81f8e8f08560d4421d840926de0e4c27284e90c8228021c9d04b004a00644f784fb13ea493c867863d133e08844b089f106ff07d4809435193a6139427e89d1224e2422162c449089e0a96a91849c814f09dc2db85b104de101c2c5801f089e40fc7478efd2096415482d8515082605f404f80a684df00648d041ffa0960a942db82c51dfa09dc22b84550892102c2278407058253d42608e0d207e3a3c707802927ae47dc8d4902f20ca1d141378463052602240ff87f920b6217c3fa42a5858a3bf425880190812008c26284c324d611540118407207e41541a8815d1f72051495c81d505490d4623082771d1e101c301905b2716029e0538f4e858b00649879179098909de16285b7209609dc17484c484ef102420382c50b62136c2db8277207e3bf482a905b261e13447c684b713bd0b1613b8449089e127421c82c506a23bf4825837f0717278417389e686ff4c3c8f584c486a3006400f93e285cf1024203850709de242c9b789de85b71c042f442c5896209dc22a8efd20964bc498782e720a90a968258407207e102426d905b09a216344f7427788aa006401182db205e0a94a7a85b704ee0b0409180e3074a4d1a152c2c5010a008c174839306a245ec1608f8d0812101c26d816f20f641b483a82a529790d460208f6a866713a4280890c85d30064204802302464ee2173c4b71f190b164528019003e113c203909d013e4adc94e892d05aa24bc2f890fb1266464416242db8892006400f844f080e0dac13788a5213a027c95b929d125a0b5449785f121f624cc67f82c5880e4fd4162855d12710b5624d8c6c858b41fc83785f721010b0622a8409098a132438194f4854b12c482a827788aa11249b3426f82da056c0b98277015209ba13bc15b003e113c8598fb884df1154224844f00463d7478f8dad1e5616dc4684245924e26b41bf89ca8433013c02584de84170c448a44207957a54c456042058d9254f20ffc5a9279e451432341e986ba0a74984416b81ce53540714163808244fc7c1411b815e3a1207bc11b01ee059c0b581631d6d07962af856119c1073e3ed86d283931f1c899830d21dd06ee9d98bd101d106e61a48810836f1d1437c87c70f0905ee372873d03c905de1a1914e82670e943ef833b2965046e7b780f71d5e05c476841198e961e2a08bc9930f72264208ac7b90f662fda089c7c921dd044612b803900f642ac19f821a81ef03dc7be86bb1dd503de7b78ec881e3129426140e1879e0f3405140df8dd253da06ec49f022e203c25e40d7839a0462034c6e50f6e1ca202bc6e30df21bf437f86fb18de33bc16a80df069a015c65180e117860cb40fa80d717ae183c3178cf30e2208ac034841918ae03c4062812f025a037402e882f260503c60fa832d05aa0ba4152883900ba03740994069865a335c67c81b303b22c3c0348391151e03345568841104202bc0bd40e1a80a035e02b87e51945015e37d8cef0dfe31bc37c8cf90656015c35781f501e22f0a02bc0df00ae2f5c0708839115e035c5af80df00ae2f5c37c8cf90dfe31bc19586fb19de1b240fa862f19e61c449c9822b081a0ef49b780f519c103c606f80570c862f5a06bc0df00ae2f5c30786ff18de0cac1ef834d0df633bc365871501f2044c9a48133018a017406b80e18c862f0a06bcad90549015e37f8c6f0dfa335c02b80cd161d015e3d486f919f21bfc637838506561b8c173883b10ae035c37186f919f21bfc637838506560b9c3f888ed0f52037c1a686fd19ae1b2c364871501f2038413b933518f20f543f18ce909ca3384842936f0af6015c210909115462b745e140e18dfa335c37c8cf90a621f8c67440df8dfe31bc37e8cd70df233e437186c914da037c3d480f119464b9c0708841039e06ec43d8ce916be03dc67084eb0d5103c63f280de81c30cbc065838525ce210441d87ef10ae03f4998909919c22d7c08a80f709fa33a206fc6ff18de1bf466b8a6d01961be467c86e30d92037c65192e710722104878887b022203c407041118366073c0dd8ce90236)) (q (ReplayFast.packedGroup 6 0x16e620584070d3a18322afc3e1133203f412180250032157c33e82208abf0f8407e80870cfa27140fa84bd8d62403225dc1391f3d127e3dd87bd14290b5616a8a150f7a280a1f0c2d101f90eee4b287b525ca25ba1caca170f5e285207ec6b101f90e464e4839513990e3e1ee90ee8653029c4e589c90f561edc4e6935713850a9e1f283e91f9d05de1e58c5e81fb021c7008e03014e12f407e876d0d0219e4814849f07ca25ca07ec4bd01fa08cc0bb910307c105de053808702ee0a9c1198329061e3804205840907760cf41a483910abe27244cc89730dca1eac3db838f139a270c81483ad108a43cc3a885710e0e12ec4e089bf00ba13a406e455f8f720b3c4bf42a793960b3c4c040fd897a05dc194831101fa021c33180a7080e19f42af834b067a0d241db82a7142a272c50589a9122e1bac1f285bf0baa22b444d87f111aa450497789e909ee21e44fb42a782ee12f433e855f0696029c15382d5139215be3db89c285ab1ee43dd8a00854f029c25e81770cfa157c1a5834907220cf416a82a6872324543dc890685ab0f944cc8391124d0a9e05384bd01fa05dc33e855f06960edc19e80870cc640a415182a704c63bdc0548f4905aa27142df899913920ca418884070de21754456889b0fe223548a092ef137e13dc43c89c085ab021c053801907d20b547ee455f82ee0ca407e80870cc6029c4b483bb12b625b44b39101069a0f942df86ed12ae24042ea9427115a257c3f89140897b05dc04380a70032007c1a38343068a25ac48084bd12da1edc4b280731d1201842b744bd8d0219e424f895282ef03f40438e011c06029c0bb876d20520f943408679093e254c4b9897d0be220ac894905f12e21a244c1449f810e3804701876d2052113c224840b08ae4924012801905064034111938d0e96442215fc457004a52cc1c083fc82ef0afc35381768597007cabf4177810e380470180a7081205dc2af84bd05960f9424f90288abf021c82f8177014e52d4131919b280a3d241568993132a1eac4c844bd810e12f441590e8897b38047018409093f16e44d142cb814e27344e587ab0e7227220bbc08720be029c24f82cb1fba05dc1f48985055a3d24874919b04c50b2e24f808720be0b2c0438019003e529c8d094d32aae3bda24fca7d296a1d449c642cb803e113c24f82ad0595127e053873909490afe0438e011c06029c4b682bf0776256c39983e50df60f5481442bf8d4e293415f80a7093e25bc3d094a70d8a16c4399855e893f029c3d5873912d50e061e5827e857f021c0538fdd07d2256c1ff8401083250fa07ec0fd080e0afc0438e011c06029c1c0862b07a90b2e0508f4881fb102c203860906360c3c2fa8087014e40a41fe80fc857f17d40438e011c06029c3b68647205203f61f285ea810f102c203860f059603f40438681057e12f424f861f0c3a275c89d895c857f102c2038a0f12fe181489d869d12d60afc4c8449f810e19e4340808b0596183c22b84490816009400c844f080e12f430f849f0e2e1d14924876d2212088c30186558d361812301c449003210844be449f8116029c30187b30f6217ac24f86478816101c38c86090eda18a618790da8c07102c2038a13227625ba2f5c40b080e271c89d895a897b19e404580a70816101c50387190c0a182434d876d061e0c6c50683fd0f662712043c0fd0596183c2058407010e12f43538604897b029c5078a110c461edc4eb849f893627fa043c0fd0596183c0538381141e0edc50889690e421eac50991291266127c9c4867d12fa021c778449f814e183c07e83810596283c50887b713fe104c30e849b13ad0e06205840707021812209c40b080e281c89d89668703102c203913b0d3625ac4b687ab12dd03f6307840b080e03f4304830f0e71073e4b687af12dd03f630791010e2a022c16580250032269407e86810cf243e437c876d043e25f44b481cf03e60e044e340fd8c1e0b2c0538a1101fa284c3d790d5138d03f61658a110c1e03f44e386d307a21b1435387d081fb44044d286f1014e1024203832b0f760e144ff8bd7284e244c4f2914110821fbc1f480fd13e615c426d437f8e2e0d463a291a885970d44165860f097a08cc87c837f074a0b3c2be43a5939218444e2437f86a212f4165860f046643e42be837f004a006411185f5074a17c424f8412897b0d440538681097a1c742f5849b01a917c641591290ca912f61bf82a30d020b2c1a880a70d4e104c1f284bd280a03522bdca0b0c26276a25ec4bd280a285225ec49b014e50142f88a0086ff0b2c1a8808b014e00641bf80d509361a9c25e857b216a0f54177857d0d0217ac5008a150be327243d69129142d17ae30889fd0f6e282a2bec97f0c2225ea1eac45708920f522bdc4bd08ae11241f2841307ab1db414e868281ab0f5406a89d487ab184c1ea437fa80a0b2e1a8860f004a0064165868106fe185430c8a092202509c110861513c6186c4ea8a0b08aa112424d89fd0a9e0924298900886ff183c00c801f12ce184c308895d06fe25aa165c3510116183c01280190466087c2bd82cb12ce18444b58715220244cc3b68957068e07dc4ad838187023ffa165c60f0c2a18645049133068e0b2c4e2457b92f618544a943518bea183c053867d0cf20d441f083bd059a25b44b587b70c2e25942b7c49b12b9) (q (ReplayFast.packedGroup 6 0x493c37e80e3099103b6ac28ebe81bb36c43b7409d812e3cfa03cc26f01ba0274035859d00f2029c22a8019003e008c1ff80ed08320d1419d810307320e9c0a480e3029a24dc49a82b10f561d6c49c86a1294e4f242d481ae82070274076841906760d141a183130b7201ac03c80dd07fe022c0538025003204cc9ea897f020626043db87ab12f2260c53e8113893632e432441038816006420480230ede247c071823a81db02741ff80ed0732317a06ec09d068e106422b80250702100204ec0790892006406e86410c8626cc046810300d603741a382bf00f219042ce80a70892113c24e809d08aa0e9ca7a8023073205242248019089e127436781d901ca019c49b959f0eb6046a081c06b00f2037438a86410c86040c012834708ae52cc13c41039362022c1f6813312a625d44d884490032113c0d680631c8602a4729809d09390376035808b00f2115400c801f004603744d881030266247c08981d703b202740a293c92b3e16dc08d815d2b0904ce22b8025003208cc63983972256086a089c3ed07e626c403580a708160064204802312fe25e448f87b10f6e260c4c0871725aa1d142d1876f22f61e0c033870301d5040e06e89b100d6029c08182cb013a0f3441594b30676517c119897f12f21ec408986a11305044e3d887b71306044c4c0410380f218a408186ab2899040e06e80ed88ae009413c40dd80f201ac00c81030c5203743c485b70d5603b4a26917908ae009400c82a904fe0f2c8ab85e507f903b63c4844900320b2c8bc932d105604cc31c8c6881bb040c314807908ae115422480250032008c35580ed03ae02740a2808d289a09fc1e58aa901b903b63558629014e115c012801f069e0f443d094a70ea24adc076410388aa008c1d18399074e052408142b98d4209fa081c3ed00f2029c22a80190812008c35591a129ea03741a782b10f42019c362957681bb1154a7a80a70032008c2d881d90f4a038c0338937126a1eac49c4079814e115400c84090046101c03c826f21aa0ae408183a307320e9c0a494f505d2126c2d881d909b6038c2628067125624dc49a8923125223f449686ef06660cc403080dc85d31154a7a8449089e1274158806705d2548a158c937126a1edc497410380d601e415c86b707e6435413780a708ae009400c801f020608cc13c8c7305621a841cb839b069e468c24d81d900ea0992081c0a700f209bc86a806b0b3a0ae4045845508161024011891f07220e6c0a481031c063bdc7d9876f02ba413a081c97f0816101c1c9913b02060d821c9c40b12fa0ef42be935d22150e464bf845529ea26043d5875b1306413c0f683c486c3254c30f897a85730d8403580790d6e082c1c8859d01160a3415c80b1026a3f74a56897a872311542248399015202c44198f2e8573006400f844f015e02a40588dd31e5e0ae4735436184de01ac76583610d6d0ae605087430572523c8e64361803e464433d435f8aea2112043c0871ded08ceace959883db102c203865480f301ac0f68019003e08cca59834500e609bc1af80791ded0d7e035823329660d1c13781ed0032007c1a280730676102c20386290c12112422782a507fe115400c8023093616dc0eb80e310b62aaa119c40b080e18a4304806b0d6e07b422b8019003e113c05086a507a2418c1fe834500e608cc1af836100d6029c00c824d015e25ac4b2959f0f6e45e43c4896c86c3007c22780a10892006472980a9011a567a1afc06b03da006400f8457089e1adc20584070c52182435283d107fa0d1403980a105eb3d240558e88846701ac0f68019003e115c22786b70816101c31486090d4a0f441fe834500e60cec83180a107fe11542248023093616dc0eb808d01c605144218aab1642567a0f6c40b080e44ec2f886b68207102c0128019026a17a417a821a80cf058c03340879fba380470181ed029e05a47d9904f06c20e4c26091a880d71a9c358808700d603f67a480a901563bdc3fb8e8881eb3d240568fdc80d7007c035957e80f302bc744406b8d6203d407e8243010e006400f806b07224e34a599363068a01cc744406b80d6021c3588e011c0603d422b8025003e113c13580790eda4b4485983fe80f309ac03580f5014e007c2278233095601e41ff809d2166423c1a7407984d603d411984ab010e1ac47008e0301fa090c0538019072e0d7c8d18a7d26c60d3c744809d0936040a035c0f5079a021c3588e011c0603f412180a70032007c15e830f0c521db414e839107aa0e5c1af84ab234629f49b1834f1d1201ac24d80788723115c012829d04f90d3e1a78391140a1eac50143918f621edc50c434f942a285c3d68a00813b007c227809c86131c0c26540f581ea0a741f080fd059a25ca07ac44901ea00641f0897301fa090c1848421004a00642f1430987c203f407a89730486021c0538457004a00648148283201a4c0410f827d139219e41a7844681eb157c34085d72386180c1f080a7139627243db89c30dca03f419b870d0cfa27141c880870cc609ac2dc83db0d4226b44e387a506520b5c11585bf0ae225042ea89c1078222ac07a83088c070f8430180fc8baf0f8407e85d70c070b1c4c245d7810e07c433183e10abe08544e285d7114e22bc34089cb01fa029c2dc89c710ba1a14358902922021d7c4e48391209e1edc9fa85a91385) (ReplayFast.packedGroup 6 0x112400c8023088e1c0c07585510f120e84049806722f608ea043c409081643cc3a8809d00d6112400c802302aa423c043839f26b21dfc1d080eb0126019a043c09d02aa423c22b80250ea2211406f807900d6029c22481ed14fa0edc9d1827909364f4409a94a501aa021a06fc079014e037c08989c913961eac4e68215013a01e408980a701be272c4e487b713861eac4e6815500d616743ad87590eba115c012817912820ae41944179935a1154224840902720d547cf8faf109a0ebc2ab882102f206d43cc89068227112400c808d014e037c0a88113042b0f5c3a886ab0f41044e08980df00f20ebc1804113813a029c06f82d502a2055403580e9042a0c0417982ed06664d5c1af811307b608c415e912f04bd0d7e0a880e9042a317a199c457004a0ae2180c09d014e037c16a815102aa0a9c3559356854f0a9c3dc89b70976252a153c9b90976253210ac40b0812423c17b90f282ab1154011814906be05120a8c3950f721ecc50c40e988aa1124204806701d2155a06fc60f013a01ac053845500460c040b382d90e0a111c0a4837f01da037c3d9836104de019c0aa854b123227ac28080c91f01037e16c870506fe01e403580a7089200644e687b11386053c0498aef0752256c3c48303252a0cdc297854b03e2085448389bf138a140406f86e90971053e03c80a705b21c141bf89cd0f62270c011809d08aa01ac223814900ce16dc0a640ed80d6111c04e8079014e03b420c878881db0b64382837f004611540a48457004a006415389cd135a1ec44e1854b01ca0f544e1844921ae053c0768dc51d96054475f40ed803e113c09181d51282027c09c80ec829f3e7c7728139029e25040ea8fce854f0b64382837f004611540a480190f660d844dd854b01ca106425d82a7129d059e03c80a70032008c203816701d6038c38194550662152c199836106a31c5c3a2808b23510cce4e089c309de1ec46fb8df906a22732198c019004603ac184c7030812130a0b3c09d00f201ac20483e713320cc437580a50f120dac0b388d510762a3c18489be82cf0cc497784c5137e037c2748907224e2702052c0a700f2027404584490032132c4e687b11386152c4df80cd01ba3dec1c6837712e626b4135874b014a0ccc7b88167011a3aca199c02308aa0514204840703aa4e9c26f83331f0102967bd801f089e3d941b48151128202947b88f1d0b5a061c7c244cb8e8a1c5c22a844908161024011876f23521c0c4df8551019a424c7bd814506ee423c4d643e7814e10243d983e70e0613221f3c3e70995157e04e84550046127c0a4917b1089132e04e844900320ef40358789095711540119304893f112400c83bc87cf027405384550892154424f84ab1ef60f9c1c183711ee226ac4cb85ad108912ae22a802307c2424c0a2908f095612ec4cb80cd135d12ee1b884ba895724fc0668942893f102c20480dd07c21c5c045876e87c327ac06689aa81bb102c2048db301b90c0604e8079014e102c00c8409004627241c983e10a96279c21089a701d60e0c0668db31b620c02210c0a7013a01e44e483930a96279c03584550816102401182d9088e05244db83710842055448a80c91b660c063b78f7a82ab1c1416c84490816102419f929506021dbc5318dc31b6605546c144218032008c21080e4888f1c143a5839f0f0910861c98455004605244db837108323e7c09c894b054f0754153441988ae00941ea43e1881223d40358789013a115c01283c50e960f041eac3a904f90f0600c802301d60f021e2c9e700d61e2404e80250032008c3c191310e0a28244d380eb019a0f041d0822312fe07de0fb8f76878311542248019004605241dec08d00cd0e4e22a84490032008c1b08a010e2e1d1404591a90e061c142a880eb13ce269c2998391819a3e0a1c0c40b2885046e205811a86c30d8450287b314010d863de87b5142d0d3e171902285d30f6c3508f9885c302c476d42cb938a07c420580250032101c4cc8221280644f441f89c7115618442df85d8857f1c8481141178f66286424f8a03003e113c158811707b61a841189357013e0af208bc0a70592045a089c5b90d4229f408986b685630b444b641af8dfa27a41a58409080e1ce49b790cf0c6a27dc4ed8a110267139c207903282371bec31b85e8813b01e403580a7124e027408d893502661eec3da893712721be43a287828267046c49a8133249e248a099c92f023624d404e8079124e01ac00c840900460b84195813311fa038c0d789370f121be41b584cb0f061f2c495874b12721bdc8a089252a8a20e20d7c2e1023624d404e8079124e01ac053840b08121d5c3d78d9712720ebc2ce90f30eb61bf47c180cb125504ce08d8935013a01ac053802500322f5c3ec9439126e1bec2ce86430eb608844989008823701e449380a70f721ecc49b893925ca0b244904103837a025c797409d80f2249c05384550816102400f844f0046040c08d89350f7a1ecc49789390e2e4b94849874501160294490814512361dbc8d4908f0e0a2494491836d0139046e03c8927020601ac053840b08121c5408d892f0f6a24e4045876f036d046e03c892702061f6447e854b1256008c00c80e508aa112420484072a06493c188892309be032c49684eb1f01040e0538455089200642048023126e155c3dc89350cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c050845508920064011940b011a155449694c12182210a198c457004a007c2278f9904d6027c98b92b706610b06194805b0d66078c3f2838907ee0fc43e983430d5a115c22a8025003e113c267857f05823e64135809f262e0cc60c9833124590e2620586e30dca1bb42f48a088583113c22a805b03c61f4c267857f07ee1f940d986b30816101c89e8389204e0b0422a84490a9e1c4c838876120ed0b0622a844908120b04385838d8aaa130a160c05b0d6600648d08457004a0b04a604389871224642ae890e87130e2402d87a906be0ddc46988dd2296228c1c689ff140a263439e8306871b016c3d4855d0b4e14d449c4389942e1574500420f92262464487820f12290b06011933b05810dde19c872886e30b244c8436180ba10ea1afc4f709e228021aac4eb09ca243a1a9c2c913190cce2ae853120e10cc600f844f21ee06c411880a0865f0f4c9c642e781aa104c4eb861d141d03be1a1820f039a03ba107c6e500b61ea420582e711e6235c392927d0c222414488820f0e1217ba173c73d00b61ea40c288ff060e240c1738c670d0a24342ae8794860f1a243cb40ef8e7a016c3d48409080e0ce403488d311ba452c3f780d70b8a03bc183870f25d2156c342868909c62624118944c86570cac0e581cd13850cae48381d1121d0ca635a805a86031d041dc837306a50b9e118947285af01c4a9142d592ae0e144ad42cb88b21a7a15fc4fb05cd07a632c81e88573117c47542a786721caa122c4090a4508b62d5887c84530cbc8a04215855e114a0fbc45f2a7d034663680d083db0e2461a41cf88e2523208bc02f022d06163d68184838711b498a41b5868a2cd20d7c231290505e623291f082eb12a44504059890e01620b3c3d1297d0556017931c82a300bca72414f88be45a209cc44d23a1046e2308ae4822f0a4ca794113880a52aa074c39904fd037e114822b131d03760c38f96814b0f2c19d80a4818f15cc0d540a5872e0ff204ec4090f31021e163899280f3102c20389d7227a2572035c9a1019a278202dc0a700d6027402d80a5010e037407480df0b3a01e450c875b1f0613141f0407980d6016c05380e900f2046c04e80dd01be021c22a80230f5e26a4505832b0706044c48b81c3018e3dc47ca88411042127c09b8145031a1ff40ba411380d6016c05380a501d201e408d8a0b010e26a406e809d004a00641a68665287227a40d79509019a073c0fa8f7680f3027402d80e901ba037c043807900d6029c4e589990b3a1d6c7c180c7019a241c33289be81d303a402d86f901ba1c5404e84550892102c00c84090046540c046830b23521dbc3a5814901db03b40208ee502ae3afa076cf7b1eca056c75940e980b61be406e809d00d6115c2248019089e1e243c191b707790376043805b0032008c06e40a5810e016c00c8023014a0376075866501c5029603c80dd014a26644e5805b013a01ac053840b0812037c6cb83af21e61bf44df85390721037602d806b08aa112437c874506fe1e0c1859502814b016c0358455089200640118087014a19942ab80eb01ba027400c80870046016c052866501d6112422a8557135227a40668f830a66280c0aa849e814b029402d80870032008c07180df00d6037606e859c81bf115422484090aae1bf426440dd814e1d6c2af83e91fb1029604e80870032008c07180790892245c4d481c3018e0e0c7bd8f71075e21148bd9153093d021e927805b813a01e403580a708aa008c0438149014a016c06f89b707720dc406e82d5142a1674137875b01da03a406281c5157604e44a593570d420b2425240ed85aa26dc1b8802308aa052420383af054e408481194f10aea27d4268902681bb016c04e808701be26dc1b880a5004611540a480a707260374849894b027237041bf81130e0a06d206fc05b014a037c07683e705b21c141bf40df80b6029c3dc811680b70294011809d08aa021c0a480df00f201ac053840b080e27244d6870d05ae053c4e582450b3a07b437287590eb61edc1db89c302f2250419483dd00b615d434286a113821e8c25286c5045a17a44e283a50b7e17e481c90571162134c460414f80f2272405280df01160dfc3808705138a059c30f86110bd503b605280a70032008c076816701d61c843818df706fd0296011809d08aa021c0a48079014e05444e489cd0f56272c137814f014a0cc403340a580f205440a789991392029c4e687ab1396024c00c80230a9603ac052414f814e01e40a8826f139227343d589cb01da053a0a8c0a7013a021c06f815103ee1ecc4dd83710116085415c82bf20510ae620584090ede4d7438c8e03141a18445094215842a0cc41f342158046027422a8087029209bc076806683ef029c0a880790126027404389b706e2022c06e8113083206d620488f50781044e04e840b0032102401184210a961dbc4d380eb13ce03346d940dd813a01ac00c80230f1210842a589a701d6279c0668f7a810f027403c806b014e006401180870126044c0a8874b088e4d6407583e713ce269c0668383078a03747bd4113814e01e40438093013a01ac00c8023139227343d589cb0e96111c9ac899901d626fc37580a5019a1e24898836b07420b2c4e281f712e5024e1b091f2810f01e4053840b081243cc422808701260b544e4856f1395024e04e806b08aa) (ReplayFast.packedGroup 6 0x6fc07c8021135249f446988d5229620ec9f59403137207cc1cc8980837f048402d87d30fca28540de8a03143205ec22a844f0b0a25340df8fec810f01e44b683cd010d0486501805b0fa628640bd80790032007c081807308aa1124227802307ee074c2c2814504de24dc2aa8ec48207016c081860f0242040c30780790892113c15284070816183c356860512d21f8c24d896b0c2e257206ac95b12da183c4b58389066a1844394896711aa4f041c0883b03e2255c06a82e48207040c00c86b51d1202bc05591a11d51040e03c810312da076400c801f089e027c35686b504fe0b044b08e89016602bc10691a11e2908362ae820d12de1f4c4ad427f803e4adc74480b31fb909e62ad855d05822582106c55b058225842ae896f0f9e48f44b5895909de0ee41b9911883b31ea44b287e30fd225ac4ad86e505920b3c19a872712aa254c469884904d60c044ac41858f5216e44e3897d0fa61f945098a0f0dca503c469914b030a25240ec93eb04d626d20ecc55b0aba0b044f941bd940613bc0bb89f682f7156c2b0855d129a0b044fb410382f60b4420386b50206126ca3889bc82f71fa408140f3837a25e44bf89832822234c46a914b1152061449e80f306d605ec48f41bd867611241d182a921ae0bea0ddc61112cd0486a9184070816183c35686050892113c24e87e309aa275c3118a0e82071ad416240f3879e0064011833b05fa0bec1fd870b154e0392077c019003e01cc090802081af076485640d585aa25b204ec6fb0032007c03b80730c7a17b203cc09d00f20ca420484072a4601c424d89171406073406a89f709b6137c0828177034625341748993012e077479740d580f2027419484070936280ca918071122e073402e840b227a284422a840901e613c406a8a150672035c40988df01de06ec308810314163f9438394f5098506ee50184550892102415386e30719040e22a840b081217dc3088a0b21ca1c1c35384c329ea3fc2077ca150672280c4f492d701d31ea402d40d5aa4601c448b80190046432416e81bb13d226a40658f80813b01e4194840b080e44f44ed809d01aa27dc27a84f309ce245c50a903b13d1035600c8409003e035204ec07913b6102c203913d14220ca400c8409003e027420789f701ab449c92b807501dd02764ed840720d215ec30b863f142901e6194840b080e44f404582430032102400f805b0d6603a424d87e30fd216d42dd85af09b601e404e807504f203540308e8281ab26f40e58fd6813b101c20484db013a040c06a89bd1fae07144944103938e3f5c0e2893281ab185c822409d8486101c50789d9139227d47eb840f037a3844834894b05ce0b3c16481b9026a08344b8407980b61fa43f1840b080e040c13c8079141e27644e489f509ce103c4f390e5126a03540e28fe880f3016c3f487e30f52102c14b8079137a274427489cf013a4394262899b01aa09fa14bc05b0f5213cc27f89c113e6277c30b809d098a267c13fc0c5070a23ea13cc019003e101c03a8913122a242430b94708207040c4ec84f513e9040e27b850913a103be188832104c903a602d86ad089210242278407093a09e413f80e9052e0b5c26d84df020a05dc3cd81a30f9e3e6418380ef120e23fc0818902860f270c4c68103128d0b5e10790c905ae24341aa890a85af0b5c1aa84f113c10b5e4f784fd13bd0a5e3f287d302ee083e107835f13de141c4fa420f921e2454277890c82ef1154204844f080e136c0a5c4df020a1612077c409080e0d7c0e685071e5e26444fa809709be04144a540e984fe016c194840b080e44f4045801f089e0a5c19583430fca1f4c07482650462083a074c05b04fe0a5c19587d30fca0d0c13c844f0652102c203913d0116115400f802300ba03a416b817707f60f3c3a183cb0b0a052c74a894b1292251c077894e85af0d0c22b8025080505de13f82970656016c19486ad04f2113c2058407227a1f943e9826f0686022c00f8177041f028410781cd038224ba0bbc05b07de0d0c22b84550892006400f844f00463e6404f8c7306ba319c1cb857f0aaa038c2628213125624e44978333125903a61a180e9079a537ca5a40e98686115c012817701d20fea14bc2791fad09fe224844f093a0ca416b42798892113c24e8329080e09e4038843a84f3113c0f1805b04fe1ab41f8801f013e3e6413c8c5e84ff078c02d827908ae11541f887e508921ab435983290116009400c801f011a155414b92b71f3209fa14bc34300b60fdc1f88457004a0b0414b827c85831024203810509c50a5e22b8025055209fc1188f9904ca456c0c98dbf0e2637e213cc32900b61acc0f187e507120fdc1f887d306861ab43d4840b080e44f4160833104f2476c14b835713e627ec48689ef13ea262439e850706ee23bc18343578812101c26d427980b61ab40f1834307e20fdc19886b30652102c045802508121b3436285e906ce09e214bc455089e06442c242798652016c35981e30fca0e241fb87d30366112422787a90816101c89e8455004a006400f802304f2156c2bf8585032a21e4046855501ca210c4978933126a24ac14b85310c220d5a13cc05b03c60fc41fb86ad06860cc416087d30fca1acc194840b080e44f4204827909b627cc4fd89ef13ea26244f889450d1218442b0907c84f3115c0128279089e)) (q (ReplayFast.packedGroup 6 0x134120406988c619a202dc28705163ffa011c31123810086189831f07f9007e1968aac8033016c00f87dd0042007c00c80e9014e1f5c4e48021003203a4053801f00461d9c3b889c308aa102c204844f01161f24370871b22ea270406a810280330064010801f00d20b24876809325ca26343de89908033008c010801f0892102c00c8409014e1de43b887670196022c1bf86e1019a0234072809d01de35fc0578d53268e1322077c455089e45d438a871b0a5e03bc07c8383133e269c079810389de387a07cc935124624e449683350dd615742778200813b115422791750e36376c6e780ef01e60e0c04e893881e726ac2ae899e81df26841c1892e81cb07140e8892e819b3a5c01140cb803e008c3b387710ef20084205840905b21b8438d83130e2a0bfc065832b041e078c6eb40cb88aa112484a40238032112404680228193174c814406b8d6a10ea034c2c905a20eec4aa402585163f7a011c021003e006401180250656078c034806b0e061dcc382926b01ee23f4495892300f3032c7b8406b80f20084012832b03c6022c00f837f00d605dc49c8455089e15fc496855d1fb5027622a844f0e3645d46ed855d125901ae0348021004a0cac0f1808b003e01ac29b8dd906f612ac7cb406b881610243b4806a80f301a401080250656078c045801f0816102449780ef0a6e01ae03c86e080d3008400f80a700d2270c03580f321da0b444b2406b803e1be407c4069814e008401281e30656007c00c8023019201ac07280690df2040c04940698f6a008404e808b003e03cc1bf80cd127227ac1f08068819b115c224840b0812113c16c841b06fe1b848db821312710326010802503c60cac00f8309120e249c00c802301ca26fc29980c91ee501a62998f72804b008400f8019004601a401287030ee61be438280a7012603ac07c8103124e26fc4e489990a6613ec06641038f7a4b941b840f98042024c00f89c325ca0d4a012c0690042007c01289c3125e071407c80ef8042270c1b5801f081610243d4877701161da41bf871b0e321c5450289ef13fe28041df833507d6216446b80ef13fa17a430786390e5a13cc4e940ef8dce1844393402580d2008400f8455081610242278407004a03bc045876906fe1c6c38c917501aa271c35a86ad1c2e38bc2fb8e3481df008400f80a701de454400f4025803e009407cc0a722a203ce010801f01df0d44049409d8e2a1c5c049402580d2007c22a844908161024227808b0ed20dfc1919175093a1ad4012807121c1009616880251bfd01a604e8023003e11549288149224e01a438291090d660462034c02308aa05240108069124e0b3c164891f04d62482034c019003e0c2401180eb08aa05140a4802101ee063403480f301de26fc4e084e50a6603360668f8e81e7267c4ce84e50a663e3c818816d1e1103be1c182cf05922ba4066898704d625da034c019004603ac4e189a100d20e0c574409d803e1124227809d093a548c06fc6b50d621e2206ac9c10aba2732012c02512dd0276010809d00e2037c091884301a9037e04e807100423aec06ac92705a2247204ec449089e127203cc45500461d2c3b381491d7501ae184801e80d301ac497402181d20082012c2790ac224ea010c01f0fbe029a00fc02100b601e400c801f020601cc03b805d224e035406f80250fc61f9404e8641276617b437180ef00d213944b082d1138101a64b289fd1342270c115861503ea01a2077c0790032007c081807300ee0094320903b00b61f944af82d1137d01a61c28bc4804b037c03480790032007c081807700b61acc0399127081627d4012849b0c72280487284e513cd00960348079003225ac0128a0901e603bc11040f380f201a44b580d50c2a0084376822b0206016c359805d059a03bc4bf89a704de07d45e2836b0551037e02d86b501be4112077c10300f20b3416382d112fe26444e483cd01de2b6a06fc05b0d5a412406a84070bee40ca06ac06900f2006400f810300ee016c06a8969141e1f9416889c681ab102c2038631010f1ab43024069810e008403c8019003e040c03b805b00e601a435a8965224e258427786b30816009400c8409080e1ab4302896901be03cc06a80f90f32439411040f992ca1154224895f0a9e14c483940d5880e102c356860512d225944b084ef0e3a1acc3d484550892113c30880d512ce1f4c872857f12de257c2a7833281e7403480d85f72029037e203840b0c0a25a40f89045278206ea034c2d100b61ad40438455089e01e400c801f020601cc893805b00d21f4c2bf840b080e1ab430280df0c3227fc50989f30aba13bc82140df880e102c02d81030d5a18140348337010e008437287a900ba503c46d883101e6093c11580df13fe0b340c240f380b601e400c801f020601dc35987d3010e1c7401087a900e607c4263904501f227f416681f501e6268207cd127081213bc15f89f10f3207d44cf4069866e021c03c8019003e040c0399127004201dc02e89c313820b1c277898500d216e446d89c7106208ac30c824f208a270c22a8449081218e44e281f513321e642a789bf0a624102043c0790032007c081849b00ed008603c8019003e040c03b849b0042272c03c82b08043280c03c896d00b61ea400c801f020601cc3e987e5068a286450a817b037a048404383fb06d6) (ReplayFast.packedGroup 6 0x219c43488c9100e1a4404c878f02fa4f3c77a818708f23afc2998efc8ab3156481a904f1e8a0ab4820842320a115662ac8eef0c2a3f522acc60d0c2a3f7430a8fdf1e5e15647eb461588da1a148f59179087600f409a82630b6e46e453d920b0d6e15543eb87030abe132498986db23320bd2306cef70c133be477885591d3d180e23591eb243a16dc21d8a7b270d17ee28d847f040117e69e292711d4d06562d4846508fe146c9e7857f032a21e445c45f1840a4a222f5c46d289d002e2628d048003002c0008829098517a611a90b08bcb05c48068fb30066034e1718517016e034a1b3c51706cd178e79e8cdb1e7d0f561ea88f28bc323dc9f545dd834a0acc47845d986a209245ed45d78a2e21b210ac1e7042a0a5417593da85870b0c2fd45d58a4e0782263c4c724c50d8e0c69419248e0d8c22886a28b9717d446245c5853a0cac00c81eb247516fe9c690e904020f4c926438d865608043b1838c82630cfc098415b82b6397a2dcc4250c62107a2d6c03f077d138e14984e28b571c8463044458a3608fa1b9c703172500b6086802c828b44d426e852902890026202851700fe1934222881b0226230c43085f7242610443458009099e1e3c1b945a78f2223122d1c0970d21161679181591e390f1619183c48b0712dc2a3457d8ec220043ff85871116557c8f6457b8072523c03945758946153a2b8c59307f515be3b0876523d915868b287ea8abf1f749e5400585160b8c12485d30009156615684228aaf2f5c92790d1218a49fa0a8c64d02a115362e9921a8a8f05bc3ad914702a21ffc22194f88a7b0fcc1f68326884710a421145398322077a29bc517203914d60188285011114ce3ba944e8a6314c45f690248a6305cc728427784ee40940ad8fae84ef05cc13b452390d2201c04c44ed89a22272273c269004d138e01794ec89ab02ac7a044d3850e0a3476d42c183ce0b02265d49711090eee136819304d20eec0f044c7861e0af2261c2490ba6343a25dc86f11861a2a25cd29d1e4912d694d8870877b0ef443844b3844217ca257c1e10a561092255c62524e112963269298893f044c4309270891f123c11f42dd898212fc16e4005a98e20b400240d381a620342a0427fa76e09fa147c461051d0e7e382839e89173ef43cf874f03c1121e44388f888b7148410041f9a47a4fd40fc445782e23aca147c031051e546a1cfc74b073e1e1a197c32f1f310bfe22f82fe81f3117c07c409d8a360272079c19901e50d7e230835e8713117c1c4417788b205da015c42b005508a637b822888ab0e6cad14453811650b2032c7a91b2d0066ab38018805700ac032444f82e61d4a224c70723a5111e16081b08883493c85b82590439044601c80770222481a1e5c3cb0fe510866218c190f5e310220ecec102ae3ad220dc3fd03b510665688acd0f622b1a209cb3b0f662cfa205cb0115fe1eac57e440983ba51ac0f14407988230fc3dc8c1887bb0f7406644039e4e2a7c7ab8b3a87f72a446558d350f5e32ea1bacbf3174e0de45cd436f95be2b3c54c8abe83db0dbc9a281ed18d60dd463b436f87be0dbc9a243f188de4dea1f5c3eb175d0fbe1ee92d487d72f843d78be287cf05c4a8c43e1902e027a1ecc037077d047601f82f3023a4ce21ebc6c31ae50f5625a84b30d81063e14b82608307118428b815d0a79047e01c812311d24eec0c7811e81bb060c06e4107820e13821e8c18d28310f3e8fe9280879b11c4268858d288d0f06a2d83c0878b0c84187804d018608321e0d4e30a5a1b242f743bf8176009a1ded275244d0eee01383b9895a030a1dbc01b02850ea6acd8ef0874b057472f43a383be06e40f1439585e64cea1c9c17302de057481385e11ef50e462609290871b14749cd43898a2e530a1c2c01526d10cde32b8336870712a426d43818a4208fa1bfc51f03c10dde0be800e86e715640be858286e306349534367a9d23afa1afc1732a310d5e1fc812503c50d5618081e286a7013415e43519ce6174c7454339850e0a0c815433389160cca19bc52503c10cd66cb90548667149432d81e085fb0bf472f433186ba471a196d16b282646fa0f4c52103d10cae32c829d2a1d0ca672c92831cbd0c262e591fe860f146c24681e0860b13444f6430186760bea17fc76123050bf69858e7685d30f8c68142e781064ac2172c2210a590b7e018802f1ed9006600c85dc85bb006454a42d980322ada16bc0190f250b5600c88be858b00642a342c18032488215fc01907b10ac600c951e854f006416f41078032041a152c0192ad10a5e00c92c284ff006420e427b8032405a13cc0192ae509be00c854c849f006492d424180324d3a11fc019234d089600c91608443006497a420f80324b4a106c01925ed080e00c92a88403006485e41fb80321a5a0f9c0190405078600c845a83b3006484140278032009a0dfc15d1f2d06f61ac82b304f506ee28e851f2736518a0c2c51903c105ee0088441101607ea0bbce7f04f9048614d8cfe82330064182410387a21f3496a40f982e60892079c17d0342489c7cb40ef8bea1e4426788c481d303a40778cbb09da32d2077c50309e632c2074cc9f193a13bc64d40e5899e50d206ac019047208fc01340cd803247bc8be87a28197101428a920c814f12bc034409d8032119423f85a908b646f48ba81388127))) (q (q (ReplayFast.packedGroup 6 0x4f1c04c80748a470254054853288df06cc04a80a90059065629181950ab211bc23f8191066e4e241f8c65907e115662ce81950a4606449878469012a02ac0d98085005a396472f84b70a2e05642ab93151ced155e22f95930ec252c20c8d30f0b62064429393a719a506560d980950329148e0d980950fee0652023c47f008d136622f856e8957117c2be4387885212aa1b1d57b06c5081e1c38206890b00e42ab443d88e253620bdc43d02f50e3e5eb838e88a70a649de40c18a520302065c4710195110622f92c8884719fc229441d9ece107220ac44127f106560548194855b11fc2d88039009e4f1c21a9435276251a424e8a7b09b2119c35b8fb522e64242101c123084610520cac3672b3e0ab40ca852f007216c423f820304b610e435a9449215646bc24e950902462ee4acd84c518aa31642818c5c84071a14101848522e64ec2101cd81040514362cc85aa840700e410143c5878a0af2101c47f0d0a360c777860d08ce19648748203048a0cbc9cd928e807b00f477b4485886e013c24280390d0a16c421a943527624f1ca3493d114f6136484884671f6a1ada271c2210f05133610f923f044511ee24d81de86cf02a40158eca809717dc921402b805602a4025959f032a1ad412982ad1dea3bf428a879106ce1e440ca851508f63bbc26885651132232447186b11df10d9ea1a850d2761012e29180a9032a0ab476d8ef71dea14542c684e31df2012ca1a93b1099e17d435988c50f223bf2015c02b0a4610e435a86b1015211fc2d8849d17721174156819508f602041198efd0b3a1664a80864d13162fe445a884706ce0aa2015c02b099a148e054958e899b02a476d852328a214cc025c6b3042e3bdc7778efd0492012c2fb84cc8a6718347774523855a065423f85b12b3613142918467093a10d435986851dee3bbc77e85f70b32341ca6e8c588a471314acd82ad1db604d477b86091df23bbc66f843518b62ee49e8450d899e172a282c79117c5138e124847b0102117c14385d31b5e05ee003817a89ab069c77e44cd8e42490a217c405085d11e6268886511061432217c75b10fd0866230880883fb16dc2328037024610e49a386b500ea54a453d81fd04321412211c5b70a3611fc8ba85f8882b11948a9855f0d6d0e3e880942701cd0d6e23184e2805714bc054802a85eb0a4c8ce427f886a50d413f93b085bb07b481742a58b6a4f7210bceef08523bda0cac67b0059061e2d48ac281331334845407da37a0b72025c429278900b601580991de600ae015802c808f16a40bc82d5158500b67658f2f0fee02ac735402b805a00ac213804708da47ac2db930f283e468490e91b914f6005490594f50d6a1ac438191572a5e05241d38186808f00b4015804728de3bc4721842b1ddd011e778862d084e49cc77a85b714f61ad423286850aa2012ca108efd2a2e3bba015c02d008e01f490e829f0055061e0ef821703c500ae342819528de464c98781871ca63cf41238f1d1e8e13547a1802b0fe9061e05582ad0d0a065490e91a1002a51bc2db8187258217ac912874b07420a920c3ce811d063a1c72f8475030e148a152c7030d6a1e1210bd4e722aa22ca03ec07d005906b62998580832b51bc28d86b50096065203ec0472b3d00ae434807d0055012e2db94f5071e059c0ef4047887216dc53d8047006e048c9a394f52892329ca0080e2808f47ac77884390b6e1ac404591b9213629ec93984650d6a47ac0238039214e5124026804b2a5e154496c81ad0a7a0d6c0ef93432745011e2db8a7b24e6085ca7a951d0d0a448c77e8ef5008e1e441d380ce842f0aa4023cefd1dea08cc2c98c26807b3bc42178e42805b00b401e8047042e4c3c7684217a8a24c3c5d04047805a00f486c80471d36436410b803f0d0a02ac71f804f276210d4a1a93c70b9249cc2fe91350549085e86c80ab1c7e00dc02793b1086a17a49e340dd82f212fc04e4047805a00f4a2890d92b3d00f6016803d008e02663fb8e8501563d12023c02d1de600f6023803d22ba39ac0558f2e807b18b417a9179007a098c90e8099015609347a18f1d021a0a7c01e821726a628dc0e185e3279a2e6204cd179007a487472c8e731ca60924156829f007a098c00a821706a22e24558826b03864b0473b81571cbd011e765803b8c5a567a016c02d08f2011c79a8ff71da23f9c7f582ad0076108c84f829f1ff1011e86c8e9b1d9a3b54767847b055a011c2fb8429082a219c43488c9100e1a4404c878f02fa46049e780dd1da511e60168479261e3bca23cc68521b216dc2ac86b308f23bfc6c28f051d423c1c05587211c8a4d1c86a85f91e06529c9da45f988ca146c23f845322a511e62ac90d908f23bda299c38f0afd11e623986b321b217dc23c8ea31d5610a439085fb0bf23a9c43387910b26232444887c305921a4223cc6b321b202ac15685331c8e393423c85fb1c9514ce2db90d9024607740be8099100a218c29993c48ab3436477790d90ab23bda2d1c47f0afd156686c860888f310a4023841510ca225c43388c90bee11ec3c885a32a8500b62ac802d08f23d1405592451d0911e62ac8ef3005b11e401686031e6202ac9228e6c805b4374301861501563ce47998f19005a3cb230ad2451cd511e67778e9f1d963bdc23c853388523bc223cc5f70b6e0ab4239846b278a) (ReplayFast.packedGroup 6 0x4ac74243bb9126230caa1938106b10586268954d24bd04ae22281610d0a466c1dd812b08f241ac3fb8f1101623fe45dc847488f304ac0b084450776466c1558467090e12a43fb8435276250d4a43932d0bea133c15e84790b16144c2d386b323ae3ff2254cfe701624914780448788ce1a1481a847589064c648cd93b1043214aca49412b88ea1acc82a8161088a0eec09584750d6649a420686850906119c245904f2336537424387912099121e2fb912f081a4a74693904d09a2410223dc49b19c111e67fa80b1248a3c32095c475248a04aa23ac16120a10eee358905082c300ac23a83bb1e8a3f648cd912f08722ee499681d5011601ec6fd8160877711d423c8085005a3f648cd912f0906012423493a9006a4c6498783ba88f300ac7a284751fb21a1423a86630d6e11e48cd82ab090649a498c847b209e17dc81a447ba696193481a904d1f5e1014a184479a33610d47ec8bb90b764cb223ac0b10fee3bca222c02b1e89107e20f81e088831b6c36385df0e45107e165841b0afd052e36b85250836052c2bf441b8a4a1d340f043c5890e1f021cacefb070317dc77b43598c9a482219ad32b22f50cce231829085ff11942a742f5827211ba148c03100d102560b9809480d30a442e9806901110bceac9916705fd09c6086842b08f21fd204ac09505e9094e2fa868c8433122402a8ceb24822384a71817525f106fe0418517088106ee353859c832302c473540ad810a094412981be8157227c2d240a9a9fe2fa2015c0ab015a02a401587f71de1024e2ff8092822339cc7458e8901f21ab474740ad80563a0a04cc03908ce044432c938d21d20264a74824506b20f1201dc5b70f020a8cab7855329ea4b640dd402b807600ac05687f701563a32064c7c90afd013e091804e815b00ec01580a91df500ee353803a808f1204233865303c100ee2ce86ab008e14bc01d80ad0d5a0ccc3c4930f098a09c422280c9032216c410c8761072a0e0420f40c984e2111419980ad007611a43568047261e14bc26281350f121204179841f047e032410c87610669032625b930f2342106c00980c8883f02ac72c40c98a5e131424d80c92a92107c3368e80883705d425484dd210a0c4418e841a888b1fdc01d43818ec2117c25b8380872b14bc262901323ce3dda1c0c0050bc9032666a8cd10ec2032219ac4b72b41011e138803b0d5a0ccc02386ab0f1204d43fb82631cea176c19a8be8808f0ccc138803b08d202b4356930f23d616dc02386ab070204d41798395015610de13181351d120d4472f8e5904924cf21cac0c904c640bc8138e710b262f6a199c2b900750bce0558e72857311a498a4271a32600ea10cd02f0eb6166468584b71ef5034e25b80d2830b1b246b340f9850e153204bc219012b42fc07c403d9d0e1634742403b815200ec1ca86ab012e02b477c803b007a0254acf8ef91dee3bcc2d886ad1dfa16643ad872104e212140c2849719c909c677b8ef91db6309409a824917b643446954185890a34d419987890f061c0c08e959b1a11025e23284811df200ec222803d872a3bbc77a80ad08ea21944418897007a3bcc2c68271087a3afc0be80970d563bd4779858d1dde134477b8185299a439c21d85292a750616acd847b086d025e77a803d1de61634777847510ca225c21e817d012a09c475f8861110e02b42dd8efd0572566ca66959e807b3bd43558465015a16dc7778ef7086e11d443288830b2611ec25892c5030a3afa01dc0ad00760bcc04b86ab084e16c4779803d1dee514435684c52b363bf4518922e812f00ec04a959f1de6025c35685991df90bce01d80ad1dea0bcc26386ab1df2134c779858d007a309409a94511d66566c00587e70b763bf2263c0952b3e2364a1a42f380763bcc77a858d012a567c04bc0ad28a210d4262959b05e6333c04b82c916ba075c64c403b815a025401d400b818a12dc005420f88ca083a1f6c28d0a8d0e56355821685e718b421a93b1098a1a7462a411d824600fc08e82f3072a55e4073816b00364ca4381857b07da52245e74391896e3dc2197c6ad03f60e442bf820509464a22056c0ab015a39ac3fb832e88f710a4285446f8a420782172c2e503c1111e1e081e0854b119415244378d5a3bf2217c6ab087649ca1cbc4db1b7254a21b9c46502f20dcc0c343918b52146c8c693ce87031204232838086cf12dc0b2810b0a2247742a1402b86ce02b4055802b0fee39aa1b3c02b065f02b40548eca857b119c32c9492853311fc2ea4253810a05a41284069a14201a210dd52100f50656a87839126f900ae05480ab00560d9c86e8e4306ce00ac86e8195012a1a14129419586ce390c04a802b032a1a14088c03905324c8c9c690e903ce02641e9832f06ba0af4223821b06460e5c23d811086cf00ac0d9809506ce0d4e233829f0121094e32c8299271a43a40f3927907a60d4c84640998cb20a649c690e903ce49e41e984c6805700ac04c80ab1d15026604c846900564c5404a81b3010a00b49878195015619347438e771cb214542c684b709b1026605480952b3e00ae3fb802a810312dc2ab402b805602a477c404f88725122015c46f0366025401581950102013c35a8439086e512409180a908be19342978ef51dde566c77e8253085d013e0d98095005600e40ca86850a4610d402794352762)) (q (ReplayFast.packedGroup 6 0x1acc00c8e8727a2064200cce8f07aa120c24e858b001a04ac28a879100324904abe9371055603ba00cc58b1d120f542418e8108863a0a008c00d0256145423b83d50906485402a8e81080a17dc25d40039cee00340958e8b08be000c0088e870032390c03f828d016239ac01988b50ff234043349501228e1d5c7478e590d6a3a2435f835080670034095845f0c9a0f5443a94251d024904abe82ab04a5006673b800300223a2c1ea848308d212742b7930b052500461ea84830022390c2348299283e0a4c24e4011801a04ac745845f0c9a0f5403f801114f60cc472f8517016239aca308ceb246a0aac740878f08e6044c34740118b620642001ce8b07aa004400185a71d0d000e73b800300320bf472140198ab615bc0c840119d1639dc1ea80191d0e000c72f800f031a39ac17e8584801f3a1c213800d0256117c32683d50906238404f8e8100863a0c792803d060a032a001c00d0256109c22f864d07aa120c041800302fa238404f8e810086032c7414003826e020c006812b0a2a11dc22f864d0022390c14683a5001e1fe48ce8003000e48c2008c477001a04ac22f864d0542528c7398e5900660564919800f002210144138e81098610cc7444019801a04ac1ea83310032390ca5181190332169208cc3d50906027c009938280330f540d18d571aaa02c4735819902fe14f40ef400d8d0a0f54241846500323a1c2d4851b034649cc0068e7702f2061c3bc8a93035a10cc43c400d801a390c08c91931ce504661ea80191d0e162473583e306d6003472190d91cb249cc0d1851b0b521194342848303e20b8c9b281191d164f040ad8e89033f1ad4219841f10f217c426f415b83e2174c1248bb106022e6200cc00d1c860f548c98e730032436472c815b02ae02dc09b848322f248748c58013053e05f421b80a11d16480435a82ab103a3a3c464835882b7003472181c31ced00661ea800d1c8650ac72f400d87aa003472f8ccd032100361ea800d1d0e16240c8400d832200647458463071a0f542418d571aaa16dc8dc815b0d6a3a240cf800d013e02840be8fc11cb20d5c8f1415b82b639dc00c8e8b08c619343428e8f0d6e527ca3788b525663a020adc0191d16118c03f868507aa120c0c88589199a066c0ad8e871cbe51bc74785191d023a0c08983ba82b71ad40cd4019871a0f5424182010232148400c8e770b7e056c3598e8708ca1a141ea84831d1e122c3c886b11ce63a241318249157100661ea81191d0e120c100851d0a3e1a146ab8d5500320a74359832b1d1207e4747939b0f2239cc131824917010e361ea84831aae3554146828505123a2c739838d1ced0c7645b92bf1a01067e7b083d4801b3a2c1ea84831aae3554188831d064248e4735800d0256067c2ca8e82833f16141ea8465265a43648c981c31cb239cc9e0835105f639dc1718c74801b355c1ea8d5506420c442418051013e067c72f851902fa0c7491c8e6b0c9a11dc22f859105e6054c0078e77104e02c4721846921ae0a8472c8e730066092400645a78b6239ac14982990b0915ee2fb8d328adf193474384770d0a0f54241858b0b7616dc741856f1d1e04ac3c8851508be4854009801d00aa041c740840509a227e42bd42938526064472142939cbe39ac149812b08d2435c2d2ce831cbe39ac0a98e59025a131425b810b14450a4e2d485b521b23a1c74782931cb116160588e42888711dc26885f724e2219c43288c9112e15942b5844302fa4ad4349429988d2120c0d091c7053209d4051457d88d20482299c2b72322028c00e805114ca4ccc0d541a58f420694299457ba4aa15922b7c483218515a68d590d71cad157e1a98559815e134a29dc42118421ed4627419b88ca16dc35b8a9303364abc1fb851f14f614ec2abd11d03c62f5c81d8eec87b70174096416188e20582066c3db0199153e96787a70a670f6c05140d3976e1eb45da402d8fee14cc27480d3261e131c2348335005a0e1428a82b9094205c42ab84b7090d1536531852904c604d455840d381a64c3c26340d3a3260ae428084a10a1600b40ac803308be1d840698486805b1fdc0428533005906fe23c84a10a16101423981be8a8f464c280453381660f5226dcd35093633d2260c70309c51106364949a8727136c27086c906221cda0bdd42727f24a22006c5d3050e130c0bd800d1b6d093e80e8478832b12841c984aa817b11040ca80bd0bce093a25fc4bf098246ea015c02b0b0914a601593528a4b00ac6d1452380563d2a288c02b1b41142e0158f228a0300ac79e44f780563cea274c02b1e5d13660158f5889a700ac74f44c780563c72254c02b1eb512860158f3e890f00ac7a1443d80563d3a208c02b1e990f560158e52878f00ac79b438580563d1a1adc02b1b390be6364838505f2030a15ac2b5148630e42808c2c856b0ad452084f718610ad627584e9148d073e65a8a570a0232920c0c779288252740d540018a32060421481cf2452000444942938f2211dc2cb856882db0d6c3fc885f100223242c3802f02da0a4c231842900fe193415a84730bee527c80e866924e210448af868b0e7e12842e785d1078e463a1e4c01b0026038a0fbc07f08be022423884d108be163428a87f90ffe21cca12888b087a15943278651242e07dc29f83c907aa4ba223cc02b1e8111d624d8cf08257) (q (ReplayFast.packedGroup 6 0x157a002c11300d6001495c806909a6118409b80f9051a131c2438583087903e6002806b026e121c035806909a60a3495c85b10226156c2639147096e06541fb853880d311a419a400580d6142c0358005261e134c057806b090e01ac002930f09a604dc146811302ba14bc1ea94510262053c07e80690a02047425081bf0ec21044356843d090a1e242cc872109b501a6089846100d600c4034853508222004356858701f210f20a7c06b261e134c08986ab0d6a013c208843d0a0219343ad803122bd04c6035800528a211e4091930f0b62109c21493d1213653ec07e8bb9009e5302002c06b0a4601ac098814f000a1564035802d01fa056e3558410800b044c0ac805d00d6183c12680af09a611a42a684a1000a151a0a7c06b098d04c603584c70226117c035813102b612dc1ea80fd0d6a10e421e941f07da134a098c06b090e01ac08981310942056422f8517096e053c2a0888f10060ae4269828d228d053e089875b00d604c4250860f02b2117c28b808307aa10f49c286ad09a61044148828d0a02451c156824f0ff104c60ac828b000a121c28084b7232612ac8a384d2801311cc0044113826216cc089806b029e134c236851b0aaa11fc0f0808b0f92197c09c857e829f053c0adc06b090d053e0a7806b0a4602bc00081650c1e056c089813108ca08b4035862d040614441ad84a1098e10440b6847882cb04c403586b501f9056e3568130829f1acc09841398a3611fc8ba8179094604e2098c113011616c4232847f0a3608fc098841e826f01ac291413181ba0dca08cc12b0d5612a2089c06b08890446102857480d701ac9c7410397522e741b68bb480d706642d994c900d633ac9af81a322c645940ef406b833216cc934848d0b02112c95b805500d64cb2077c6f90f05036606c849b1469036607780d9147903be07781031476190451c87bd145a1aac0b341038f6e190451c40ef8f5203bc51d87b70f7628e486a8a2c81df1ea49fc80ef14721ef424b92e50d4e28b40fd81030a4e146c22a9391285103be0e4816714721ef451640d98f5a1ec43da8a3b14724ff451640d3a096034c0578efc81a710f47c6810d049607c4307805d20ba3ee48c4819304c6034c0ab82e3143604c455240d3857240ba065c4830879031e23e931e8087034c3dd87b517ed00f605884d28067015447093710e86041406340038b261c843c880028023120c21182fe801b1e442214003893634dc88e90cf27f232fc16883ea8003000c74683d50002125c67f800d1d0e000c74686ad1d1e00f4742858f006606ec3ad851507aa000490284970d4e355c6aa801114c639ac72191870576407c08d80191cb100f60018e8d07aa000424d86ab1d121ab4747800d1d0e355c6aa803d1cd6407c02183f31d0610ec2ab81e30b261c849208109035e32ec16890d280870f540008497000633fc746403d80063a343568e8f001a3a1c2cb80b11c86464c019c0010936000c74686ab1d121a9c739936527821762000c3d50066003c7358001103a16140068e8707aa4364a1583288003000c74686ad1d1e003474383d50066003c7358597000239dc1f281bb0eba1aac74488910f8a1c84741403380063a343568e8f000239dc1f281bb0eba1aac74486a7001a3a1c1ea8e850f12163c019888d0b0e2244a6381110f8a187430f82b7239632841e58bc08067003474380031d1a1ab474781bb08be0d7c1f38e43261e3962000c0031d1a1ab474781bb0d4e003474383d51aae35540008e8508be1d6c0088e6b0576407c90280191cb200cc45d888b233e05bc0ac8e4320ba397a019c0031d1a1a9c35583d5290a044200cc3f3090629bc17681e301ce0f2486680a126b252ea008c0031d1a1aac74486ad1d1e06ec353800d1d0e02c472182a1294639cc1a88e59050e059421f400187aa003c0008e6a801f120c8dc4001801e148472f80031d1a1ab4747800d1d0e165c23286ab1d1206ec1ea8e8324223a04238954909a2000494b889d0ad2390a007c0031d1a11941ea848303c21a6405880a11c86004c53a400d87aa000c746800f1cee003474280111cd602c472194a305321692008c3d50006532c746400f80063a341ea94cb00063a34356800706d6003c3c48e8f07ca3a2c145875d07aa39ac1ff80b1184215f4721400f80063a341ea800d841e1a64920842e800f000c3538e8c80070f54241800306d6001c7218469001e0a640068e8b066e0fc2006c00d0256000c1ea80071c86003c14c8e5f02be145c041845f0ec2564c45a88bb203a222c740853f19d63a0c2cd8e6a801f001c721846907aa000c006812b1d0e11dc0088e8b0c9a0a2c22f9593029e22d4735856f20ba4cb472f800f02be0dda008c00307aa001c72190dd1ce60a0c743846906d60034095868509061ac43598e8904c63a3c24582490ebe163c3c88b8117ee03645f140078322001c7458003001a04ac1ea86b31d1e0044743835f0b1e1e441e240118d664e3a003c00d0256118403f800307aa564c8ea88b5000e00bc05894af1cb239ac74392b919d6397c29b8e80800739dc006812b0d0a0f542418d571aaa000c23383531c8601fc230801900663a1c24d86b10d663a24747848b0b1e1e4400880b10c9639ac14e81eb037a310c91c82cf07e632fa019ce4300320f54358843b19d6064200cc4670d62) (ReplayFast.packedGroup 6 0xf601e802f0056111429184e9037e4c3c269958d00564c3c269846300fe16dc002860f006e01343168099072e0a3403e86ad087a0e3c92e407d88f211c420284650a4a036c307802b0822182c326849f19ba4b2c289849100f9021e21a8000807b00f4017802b21b21112017c02b005e013e98784d2805f02c4291802f02fe121c027802b006e0a342748123037e149406d851106b6140423c85150b1a025c250809302ba142c05d90b9010e4c3414b91b081271014018846100fe14d425281f6810f00ac091803701765334a8890b9261a062c57191b0809f00aca2884e8805f02c427484870a5e00bc0bf811d005500be0588523005605fca28804f005e03f428b81bf094211e42c68095071210a4265402f8a5e00ac08f850a805700ac0498444805b017408c402b810e06540158007005e1ab40158005005900be243859d098e12dc01780c70056156c0df843d01fa166c085854306ce1c844448429110211e4072850e818f021c063803c810f021c01540c786a60354291402b812600ac222402f82de00ba015c487070a131c0158411035e06b42699307018e0a3429140c7870a163423b8515035a134c230816f2642221443980990aca1e440a24099899e1344a1a84788057131c1c284870376026426980c702e200ac98584a0818f121c1c284c7037602642698093098a031c33186ad087a1d6c15c8789163502661469306805b10442748523005a00f2049c1090a461ac40848523012613a4065838501fa045c31684870d4e11e420884290bee49c443387ed0132140412486270e420516359843c822f04240de85228213131c04980cb070a042426984e9028a104408b80fd02fe1934231828d0b6e1194316848708f21014938815510c2142c290831c822f104423b864d08c60a342db846502fe10e435a862d090e29ec21e84790b260c7408b8791080a134444984a10ad605540be93ab0a15051604980cb070a131c08484d309d21aac2db838508ca03f4ac6862d0d5a121c23c843d0b261c842688145008214849d392c5246e509c68e4145964e0e4c58f410989d216dc1a991eb259a148c0008501005a091c20886ab0d5a14a409a8263087a2f6c2c9848681ab00b40ad40938162024c26940cb810e02c4269808701271fdc0ca40878ab606fa02cc5a90a3611fc232832e809b16dc002804d06360c84091908d03ba08bc1ec81b08017002c017c7f709a5002e0058235009a42343ea400b846a002c03d802f08ca002c065809300b2126c21a83210e26105c27086db048a1a543024059886a021a017c00b0196024c11a830f064201ec21a802f000a138402c9524818f0424222402f888a08d4005807b098e002c065802e810f0c3c02cc7390e6e1b1c043402f896e13a42cd810b0331002e0658093046a0134187832100ba54840028145005e01dc01c80d50392421427086c90db6031c02c85ef0e6e119c0fc8529098e12dc0058cd10a0634420e4c05d286a07243568739098e181c25b8444839318140fc86c70e6e181c084c4b7098d035653d80cb26e500be0a280cb064201b406a802f016a1fdc10184d2805f01b406a814501960c8401780b588ca16842a8402f80da035405a9521000a042401791a109a500be22284c7070a118425b802f25264c820a2d521012616ec0ea8bd70392024c00285b70fee134c1908145286a03f411a804d093601dc01c81fb1616080e263816f088907ee09a86a727590726a9087f70b76024c5eb85b7000a08d4026849b0932124c03b803900ce072458580fc839304d43378446819708d411c804d019600dc12080728197024c06581c9086a0c3c11a831b062e0c8ca9084c502a246c42328605006a120426981fb0a8a08fa0fdc4c509021ab4232830f2b220c6c34a869b0802083c0f08549016213dc2b883c6839310d411a804d06360c84002908d098a054423285b70c0a120434a846f0362072406a85a103c1072603681dc8197024c02680cb232e13148dc848102a218b430241518db61b1c26440cb819608d418d831706464a04a9040cb846a01ea049c0cb009a08d421c9143047208f404981fb0d6a465c85386b109a610442ce8233087a054426340cb8196017411c823d046a024c0fc8439039210e48dc85b72415032e02e8239047a08d404981f90872180418d832110f21ad431781fb000a46e42db92df0822001406583850b261e44a8a8ce909e634da0fdc439039107e609584a883930c6c18b832306420f3c10d41bf89d200141c2417b82f64354a13839317ae4fe497f90d12a1a072465481bf0f761ed46a041c9893601ec0bf41bf995234c43d78d32837b157c00041af835e05fc26941af882206b601683530a45066624d8a70832b02cc0004191a1b2134a0bfc0af000105b63a1820d2139059e2dd83f703be2be40f1819705a20b245378aaf04622b5a0b2c2b711ce120ca3f92050146063484783690d5623320a7c47b2a2d04de69893f91a5d04c661f93f908410026230800880770a8c05e803a8243310c1678cbe8227120c0f0406b8f2215ea034c2b72322197409092aa800f00141a987d509a5001600284670b6211fc089806b090e01a400386b1018e1acc353849d01fa11e421e84110bee166439080f91a5e099ca6e8bdf058e143207cc0fd219e1214a86850104922f72034c00500d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe4e122943e834300140d08f968723015411c8424871f0aec6fa42519dae0a1c76341539d7e3b2c0a9825086bf015411a838e857b0af409b82bb00aa05d428f842506be114a1c7c317084a125c0ba94928203119402a8235020216842574377846a0ddc330874f022502e600d80b906a1056e20d81a48207056c0814383846a1ea41c141dd831a07721c6c79104f50e169aa93f501450e0e0668108840b08d402a8305026e1194007828305ba0654a5085b50066041426e92370d624f7c102944086ff0b7489a93de855b139c84f427f886609fa0fec6b104310496a7381df03c6065c0928a6f04a6014c120418388ce196408940d1a61e3bbc05880af0002012401b8031050a07c40fe8fd5000a03441568331024610e40e48261067a40d481990371f5616340c184b101cd07f60f88fd520660ab42db81fd039249bc9a3404b849a012a021c04307d50de62e182da82f729ac5e040cf819e53bc0bd43638a360e0a003c363000d059e0b380068033006400340338066001a006c00d000d0dde2a7800686e314cc00341a5834a001a089c113000d003e007800682cb05940034307860e001a008c011000d0db625c8006843308640034215842a001a1b4c5dd000d0d9ea3f800686bf1714003435b86e2001a1acd0cb000d0d5e1e8800686a30f840034337a90a001a19ad1d9000d01a6034800681e703cc00341eb83d6001a070c0e1000d06260c4800686634c5c003432f9e4a001a194d35f000d0c866388006863f333400340d181a2001a18eccff000d0c6e80f800681f703ec0034317aafa001a182c743000d09be13780068347068c0034301a25a001a17fd28d000d0bf6a68800685bb4dc400342c79c2a001a15dd477000d0ade3c680068567464400342afa472001a156d1e1000d0a8e7b08006853351d40034297a38a001a149d42b000d0a468c48006851741740034283a65a001a13fd3a1000d09ee90a800684cf0aec0034253a3c6001a127d15b000d0286050800680a7014c003405180a2001a125c2af000d026e04d8006848b0acc00340498092001a051c0a3000d027e04f80068483427400341a18342001a0c6c18d000d064e0c98006833b06740034197832e001a11fc48d000d08e62448006846b120c003405580aa001a118ca2d00c6294a117c24d045d02ae2ae80aa845f1894a0e422d891e001a027c007009e12e208bc463022d086e5ee84f117a9036e06d821b15161eec530421b8f5a1ed452f42138e3e001a107c5930a09012e025941c841b174c1438b7a84072f4c5f5855d17b507e60fc8a3b14560de451441fb800e21e40d1942083f328f451a8a33145615742f083c283ef0d3435c416d800e120c0b641c9800e014c118909c819b001c1ee80cd014506fe54082dc837b0c9418f81aa8377001c87d909c83630fec0d7c1af0f6e1ec43de8cca835f06bc3da87bb1a8506be66387ad199106b61d8944b0765067e05f8eca8333313462787b7188505fe0038463051a3f040be917f02fd02f615180bc832b1d540034191800e120c2d4851b083d062e28a84d51df505ee26d87b31941056e02f8a4f14a20db452f4155800e4a8c2e394e3022504360868fd6829f0c449424145800e193402a84890f22164c90a41438f4e1d341bf413791c2001a096d241000d047e510806100c6286a08ecbb500c6328208cc3951ddd045e2308ff8821f1d7c3ad902a82171c842fb813682131e4421584d1029d03f667b80570e6103e60038051033a027a07ac39b028500a60b980290739039600384690866521a06dca8515061ebc52c40d581623ad2065c093000a3f5c04980b300021fdc064c0b11de1031e7e880b11dd1026615b80068127024c3fb800701260264246809f0026468204cc099000a0004087810d1ee10266003809308d212348d080910026028404c8007012612348d080130142131423491ab01220014096932d0192032c13d80c68197001c320871304da15dc08940c98572024a063d3c1025a00049b29363146e02cca7f40998ada09b408940938126566c00380990346001403e821301261314063812f2a5a0d24a954099800e0324002807d0426024c04c8001225e15cc262959b162213d424d8b028193001c0d1800500fa084c04980cb01921314acd8b13039a3b2a065c12f2a5a0d24262959b2a550326002807d0426024c063c4c52b36288a04cc10f021a3aba04bc299000d024e03e8007016200147cb80af000244bc0be8fd91ee2118428b80bf118d01fe7ec83911fad01f64298006809f068c26f404d90a2001a01ec0070b5211947b0932c805b0b6c87292888057001c2d48465091a146c0c383730191002e00381a324e616a4232848d0a36067a003c02d0d6200b435986a7007a001c206835309a603f42088487087a17dc21480af02f61c84000800b19e2126c015859f0b2606fa01ec0fd000e00b435386b308221114243803d087a17dc21487210b32002c015849b146233c2015c02d0d4e121c00586b319c603e4697400b800e1034005860a800f00b435384790056001ca2881ae800f001c01686b101e9001e00384110d4e00b2003c47908fa1a14307802d005606bc003803704fd00f60de802d890e00b40158191007a03f4016817f005607f43ea402f84821542016c02b005a0004057804e805b00f4017802d09b1) (ReplayFast.packedGroup 6 0xdac1a980ed076211ac02586a70d625374002823506da01241828143013e003c2db86b3002201640be819103d240fc81e8003207107a623884d103d23edc8338593243d07a6a8b90611f7249c405b929f240106468259045206641243c885f716710166020800508d6012c11a836d00920c1435381430b6e1acc02c8f8b1f1a545c7c0406b824600dc039926f03c501667bf80d120090106235804100971ac413c404180820a740f5832b072607a42fd86590f020124045846b046a1acc35883b10226027c1a8851f0a3a053ca9b832504164e6c1308073006e43d4a5d404180920d4c00886a708d619642fd8059046a1acc35883b10426044c1b48377013e0c141a8836d0b7e0ffc0a0814f2a6e01ac192873904c2126c0398017006e05dc18482fb0cfa06c482d902f00821f82008c04b00921a9c2358ef10d6208d43598279013e00440c8804e80d754dc0a7800100f600e4a5a404f9dee3bbc77a8efb001a3bf2008c2350e3653c41b1804f09460042025c6b11dee09341c0804b08d6065424d8ef10d6608e4353815b1dfa3bec00282651dea01d4107404b9dee3bbc21680b30d4e11ac11a86b304263b2c0ad8efb1dfa00142db804b1dea1c74035423f8cda08fc82242cb85963f521e3c7d727f10f161a68ad283cb158c0f28cd886eb0384200421b81c22dda101c03522f107e601b812300e50106020837d03f2080c1ba841d0c22086a1e1d57528ce0caa020c37d04923b8c0208f788613022c11a877b0ce219e4184842286ab0bec19f835481572e5c5ca8b9b17222e7c3d884ef01550cde145846921ae08d402483b1006a027c84f819304d209b401383b902250956368852c8413464c19b8164818708d4024809f03260cc4182803905e60ec4045836903ce094ca2c80270da21c5499480c3024601cc15a820901cd093e12e8255049d0ece01b8123000105d60ba832e80d717dc126879100d62fc4662834300b90916122819701450dc60c581091e2508b61b8822c86e7119c33b811286d3014c1258240863303841fc82ae80bb072402e42f380720bca185c0af1b050c0e350814285e704a40cd42cb88563f5a086c10d1ee109fe262813500fe53fc5e4423f885a40ca0f6c4690b760a0c35a8360837f12dc138858d0a2a3eac0ac84b4836f3ddc7ce9007077a40220cec1270337095c0394187801e04441b041398092027a088d46f06ce066a07bc33d0412097a06ec11303061a6435b406b8f2217dc03587bd1a7d02760248235013e0ec407b809d0072096c03b91bf08820374134826d004e030c09f849703c103768d1809d94ce0aa455082d11581016611a845a808f011c04e852108ca044c1d88283041a1a641bc8058813b14842328113076202740238283041a1a6435b87d700b10276005802f1de20374023c2350092027c0c685b507fe0ec42908465022609b424d8699013a011a06ec3b10a421194089826d050608342908465022608d4024809f033a0ec406e803904e6009c26680b481bb299c54d8c36813b08d423282210a42044c024809f031a0ec41ff87850e0a09b45708ee480b3148423280590b6a155202cc3b10a4208d4232811304da012404f818d07fe011c10686b6808f1adc12d8047279a4e9403d404783da3b9201ec08705b900be2908465022608d4024809f033a063418283b109c2137413c80870d921b5c36d86b104b61ad413f83170f4e299c154830307fe1e146328275037d002e00583b300920132005c2f3001600bc18c84d70139002e179800b030e146c2d485a3007a06da005c2f30a3616a42d1800b08ca08fc7788713030e00f43e482d4807b1194183851b0b52168c3a680470eea0b2a017c2f30a3608fc01785a9072e016435a803d1b02094c050405988ca0c1c32e85fb0a3616a41cb811109be01541b486b70866495c04592ac805f0bcc28d8465060e08fc18591bd0271002e17980dd000a0f6c23283070b52146c0058055025a09cc017400ba4e601641b086b1001503761d884650b5249cc18380870d32052c06e82f988ca0c1c2d4837300560b2a06ec08b01b9038e071803f14ce0aa436f40e381ce038c0b5870705f231a453386de85e70bcc1d9804907770acc77d43b3800a0e060598eca85e70014179812b01663b42179c0051d9602cc1798ef90d0a001475d84670d661ac413c82e907fe084c57d83811ddd0bce77880051d963b942cd82f30a2e3afa12dc03904b6083403b43b1846a0124050437f809200dc27380a0857b012401b809f01420a5e03b81b9000109e6043819484cb08d414b86a70579098e24d837e80bb0174132425f80ba097a03ac05d04c5000603a800080ef01dc000407380e6000203dc07b000104a60948000824f049c000425784ae0002038c0710001097612e800084ab0954000425b84b60002037c06f000101b60368000841b10e400041238246000201ac035000100de01b8000807300e4000404980920002098d0e30261016613c8058801b164c006408182e2020209cc5a9027106067768180840b49cc10240bb8492083205cc0bb0171056e0ad848a83ef1c540fb41bb8c6206ea0c8c46503210e962c6954a806708e4019437188a20dc20d2c23f0349052e11f814a86f319d41bc418788ca061a1cec2390b7101d6024807480ef012403b4073809201ca1cbc23f22e9)) (q (ReplayFast.packedGroup 6 0x191432080ab008e01ac1718f851f163dfc0848f8c80d740bc813902d034e408202cc0110366091c002846d00064c5486c8235243a45e4009824104da044c0ba826b0522064c2db8355048a01a41bb8369001e022c15d946f06be0c9c03a86b725460fe4363815103c617b45e580ab008f0d3c7c0402d8022000c00793c1005a3b6c0208075030e3bdc15480ba8083004400780151df6001477a8ef108ca08d4a3786b506da3bbc06681091df900b60578010802b0d9c355836080230ec41258011000a080c0208037002a0adc001859d007208cc0248235013e05f4025802d08ca09e494e8193001e01b418283b10b6e022c0f1911d0e264b6418c853d28660b5406e80ed02820aa41b7804680973bc47d69043028e3e02023c005204e3b947bd817f1f3d010600885b70082078c02380030022010403981c907620aac2ce8049046a0c140168225000a49bc1a182af041237fc1c78e0306ca382a023c0030022010403981c9009208d404f81930b3a0c142db831f005a089410180051de237e47d69043064e05fc179806b1f0101060088049000608d404f81930b3a0c141d885b7063e089410180050252048c0208047016a05b46ff8db31b0605fc6e14047a5b21c0ca5b82b0808300440918049000608d404f81b5025201041d88465000a0c1418185b7005a08943f585530d6e4b6418d4041802216dc01683c7008240ec2a940418022003c2db911d03c500ee5eb940500e500b6008820d001d00ae11b83bf2a41004602480030022080c11a808b08ca0da4141809f041a00ec016802b0082146c1cb82ff0096011a020c02d007600442328283041a012411a809f0406000c02083510182011e0588a9a808311940088203000601241598283041a1adc15283b1046a11bc13a947d008e02c401d402b809208d4182809f002200ac020953680571194141800300920acc10686b7046a027c1b4808b0a360e5c01582fe805b000c008846500920acc141820d0d6e08d404f83690116016428d839705fe00b4015c127005500b6001801108ca0a0c1068059060e197c01683b104ea09b40248235013e146c1cb836901160bfc0d1803b05661adc04383050406012c0378a67152606041fa81fb075a4ecc0648a5b156501be61e81cd1489016601d80030022119402482b30506083435b83b1046a080c02c82a508de09d4a3e80b1008d01061d8823508ca11bc13a947d04e614848de80110506021c1b6800300920acc10686b7013e0da4045950700da01040374059802211941418235007608340248305013e000c1a8953701fe02f402c8a7f03822c8a02cc1c7039a289201dc0030022119402482b30506083435b808707620aac11a8305013e022c1018dd3007605e41b6806f06a254dc07f80bd018253fc06a8058818300e416040bd809204d40f9803900e5016611a808b08ca000c35b8dd300b201be8b7846f01821dc48dd4059800654dc7f0805900de346468284eb14fd01be0378a7309e233f2037c4fd09ca29e202ccfef1fca3b3c053904480771194008804905660a0c6e98087011600ec183814b097e0be201dc46500920acc0088283010e06ec1068235013e0da41d8808b0406000c01d93c100b200dc0378fdd000653fc35b80bd08ca1f5cac8944f029d02f600180d5188a0aa415280bc81ab02fc12840bd829a0df202cc01108ca012414180870376000c11a808b07620da401d93c103de0834182809f008209cc2379537029e52d40394041804e0afc25382f5029d00ee024809f0072079c01382bf0172066c12b8449065900be050835104da0c1a008c049046a16a41d8809f00b20d4407f8011006a0ab2008c5b50b5208d4024805906a2082c04f83052a6e0acc017836d00820044232815b0762162c001849b00f61adc321803b04da044c1628545019e03241f4840b039e07042798a5c8077012411a83050b52027c02c953700820acc0178351029e16d4105849b000200e400184650d6e01ec321832501fe00ec1b6801102b60ec405e8a81000200e40018232817b000c162854b224a09d41d58a6705d20ad450f80d480b3119411a83b108de09d424d947d046a1484024809f0292005400081a900ed00be11a8049013e0ec42d4808b0576021c01e8205052e00cc1318035005d010600885b5076216a423282350b160104237826d243a0e2a025c0390335010682d8049046a0c1404f83512a6e053c192810501fe00f401d903f20963e347dc847109d900ee1d8808b046a012415e803704de08340c78072802316d47f18049046a027c15983b10022083401d864b08b209d4020947d0292005403b800104ba4d22020c235009216a42c58f971fb614641c68fe0807711942d4858b0226144c7f08fdb046a0124001879104f619347ef4011809216d415986b70007000c1a980af0021003601b8072800701042db846b00960ec435886b3046a1a9c045824b04021474001803b001a0f0c1958123006e01ac2e68073017a090c1c78df91c160e1c701400da05e40a48109023001a40b201dc003046a080428e83b1049601042db86b1000a022c6ff9027007601ac1e14003846a080428983b104960124020809f02fa0aac2db831f0d621acc002835300220dac14485bf00d603b4001905b2016415c7c28fb107ca092405b813b102a0b4a001c041063e) (ReplayFast.packedGroup 6 0xb424b82bc808f08d43d486a10709005e0018041003e1ea40238003003e308c56881c50082515c00a8235016a027c04587a9019601340d080511d76310c2b98c3b00ba0b445c0849b002e30ac15e84f306f6387202ec7a91502493c1da404780a216f46214041a8ae001400f82350f52011c020805d0932033202ec003011608d461182d11702126c0e494051856313402e806d00920ecc198806715a101b605780611b06292c1a482ae80bb00140cb8305065e012461d80af09e63bc2020c005003e08d43d4804104ce0e14621805198461eec0284041800a007c04582350f5201040908c190e2e0e1496a82d10636101c1a58b788083001400f808b046a1ea402e87b70f76307c6118715070a0334a02849706360d34020405d800a007c3d4805125aa30843de82d1189650145bf4051989e308c3de82d1189a43b45c040478006001400f808b046a1ea4070805d07e60d1c1a1833b068a0144036809101564b543c48a4b189a2e04603867900be141c10e804681572dfc5248c051896017c28382f3008f07e402390068123000c00282350f520244379406d8006001400f82350f52310c0368091870a1a9c032405183ae014404f406d98824b54621405d800608d40708005003e022c3d4805d1b063bcc77a82af0636163c194838503ae310a02ec23501c2001400f808b0f5202bc024809f0662075c0e9805d055e0c6c0e4838500da2b4202ec0030e2a1c5c6e180911bf5007e001808b046a1ea43c7801f01c2017405580b7000a515c0288241013e0cc40eb81930806019c05d83f3017a02bc0fc83b30392191424b853d21ee095406e40bd800a022c6c18ef506361e4477d40bb800609dc7798ebf02be3b92028c00301c201440298049015e360c77982af0a7a50cc1a183451dca0f2422b86de816f515c0018235003e1ea41ba8345043601743c7801500f601cc24d8037016d02ae001801f046a1ea4055837504360d14a2b8015017601cc01b80ca8177000c00f82350f5202ac1ba8345043601743c7801500e600dc2de80b78476106205ac0130092427c00a40ab8006007c3d4800501560a2c198818d0036012407a80af0f123bd43c886a71df502ae001800500ba08d400f80e10f1e022c3d4836900f20fcc15c806f055e075c6e18dfb1b0602460ae841880f3000c11a87891ed2119c32c82e480df022c11a809f03120a44028804906160c9a036c00303f201cc031c03500cd017611a801f01c2022c3d48715068e0dd402cc369055d007e3d4801f00c65014546806d0f660164614806f002e01740308349148d005e001806f0932442ca028c4718520724045823500920ec404f80dd0ada005c85781b903aa437c38c86210c26312200bc003009207241d880dd08b208d41109405148e00040e58017006a00dc01c8261067a300c03c878704fa0d740338acc80f3000c36487030a5a30c4198807880df000c24c910b280a30a40e4808b046a1ac427186c30e0a0b245fd806f00920af404f80cb049e16f2037c061148e06e41a4809f25e6097a036c003003e1ea4a028a8d2216018c0e4878f046a304c60f87b11836438c30e849900da1ac406f84c109c60dac60a870509fe300445e92ef03e2236c46a886b107610c4114825f069228fa036c499280a307c609808b046a41140ca823f0a1213cc02483b1147e305c04f871b0371018e3d486450936016460c87b10f5a307c87c8c2080b31ebc3da87b3188243b461f401f8f1e1ea400f849b00b21ed43d98c3f0c8204c202cc0590f5228fc5b98c1900be1ec43d6820d183e4fe461040598f52016460c87b10f5a307c8a88c2080b31ea43d787b50f6653f4620401f8082007c3d787b50f660b445bc8b7d0fb22dfa00fc003046a01043c787a916e6304c031804900ee027c01b80390196007c60f87b121c607542de401f800608d460980630092027c1d880fb0f1e022c3d481f7062a089c11e8c01183a186c02c8c1905061eb4233853b01de1e2465c836b003e306a02cc1d52a15010603d804100be0b441184041944e01845ba402f819a00b611a815b0f3a0b6435085790145007619a801d0565008e0c683b70045004600882b280470a640c68451013d004600e8358801f034476e4003801e004400183db21b20052001c0030022003c059801521b20432001c02d0022119411a800f0166005486c919323420da40e180130526090404f802f04d60c44082802304be0bec00186b5073a3f341658247145e28a406c8a2b03fe28b2001c00f0022000c9b1813529fe28da016c01108ca003c0488015815e0e02007c02d0022003c8c98041046a000c016859d048a0da40f3800500b2119408981750a3a00440078015232616dc18f808b00aa0aeca378111026e04b41c882af0d6e4f840bb817d03264a8c1fc86c7024a040402584c903b2154c1e38bcb015e093477b4059800a113422c805900aa16dc120946f026e14ac1c893770aa101660168011001e464c020c361015e0102016c0030b3a0044002802d08da436498a921d051645e40348013046a0a44120817d055609b4089817500b2402c7bb90071f3a40447ff8157016e480440e88191192218c34687f50bea0e44802405980220014236931521b208d490e917900260904136811302ea144c13585b706aa01a41bb800f0366091c02c81ed06c2))) (q (q (ReplayFast.packedGroup 6 0x413411a80e101161ea4157831b06520e1482981d7263500a600680050022005c01490431f0214542c7811b0ebe1d6c811829d003d00a60018011098a00040068005046a16640148f8502de12dc58980af03ae04e2014c5990022005c98380331f120a7428a8011046a0004070800d0f520ff47bd875f00520a3c1798f768067000c98385150b32003400280110042000400b87a90cc61d6c9c8803307e63dec1548029018500ce11a80e1000a022c3d482af06360ca41c28f8b03ae1a1a010c0031bfe37ec6c18db3260e37e2008c0030002005c3d4823501c22aa4006930f002200cc331939100420e641ab803b0e2a1c5c6fd8d831b860574201403b87e608d4070808b00b10086001930f15520ff401087f306220d1400381f90176038a019c7a9046a038455480110066074c1a2806e8067000c002823501ce077486692030b3a119c33981e0802303840eb80d70792027a000c0010932004200fc0031df241648289047260e3e22008c00d0f52001411a801f006600443d481b105a250140214033800212640018235001a007c000803b0092027c0be833108d2119c0028033197a125c2ce83b31942012c26284f9195900ce006801f0002119c23480330076000c11a8049013e05f4198846708ba001424b859d07661d6c8268a971f5d00ee2348467093202bc019c0030b3a3bc4779859923f1006618d83848003007c0068005002e08d43d480cd003206c40d7849b019e000401d805700c200cc52e87ab14c100ce0578005046a075409b832f052208fc7778ef10d5600ca01dc0010362126c0d780cf05920f9416887af0f722fd463181c90076018405780f7151207541a480628077000c11a80490766027c19881d500762cf2000c0030362126c0d780cf046a017c03580490766027c19881d5000200d4033841280d706c424d81af019e017c1f2802d039208d403080af01ee01ac0ea83490146018e03183d300dd01ae54587b3150d018e14883af1dc9017e01681b11996015c03080af14be07541a482910179015e00181b1093608d402483b3013e0cc40ea840b0077018c000402d8362126c11a802d023a012403d81d5013d00b6168811517e50066006801f005a0062019c003000a02bc77a83711df500b600186fb0dfa1b1437186c90f52493c38a8005046a03340459405005a00cc18d87392a1a183c35883170b3a0db401d875b2082413481a9053021204aa01dc31700762f645e68bef02662f0201dc2d1194232dc6358cc1198607d4115840f058500ce1a6872f00f6065411f817b00ae1ebc5d6805f046100b600180050c820a8c12083310a5a037200cc7a9003e003400b87350e620d341a5801900061ea4927920f0d621aac320862f00ca01ec18b803318d200b400983308067001411a8033232a0282019c26b04da040c08990230a2601aa016c07b0176047a00cc0030f521cd41a5834d061a0c3c3988715001a001400b808b05360c0435886410c5e00642ce807b062e4d2c0578ef11de63bd40df8eb2803f003400b87a9003e000c37c82350d02547424c84e2803f000c3d48235001a001402e80170d02446c2ce818505360e84011801f00920ec404f817d032613740168499092e0ecc033804b0ed603a2016c0030d02061413682e4803f000c00687a9002e446c1d0802305361a042ce934b030a08d40028757003e0b94325866b116a217c0578ef11de63afc77a87f50a2e3bbc1b381451df5007e00180050932125c0f181df210a05f405782dd1de23bcc77a83a51ddd003600180170f52003400f829b005a0a7c3c4402d800600ec06587a908d200b403f8033046a0124068809e8067000c01d80cb0f5211a4016807f0b16025c05980ab093600cc16580ce8157000c059803b01961ea4234802d00fe025c0d1829b078a126c01982cb00061ea4907940502f602ac3588fdf021e1d747e940ab8f52493c38e942701fa4dac3d79363175901fe234829b0f52014414181b1219e190406a804317ae017c06d403b800611a414d82350f5216f40668051050606c4867864100862f5c06d805f006a00ea028c0032235007e0068017003e01fc00a808b046a1ea4055871700a102ae1d880990f52035411a8049013e02ac0d880d18ada034206ac037011608d438a803b041a0af2068c3b109320342055c2350092027c3d480ab0ada0dcc1d8808b046a02dc15e849501a309b408940b780061b0c36687828157022c11a87a90d021adc10682bd012345dc141407f803e08d405c801506fd007e00f82350f52011c008c385108a004202ed3ef07de028a00fc0030f52007c0368003098a01fc02e8af680ff000c262807f0f6a017458e407f8f5234343d98d09280a0b445e3406d800601fc05883a8808f000c065401f819616f2006c003002e08d43d483ff06ea086c1d38347068a007c02385bd08060a6c006805d800608ea023c00301961ea411a821b07fe0dd41a294a3001b005400640418006022c11a84030196126c08f82bc803f000c11a8375068a0ffc1cc80e11552007c065800301ce433400881a4803f08d41ff839900220e1200bc003046a1ea400f8041016a0c14a2b8015002e0dd410d8347068a01ec0398037019608ec2de80470332125c0664047a5aa2b4200bc0030082515c00a8235016a090404587a9002e1c5c02380cb00a3) (ReplayFast.packedGroup 6 0xa1c23b881f12a221da012c0af001b00340018025017e08d4024809f0116005c7ec8dd31fbe00a415e8f71228e1fe485180f31fb64c1c7eb4029800602fc1d882ab041a021c7ee8fd71faa02647f08365014e3f6c2e6947b26c2024a012c0171d96006e23480351439005e0018001004a006c7e78fd91fc63f842d78fd71fb6145400b846900523f7c04090d71ee100a61a98017802a005a012c017002a11a418e401b80023f8c00b80030d661ad400d8fd91f9e3f7c7ee8761049a02bc765919300ea04d4054401b8d6a1acc11a87d7003608842348014803b000c7ec401b800617cc8d682db1fba09340578ecb232601d4a7f8fd717ce2f6c27d8bc8802f3f3c0068017003605cc00e8dd3006e01241598235013e0ec40458297041a008c3f08fdf1fc20ccc7e64023806e01240ce826e803b01240068017010a08d404f83b1003a0aa41368269007203040138dd30046078409f83b88047012411a809f00720ec40458497052d007600183df1f9e003400b808500920acc1b4801b02e608d4182809f004a032c1688aa1003a03e40118207089e378c57140238006012415983b1011646b406f90ed0c660b6c5668acb15921844a7f862104ae094a00ec003022e05f47cb81ab0a2e03047f088c705be47547ba401b8006012409582b31ff5005e765801188d200d4046400d80021acc7f1400180020a04a2b8001002e003400e82810f5208cc177839300220d740d64011800600340008233002e0a0423386590d621a0c1eb87a900220bbc1c9818306d2007404583c103460c9c011828502a643140008017001a00741408235005206c405a801a8053005c006926f068a0102011c001001a005c00e82e1033d00760018281000a006411982ef08ce19640c1835b0d061ac41e0401986a60ae402d8339201d003600c800d00020a04045823506d2091400e871500860abc1a5821c803b000c11a8019048a1ea4000828103ce00bc1b4801d000a437c00b808b004606c424c849b059a0b3c02b80af1de23bcc77d8ef51b06062c3c882af1dde2edc12c8194804708d400c824503ce003400082810f52008c00992f314d202949bc809b00dd008e3d480010502079c0178019001a437c11a809f0052075c0e9803f26c229a4204401980020a0486f801900460034000828121be005c11a87a9003a079c017821f043606c424c801504b6514c35b4023801a000414087a90046079c9f8402380020a04011400d80020a0486f87a903ce00bc006802d002600e401f8211002a000c11a809f0f520cc4033920f002e06c424d81d5023d00b600687a900020a040f3802f06d2005c04582350066468c01d8245008600b416782cd17661eac5db40438e2a0d04157403b80020a0401991a3001a1ea40f3802f21be493c00b81b10936005403b4033801a1ea4000828103ce00bc00e90df002e08d42e091030362126c31d83170d6e4e340c18033016a027c013856d027900ce00b8001046a1ea400282cf00ae02bc0278ef0801b000c1b480010502437c04582350f520384006803304360d0c00282af07fa360c36686d105fa0a3429681831c0d00ce11a80e10f52000414081e706d2007404591a306760a9c052837500e609f400282af089a37fc1c78e0b0e360e0c6fc400d8f52000414081e7005e003401c402f803a004495093c2801b000414090df002600fc0068347002a00a60018235013e005c19881d700ce100a006c003046a027c00b808b0f520dd419881d7001a019c90784028047437c00cc0150071005e001801903ce000414090df002e022c11a87a9016a005404f825b00720304011874b073e44c411140238006079c9c6827d0f1202dc1bc82148033005c00082810032427c1a9803501663f7c1438fcc8033005c000819f046602c400c401b8ada027a00cc0010502007400b8001033e3bc42cf84670eae1ea435893f900323bbc059827880333bc477b87211df61ea42068213072a085c23a810a802f1d5c0008281046a1ea400280170032006c119801d06b6060c28980231de200a4358804e8053000c0fe4023800600041429007201640248088f9d0b3211843c8815d0a7e223444887bf0e4212f200dc7a90002005c00c82fd00061ea4000801700320a04045823506d2079c011801b002600a43be8183271a43a407892e30736026c07591c905ae076a014c0030ec6091405b8783055e1c04175402380061ea4000801700321d8c1b48235048a0a0400e808b004602dc3c182af05e21ada011c003046a027c0c987a90002005c00c876306d20914140801d000a01740458183271a14b41cd86d1095a0abc88782f30cf2019c20a86b1104a086424d82cf047e2bd200cc003000a0a0411a878905de119c1109109222e4bcc1988078802f0a04a2b4011846a00ba006c0050e2e0062000c0110002003400b8023000608d407080050f520a6c234828b23560a4404683fd0fe603340be81d7006a0d1c02881b7048e0a7c03291e88047000c00884c5046a0004070800d000a1ea401080231de23bcc1d4859900522c4c0eb80d70936027c5118b0300c20122014c0031d663bcc045823500ce05c419880f91dca014c29e40238006003400280110042000400b8029208241342c9803302c614c41cc80228067000c01983f3015e04ac17990530d4e0aa2019c003000a)) (q (ReplayFast.packedGroup 6 0x145c46380231f01004e00c8011208a004c01a846300a6401c7d680310492057401387fb011100d600690468027004400690188023001c0088007002600d401b8046806b002c003800d0032018c009804d006a00f4043820d1dde04642028ef91df63afc22f84730106175a01ec001002a001c00785af0122022a01ac6ad0001004e01280131de9009600380108027006c00a800100c63bc40098eef079a225443180991df649c435a8ef68027003c0038001007a021c18b810509ba1b6c35a92fb002900363598001800e0004008800c8003003c0038015009e000400980b100be064c179806c80030004058805e8003006c003828500b21184018802501121fe44398005008200040288057079a0ecc043805c804b002c02c816902ba017c1988042803705f4007401985560052007c00b001d005600383b080170124003c0af001602cc006805f000a4c3c000800b000e006c02e805704e20142005c00b0032001400a4019815e009400c800b000e1ad411f836100363bbc77a8045074a14542c6827103ce0584759878f007e02cc0838ecb0b760792012c00b000e1ad411f8361010a198c09a936300ea2eec0578c248017001c35a823f06c2464c9b1800a8033001c35a823f06c2411412680af1de2464c005c0750015001e0428663016602bc01280071d9611a48c9936300ea435c04e400780aa0cc40028025025a0aac05782bb0036021433180191de2003477b8ef51d7e09342c6800727c23b9401388350711001e2dd83f700f2001a00cc137032601541988025025a02cc15d8469232601a400c806d26c601d401a807f07f2044c1368064804b02bc35a800d08660b7423480e5025a028401281128037016c03780850cc60164051919306d2006c12386b5026a01dc03a80b300d6027c00e40a3815e018a02dc0a300b61ad402c40a3810a198c30780af085a018c234919300d201dc1178060810b167405783530d66003201ac05f002600d498780848007000c061408b81160a5a050c23502e9027e11a808b06310276001827e8137000c04e4097846a022c15e4093846a03e2047c08b02cd023600180928003000482d40858002034a040c003025501fe001821880f7000c056407981160e8a033c00300cd01de00185da80e7022c35c406f80060b1a036c08b04a5001e0038bae80d7001c5d84065800e2dca031c0031de50186001905280bf00047f1405d800240fa02dc003209d0166001800120a9015e0008f8c80a7000c82040518002412a027c0011c1d012e0018dfa808700047dc403580024182013c00705a5006e001900880270004809400f846a027a006c0011df9002e003846905061fa45d64007800e0f8c00686b3046a001c01a80130092027c0d9801b001a1ad4356930f0086002c1d880370172009c13985c906be0db481581e71db2409c0e280c701622b14268800e808708d40d9837f0172002e058800a8047022c0114035800e02cc00686b500360ec400683df006a1dcc17b94ba806b000c00d8037006a049c176816a806b00d400686b3026a0ec41b482350092027c00d80372946022c130873700e601dc35c849b000e06cc0e881c51ea6188201ac00d0036022c01f86b326c2004c02483b104b6067413786c329d5006e00380b3002200343598007036600d4a83801a806b000c00381b300da13140e581c51445006e0018007036601b426281c503a208d4024809f0762003404583df01f604bc0dc833f162602743ee94ba802702cc003400d8002001c174838b0166006a003c001001a004c01a800700863e32003c0030002383c82a800520b608d40038fb9209605740278873015e01241d9809f010e012a027c461110a485c25880af046a012409181f9013e039c0e48320809705f41e6903e80870b3c020c00300024154002905b260e412a01dc003046a00141d9808706da08340fc81c90092027c0c983b10b761acc045803b0186125ca5a837706260d2c2b084b30e2500ee3598164806b003411a80350092027c0c983b10b76004c042808b000a0f7c0f1812902460b3c0108252806b02bc00940338006415c827858d208900be001905920a21634823402d80060a34042934b20ae3ecc7e08f86802700341ef8013261e0a2c016802f03be05f40018001261e0a2c19b81ed1f1a412c82a83bd1f7100be0008003046a00142dd8f8d2096416c82a8fb9207e0db4262815909a212dc588402d80060004006828b08d24c3c09b817d005a16ec7c6904b20aa3ee404683bd006900b6001800d026e04b41458469000a0a0c1b3815506be0096136945680270004001800d000a3bcc77e8d831dea1acc2dd859d002601541988ebf1de216341dd800d026e05f409682ab08be145404583df08ee193401682d1004900b623b88931186159ca2284cf0bea0e42012c2e70746258a009c001001a3bf42dd86b30b3a3bbc0098eb3004a3bc400180011b06001c75f80051dea3bf4779858d0fea0e94430817d110e199c1c48ee4804b000400680131d663bf42dd83df002f048c0f140138002000c0068eef1dfa16ec0028ef51de608d40628ef106da13141d4932e801b000c00b8235001a0094765846906a6528c14d82a1019608b4047930b06d2004c7cb8351013e0c440be825f0006020c7ec8fdf1ee23f347ed8fe10a2e117c3269227048e) (q (ReplayFast.packedGroup 4 0xa5404d4005800a0034008828d1c0d001601280050042005e00580010026079c2d64013804a000c01a801301923f5a009c025001a00140018007002208cc0118fdf1ba63f347ed80310a2a163498380951ee23f3c01480968013024c000400580fa0002001c00100160cc2000c0010d6a001c0008025003a16ec00180bb00ce0fdc00b4003802200740048003002600142318018800b00340128007000208cc002801f005e009a00cc00d0036004401280070002000c00e8233000a002400980350032402c7ce8fc10b1a009c7bb4019801a006c0088025000e0004001801d0466001400480130a6a200441b8019005a00cc013c123011e00ea00cc0190492009a01ac007001602041598060803b004401a80b1003900d6012800d00360044003807b000608cc004813508c2008c7ef8f9729fe145c01a8029118e025c7b84035801a00941548ac8804702c400840098022000c189832304c200240588dd28013001c0068025000a07e411980208007003c0038013006a00dc011803d071e370c2148009000606f2004c00100220e3c02585af0d5a002470540238026380c011403d8046004a01bc28d002100d600680131c0e008e00a8007001e0304011806d011a0bcc0a74013801a004c8238011051a005400380110036118c0298df91f5a) (ReplayFast.packedGroup 1 0x1c0098039000a000c000819a80070054004806c800300540058001001e000c0068007001200940028013007200ac039833f002e06d404580712346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32417 : (runProg 6 (evenMask 217) (s32417,get4 s32417 0) p32417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h78 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z7516,(R u1 Z3 1)⟩,⟨Z911,Z4664,Z911,Z911⟩,⟨(R Z1657 u88 88),Z5432,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2630,(R (R Z6554 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3727,Z7848,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z5039,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5677,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2794 120),(R (R Z6839 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,(R Z5147 u78 78),Z1357,Z1357⟩,⟨Z2239,Z5794,Z2239,Z2239⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,Z4364,Z728,Z728⟩,⟨Z1511,Z5326,Z1511,Z1511⟩,⟨Z2430,(R (R Z6062 u34 34) u98 98),Z2430,Z2430⟩,⟨Z3204,(R (R (R Z7250 u34 34) u98 98) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7688 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z933,(R Z4911 u78 78),Z933,Z933⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨Z2663,(R Z6646 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3760,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1138,(R Z5073 u78 78),Z1138,Z1138⟩,⟨(R u57 Z2076 57),Z5715,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2841 120),Z6892,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z596,(R Z4136 u78 78),Z596,Z596⟩,⟨(R u91 Z1390 91),(R Z5171 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z5822,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3069,Z7057,Z3069,Z3069⟩⟩,⟨⟨Z765,Z4444,Z765,Z765⟩,⟨Z1535,Z5352,Z1535,Z1535⟩,⟨Z2458,(R (R Z6131 u34 34) u98 98),Z2458,Z2458⟩,⟨Z3259,Z7344,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3569,(R (R (R Z7748 u34 34) u98 98) u108 108),(R Z87 u98 98)⟩,⟨Z985,Z4957,Z985,Z985⟩,⟨(R u37 Z1883 37),Z5492,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2690 120),Z6720,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1203 24),(R Z5091 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨(R u57 Z2929 57),(R Z6925 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z4212,Z660,Z660⟩,⟨(R u91 Z1424 91),Z5194,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2354,Z5868,Z2354,Z2354⟩,⟨(R u57 Z3112 57),(R (R Z7128 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4524,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1565 27),Z5380,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R Z6254 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3288 u56 56),Z7383,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3644,(R (R Z7765 u34 34) u98 98),(R u8 Z159 8)⟩,⟨(R Z1037 u88 88),Z5011,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1914 37),Z5569,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6773,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨Z1307,(R Z5116 u78 78),Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z5767,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),Z6956,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z682,Z4284,Z682,Z682⟩,⟨Z1483,Z5277,Z1483,Z1483⟩,⟨Z2392,Z6010,Z2392,Z2392⟩,⟨Z3178,Z7173,Z3178,Z3178⟩⟩,⟨⟨(R Z828 u72 72),Z4596,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u24 Z1615 24),Z5401,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2578,Z6338,Z2578,Z2578⟩,⟨Z3306,(R (R Z7451 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R (R Z7525 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z920,Z4684,Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5443,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,(R (R Z6562 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨Z272,Z3745,Z272,Z272⟩,⟨(R u24 Z1109 24),Z5055,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1997 101),Z5684,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,(R (R Z6844 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨(R u27 Z1377 27),(R Z5152 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2243,Z5799,Z2243,Z2243⟩,⟨(R u121 Z2981 121),(R Z7016 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z748,Z4392,Z748,Z748⟩,⟨Z1515,Z5334,Z1515,Z1515⟩,⟨Z2434,(R Z6076 u108 108),Z2434,Z2434⟩,⟨Z3208,(R (R Z7254 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7693 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4939,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1826,Z5470,Z1826,Z1826⟩,⟨(R u120 Z2674 120),Z6664,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3776,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1147 u88 88),(R Z5077 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2102 121),Z5720,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2890 120),Z6897,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z608,(R Z4152 u78 78),Z608,Z608⟩,⟨Z1394,(R Z5176 u78 78),Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z5837,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3075,Z7065,Z3075,Z3075⟩⟩,⟨⟨Z772,Z4464,Z772,Z772⟩,⟨Z1544,Z5361,Z1544,Z1544⟩,⟨(R u104 Z2463 104),Z6158,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3264,Z7351,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R (R (R Z7752 u34 34) u98 98) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1002 24),Z4964,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1890 101),Z5500,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2697,Z6725,Z2697,Z2697⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5096 u78 78),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5751,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z6935,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4236,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1428 91),Z5206,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z5958,Z2361,Z2361⟩,⟨(R u121 Z3137 121),(R (R Z7133 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z793,Z4544,Z793,Z793⟩,⟨(R u27 Z1572 27),Z5384,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),Z6282,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3292 120),Z7397,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z176,Z3651,(R Z7778 u108 108),Z176⟩,⟨(R u85 Z1069 85),Z5018,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5599,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2776 u56 56),Z6782,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1331,(R Z5131 u78 78),Z1331,Z1331⟩,⟨Z2226,Z5773,Z2226,Z2226⟩,⟨(R u57 Z2949 57),(R Z6985 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z686,Z4296,Z686,Z686⟩,⟨Z1496,Z5285,Z1496,Z1496⟩,⟨Z2406,Z6018,Z2406,Z2406⟩,⟨Z3188,Z7182,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z866 65),Z4616,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 Z1626 24),Z5406,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R Z2588 u98 98),Z6390,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u120 Z3310 120),Z7457,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R (R Z7529 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z925,Z4704,Z925,Z925⟩,⟨Z1786,Z5452,Z1786,Z1786⟩,⟨Z2649,(R Z6576 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z3750,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1114,(R Z5061 u78 78),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5691,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2831 u56 56),(R Z6868 u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z586,Z4100,Z586,Z586⟩,⟨(R u91 Z1381 91),(R Z5157 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2249,Z5804,Z2249,Z2249⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7024,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4412,Z754,Z754⟩,⟨Z1519,Z5340,Z1519,Z1519⟩,⟨Z2439,Z6088,Z2439,Z2439⟩,⟨Z3219,(R Z7277 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R Z7712 u108 108),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4943,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1844 u34 34) u40 40),Z5478,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u120 Z2679 120),Z6678,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3786,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R u85 Z1187 85),(R Z5082 u78 78),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,Z5725,Z2117,Z2117⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6906,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4168 u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5181 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,Z5845,Z2341,Z2341⟩,⟨(R Z3099 u108 108),Z7073,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z776,Z4488,Z776,Z776⟩,⟨(R Z1550 u78 78),Z5367,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u104 Z2470 104),(R (R Z6194 u34 34) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3270,(R (R Z7357 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R (R Z7756 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z1018,Z5000,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5525,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2708 37),Z6737,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5101 u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2175,Z5755,Z2175,Z2175⟩,⟨(R u121 Z2937 121),Z6940,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z674,Z4255,Z674,Z674⟩,⟨(R Z1468 u21 21),Z5219,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2377 u78 78),Z5974,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3144 121),(R Z7152 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4560,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1586 91),Z5390,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2552,(R (R Z6310 u34 34) u98 98),Z2552,Z2552⟩,⟨Z3297,(R Z7437 u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z187,Z3665,(R Z7818 u108 108),Z187⟩,⟨(R u85 Z1079 85),Z5022,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1969 37),Z5617,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2781 120),Z6795,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1348,(R Z5136 u78 78),Z1348,Z1348⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R (R (R Z6994 u34 34) u98 98) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,Z4316,Z690,Z690⟩,⟨Z1503,Z5311,Z1503,Z1503⟩,⟨Z2414,Z6032,Z2414,Z2414⟩,⟨Z3196,(R (R Z7192 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z883,Z4628,Z883,Z883⟩,⟨Z1642,Z5411,Z1642,Z1642⟩,⟨(R Z2592 u98 98),Z6512,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3339,(R Z7472 u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R Z7549 u108 108),(R u65 Z23 65)⟩,⟨Z929,Z4732,Z929,Z929⟩,⟨Z1800,Z5457,Z1800,Z1800⟩,⟨Z2656,Z6598,Z2656,Z2656⟩⟩,⟨⟨Z326,Z3755,Z326,Z326⟩,⟨(R u85 Z1128 85),(R Z5067 u78 78),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5708,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2836 120),Z6885,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z590,Z4120,Z590,Z590⟩,⟨(R u91 Z1385 91),(R Z5162 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z5817,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7038,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z759,Z4428,Z759,Z759⟩,⟨Z1528,Z5346,Z1528,Z1528⟩,⟨Z2447,Z6098,Z2447,Z2447⟩,⟨Z3234,(R Z7300 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R (R Z7737 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4949,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1863 104),Z5485,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2685 120),Z6690,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,(R Z5087 u78 78),Z1193,Z1193⟩,⟨(R Z2138 u34 34),Z5733,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u57 Z2915 57),Z6916,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,(R Z4188 u78 78),Z621,Z621⟩,⟨(R u27 Z1404 27),(R Z5186 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z5852,Z2348,Z2348⟩,⟨(R Z3103 u108 108),Z7078,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z782 8),Z4508,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1554 27),Z5373,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,Z6224,Z2477,Z2477⟩,⟨Z3277,(R (R Z7361 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R (R Z7760 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1030,Z5005,Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z5552,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6754 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5109 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z5761,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6948,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z678,Z4268,Z678,Z678⟩,⟨(R u85 Z1475 85),Z5251,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2381 u78 78),Z5994,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3160,Z7159,Z3160,Z3160⟩⟩,⟨⟨Z822,Z4580,Z822,Z822⟩,⟨(R u91 Z1596 91),Z5395,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2565 u34 34),Z6328,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3302,(R (R Z7447 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z191,Z3708,(R Z7826 u108 108),Z191⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5030,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z5671,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2790 120),Z6830,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3888,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1353,(R Z5141 u78 78),Z1353,Z1353⟩,⟨Z2234,Z5788,Z2234,Z2234⟩,⟨(R u121 Z2973 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z695,Z4344,Z695,Z695⟩,⟨Z1507,Z5320,Z1507,Z1507⟩,⟨Z2424,Z6044,Z2424,Z2424⟩,⟨Z3200,Z7214,Z3200,Z3200⟩⟩,⟨⟨Z905,Z4645,Z905,Z905⟩,⟨Z1651,Z5424,Z1651,Z1651⟩,⟨Z2616,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2616,Z2616⟩,⟨Z3372,Z7476,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z7519,(R u1 Z5 1)⟩,⟨Z913,Z4668,Z913,Z913⟩,⟨(R Z1658 u88 88),Z5440,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2639,(R (R Z6556 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3729,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1106 24),Z5040,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5678,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2804,(R (R (R Z6841 u34 34) u98 98) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z555 91),Z4068,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,(R Z5148 u78 78),Z1358,Z1358⟩,⟨Z2240,Z5795,Z2240,Z2240⟩,⟨(R u121 Z2978 121),Z7004,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4368,Z733,Z733⟩,⟨Z1512,Z5328,Z1512,Z1512⟩,⟨Z2431,(R (R Z6064 u34 34) u98 98),Z2431,Z2431⟩,⟨Z3205,(R (R Z7251 u34 34) u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R (R Z7690 u34 34) u98 98) u108 108),(R u65 Z32 65)⟩,⟨Z934,(R Z4912 u78 78),Z934,Z934⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨Z2667,(R Z6650 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3762,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1139,(R Z5074 u78 78),Z1139,Z1139⟩,⟨(R u121 Z2093 121),Z5716,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,(R Z6894 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z602,(R Z4140 u78 78),Z602,Z602⟩,⟨(R u91 Z1391 91),(R Z5172 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z5829,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3072,(R (R Z7058 u34 34) u98 98),Z3072,Z3072⟩⟩,⟨⟨Z768,Z4448,Z768,Z768⟩,⟨Z1537,Z5354,Z1537,Z1537⟩,⟨(R Z2459 u40 40),(R (R Z6132 u34 34) u98 98),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3260,(R Z7346 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R (R (R Z7749 u34 34) u98 98) u108 108),Z88⟩,⟨Z989,Z4958,Z989,Z989⟩,⟨(R u37 Z1885 37),Z5493,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2691 120),(R (R Z6721 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5093 u78 78),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5745,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6926,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4220,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1425 91),Z5196,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2355,Z5872,Z2355,Z2355⟩,⟨(R u57 Z3118 57),(R (R (R Z7130 u34 34) u98 98) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z789,Z4528,Z789,Z789⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),(R (R Z6256 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3289 u56 56),Z7384,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3645,(R (R Z7766 u34 34) u98 98),(R u8 Z160 8)⟩,⟨(R Z1038 u88 88),Z5012,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1915 37),Z5585,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2753,Z6775,Z2753,Z2753⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1324,(R Z5125 u78 78),Z1324,Z1324⟩,⟨Z2222,Z5769,Z2222,Z2222⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨Z683,Z4287,Z683,Z683⟩,⟨(R u85 Z1487 85),Z5278,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3180,Z7177,Z3180,Z3180⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4600,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u24 Z1620 24),Z5402,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2580,Z6340,Z2580,Z2580⟩,⟨(R u120 Z3307 120),(R (R Z7452 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R (R Z7526 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z921,Z4688,Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5445,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,(R (R Z6564 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z3746,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u24 Z1110 24),Z5056,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1998 101),Z5687,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),(R (R Z6845 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,⟨(R u91 Z1378 91),(R Z5154 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2244,Z5800,Z2244,Z2244⟩,⟨(R u121 Z2982 121),(R Z7021 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4395,Z751,Z751⟩,⟨Z1516,Z5337,Z1516,Z1516⟩,⟨Z2435,Z6080,Z2435,Z2435⟩,⟨Z3209,(R (R Z7255 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R (R Z7694 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4940,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1827,Z5472,Z1827,Z1827⟩,⟨Z2675,Z6666,Z2675,Z2675⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3780,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1148,(R Z5078 u78 78),Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5722,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6900,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z612,(R Z4156 u78 78),Z612,Z612⟩,⟨(R u27 Z1395 27),(R Z5177 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z5840,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3076,Z7067,Z3076,Z3076⟩⟩,⟨⟨Z773,Z4468,Z773,Z773⟩,⟨(R Z1547 u78 78),Z5362,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2464,Z6166,Z2464,Z2464⟩,⟨Z3265,(R (R Z7353 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R (R (R Z7753 u34 34) u98 98) u108 108),(R u65 Z116 65)⟩,⟨Z1005,Z4965,Z1005,Z1005⟩,⟨(R u101 Z1891 101),Z5506,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,Z6726,Z2700,Z2700⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u24 Z1212 24),(R Z5097 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2168 u98 98),Z5752,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2934 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4244,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),Z5213,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z5966,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R (R Z7134 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4548,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1580 91),Z5387,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z6296,Z2537,Z2537⟩,⟨Z3293,Z7400,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z181,Z3656,Z7784,Z181⟩,⟨(R u85 Z1070 85),Z5019,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1939 101),Z5606,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2777 u56 56),(R (R Z6783 u34 34) u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1344,(R Z5132 u78 78),Z1344,Z1344⟩,⟨Z2227,Z5774,Z2227,Z2227⟩,⟨(R u57 Z2950 57),Z6986,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z687,Z4304,Z687,Z687⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨Z3192,Z7187,Z3192,Z3192⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4620,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1629,Z5407,Z1629,Z1629⟩,⟨Z2589,Z6398,Z2589,Z2589⟩,⟨Z3313,(R Z7468 u108 108),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R (R Z7530 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z926,Z4708,Z926,Z926⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨Z2650,Z6578,Z2650,Z2650⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3752,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1115,(R Z5064 u78 78),Z1115,Z1115⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5692,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨Z2832,Z6869,Z2832,Z2832⟩⟩,⟨⟨Z587,Z4104,Z587,Z587⟩,⟨(R u91 Z1382 91),(R Z5158 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,Z5805,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7026,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z755,Z4416,Z755,Z755⟩,⟨Z1520,Z5341,Z1520,Z1520⟩,⟨Z2441,Z6090,Z2441,Z2441⟩,⟨Z3225,Z7282,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R (R (R Z7734 u34 34) u98 98) u108 108),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z4944,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1850 104),Z5479,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2680 120),Z6682,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3799,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u85 Z1188 85),(R Z5083 u78 78),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2118,Z5727,Z2118,Z2118⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6907 u34 34) u98 98),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4172 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1400 27),(R Z5182 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,Z5846,Z2342,Z2342⟩,⟨Z3100,(R Z7075 u108 108),Z3100,Z3100⟩⟩,⟨⟨Z777,Z4492,Z777,Z777⟩,⟨(R Z1551 u78 78),Z5370,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2471,(R (R Z6196 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3271,(R (R Z7358 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7757 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1019,Z5002,Z1019,Z1019⟩,⟨(R u101 Z1896 101),Z5529,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),(R (R Z6738 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5103 u78 78),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2181,Z5758,Z2181,Z2181⟩,⟨(R u121 Z2938 121),Z6941,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z675,Z4256,Z675,Z675⟩,⟨(R Z1469 u21 21),Z5220,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2378 u78 78),Z5988,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3150 121),(R Z7153 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4564,Z809,Z809⟩,⟨(R u91 Z1590 91),Z5391,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2554,(R (R Z6312 u34 34) u98 98),Z2554,Z2554⟩,⟨(R u120 Z3299 120),Z7438,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3666,(R Z7819 u108 108),(R Z188 u72 72)⟩,⟨(R u85 Z1081 85),Z5023,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1970 37),Z5618,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2783 120),(R (R Z6796 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3883,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1350,(R Z5137 u78 78),Z1350,Z1350⟩,⟨Z2231,Z5782,Z2231,Z2231⟩,⟨(R u57 Z2954 57),(R (R Z6995 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4328,Z691,Z691⟩,⟨Z1504,Z5316,Z1504,Z1504⟩,⟨Z2415,Z6038,Z2415,Z2415⟩,⟨Z3197,Z7196,Z3197,Z3197⟩⟩,⟨⟨Z894,Z4632,Z894,Z894⟩,⟨Z1644,Z5415,Z1644,Z1644⟩,⟨(R Z2593 u98 98),(R (R Z6534 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3341,(R Z7473 u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7550 u108 108),(R u65 Z25 65)⟩,⟨Z930,(R Z4905 u78 78),Z930,Z930⟩,⟨Z1801,Z5458,Z1801,Z1801⟩,⟨Z2657,(R Z6630 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨(R u85 Z1129 85),(R Z5070 u78 78),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5709,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2837 120),Z6886,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z591,(R Z4124 u78 78),Z591,Z591⟩,⟨(R u91 Z1387 91),(R Z5163 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z5818,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7042,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4432,Z760,Z760⟩,⟨Z1530,Z5349,Z1530,Z1530⟩,⟨Z2448,Z6126,Z2448,Z2448⟩,⟨Z3247,Z7301,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R (R Z7738 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4950,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5487,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2686 120),Z6710,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,(R Z5088 u78 78),Z1194,Z1194⟩,⟨Z2140,Z5735,Z2140,Z2140⟩,⟨(R u57 Z2916 57),Z6917,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z640,Z4192,Z640,Z640⟩,⟨(R u91 Z1421 91),(R Z5190 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2350,Z5854,Z2350,Z2350⟩,⟨Z3105,Z7081,Z3105,Z3105⟩⟩,⟨⟨Z783,Z4512,Z783,Z783⟩,⟨(R u27 Z1558 27),Z5376,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2481 104),Z6226,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3280,(R Z7377 u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R (R Z7762 u34 34) u98 98),Z139⟩,⟨Z1031,Z5006,Z1031,Z1031⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5553,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2740 101),Z6765,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5112 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z5762,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,Z4272,Z679,Z679⟩,⟨Z1476,Z5255,Z1476,Z1476⟩,⟨Z2382,(R Z6002 u108 108),Z2382,Z2382⟩,⟨Z3172,Z7161,Z3172,Z3172⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4584,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u91 Z1597 91),Z5397,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u34 34),Z6332,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3303,(R (R Z7448 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3713,Z7836,(R Z192 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5031,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z5673,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2791 120),(R Z6832 u108 108),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3891,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1354,(R Z5143 u78 78),Z1354,Z1354⟩,⟨Z2235,Z5789,Z2235,Z2235⟩,⟨(R u121 Z2974 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z697,Z4348,Z697,Z697⟩,⟨Z1508,Z5321,Z1508,Z1508⟩,⟨Z2426,Z6046,Z2426,Z2426⟩,⟨Z3201,(R (R Z7238 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z906,Z4648,Z906,Z906⟩,⟨(R Z1653 u88 88),Z5428,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2618,(R (R Z6548 u34 34) u98 98),Z2618,Z2618⟩,⟨Z3373,Z7477,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R (R Z7522 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z914,Z4672,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5441,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,(R (R Z6558 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨Z247,Z3742,Z247,Z247⟩,⟨(R u24 Z1107 24),Z5041,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1995 101),Z5679,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,(R (R Z6842 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),(R Z5150 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R u121 Z2979 121),Z7005,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z4380,Z737,Z737⟩,⟨Z1513,Z5331,Z1513,Z1513⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3206,(R (R Z7252 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3460,(R (R Z7691 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z935,(R Z4915 u78 78),Z935,Z935⟩,⟨Z1817,Z5464,Z1817,Z1817⟩,⟨(R Z2670 u56 56),Z6654,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1140,(R Z5075 u78 78),Z1140,Z1140⟩,⟨(R u121 Z2096 121),Z5717,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,Z6895,Z2858,Z2858⟩⟩,⟨⟨Z603,(R Z4144 u78 78),Z603,Z603⟩,⟨(R u91 Z1392 91),(R Z5173 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z5830,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3073,(R Z7061 u108 108),Z3073,Z3073⟩⟩,⟨⟨Z770,Z4452,Z770,Z770⟩,⟨Z1539,Z5356,Z1539,Z1539⟩,⟨(R Z2460 u40 40),Z6148,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3262,Z7347,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R (R Z7750 u34 34) u98 98) u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z995 24),Z4960,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1888 37),Z5494,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2692 120),Z6722,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z459,Z3822,Z459,Z459⟩,⟨(R u24 Z1206 24),(R Z5094 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5746,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z6927,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4224,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1426 91),Z5199,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z5954,Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R (R Z7131 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4532,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1570 27),Z5382,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z6272,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3290 u56 56),Z7390,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z165,Z3647,(R (R Z7767 u34 34) u98 98),Z165⟩,⟨(R Z1040 u88 88),Z5013,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5587,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2771,Z6776,Z2771,Z2771⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1329,(R Z5127 u78 78),Z1329,Z1329⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨(R u57 Z2947 57),(R (R Z6982 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z684,Z4288,Z684,Z684⟩,⟨(R u85 Z1488 85),Z5282,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2403,Z6014,Z2403,Z2403⟩,⟨Z3181,(R (R Z7178 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z859 65),Z4604,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1621 24),Z5403,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2582,(R (R Z6362 u34 34) u98 98),Z2582,Z2582⟩,⟨(R u120 Z3308 120),(R Z7454 u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,(R (R Z7527 u34 34) u98 98),(R u1 Z13 1)⟩,⟨Z922,Z4692,Z922,Z922⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨Z2646,(R (R Z6566 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3747,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u24 Z1111 24),(R Z5057 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1999 101),Z5688,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),(R (R Z6846 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z580,Z4092,Z580,Z580⟩,⟨(R u91 Z1379 91),(R Z5155 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2245,Z5801,Z2245,Z2245⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7022,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4396,Z752,Z752⟩,⟨Z1517,Z5338,Z1517,Z1517⟩,⟨Z2436,Z6084,Z2436,Z2436⟩,⟨Z3210,(R (R Z7256 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7695 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4941,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,Z5473,Z1828,Z1828⟩,⟨Z2677,Z6670,Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3783,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u24 Z1158 24),(R Z5079 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2109 121),Z5723,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6901,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4160 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1396 27),(R Z5178 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z5841,Z2325,Z2325⟩,⟨Z3077,Z7068,Z3077,Z3077⟩⟩,⟨⟨Z774,Z4472,Z774,Z774⟩,⟨Z1548,Z5363,Z1548,Z1548⟩,⟨Z2465,Z6168,Z2465,Z2465⟩,⟨Z3267,(R (R (R Z7355 u34 34) u98 98) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R (R Z7754 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4980,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1892 101),Z5507,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2703 37),Z6730,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5099 u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5753,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z6937,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,Z4248,Z672,Z672⟩,⟨(R u91 Z1430 91),Z5214,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,Z5968,Z2369,Z2369⟩,⟨(R u121 Z3142 121),(R (R Z7135 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4552,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1584 91),Z5388,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z6306,Z2541,Z2541⟩,⟨Z3294,(R (R Z7401 u34 34) u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z182,Z3661,Z7786,Z182⟩,⟨(R u85 Z1072 85),Z5020,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1940 101),Z5608,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2779 u56 56),Z6784,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3879,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1345,(R Z5133 u78 78),Z1345,Z1345⟩,⟨Z2228,Z5776,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z6989,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z688,Z4308,Z688,Z688⟩,⟨Z1501,Z5296,Z1501,Z1501⟩,⟨Z2412,Z6026,Z2412,Z2412⟩,⟨Z3193,Z7188,Z3193,Z3193⟩⟩,⟨⟨(R u65 Z872 65),Z4621,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1635,Z5409,Z1635,Z1635⟩,⟨(R Z2590 u98 98),(R (R Z6494 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3326,(R Z7469 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7532 u108 108),(R u65 Z21 65)⟩,⟨Z927,Z4724,Z927,Z927⟩,⟨Z1788,Z5455,Z1788,Z1788⟩,⟨Z2651,Z6580,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3753,Z300,Z300⟩,⟨(R u85 Z1126 85),(R Z5065 u78 78),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 Z2048 104),Z5705,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u120 Z2833 120),Z6870,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z588,Z4112,Z588,Z588⟩,⟨(R u91 Z1383 91),(R Z5159 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z5814,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7027,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z757,Z4420,Z757,Z757⟩,⟨Z1521,Z5344,Z1521,Z1521⟩,⟨Z2442,Z6092,Z2442,Z2442⟩,⟨Z3232,Z7296,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R (R Z7735 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4945,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1851 104),Z5481,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2682,Z6684,Z2682,Z2682⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u85 Z1189 85),(R Z5085 u78 78),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2129,Z5729,Z2129,Z2129⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z6910 u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4180 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5184 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,Z5850,Z2345,Z2345⟩,⟨(R Z3101 u108 108),Z7076,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z778,Z4496,Z778,Z778⟩,⟨(R Z1552 u78 78),Z5371,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u104 Z2475 104),Z6198,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3274,(R (R Z7359 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7758 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1025,Z5003,Z1025,Z1025⟩,⟨(R u101 Z1898 101),Z5542,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),Z6742,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5106 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2193,Z5759,Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z6942,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,Z4260,Z676,Z676⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨(R Z2379 u78 78),(R (R Z5990 u34 34) u98 98),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3155,(R Z7157 u108 108),Z3155,Z3155⟩⟩,⟨⟨Z810,Z4568,Z810,Z810⟩,⟨(R u91 Z1591 91),Z5392,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2562 u34 34),(R Z6322 u108 108),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3300,(R (R Z7444 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3668,(R Z7822 u108 108),(R Z189 u72 72)⟩,⟨(R u85 Z1083 85),Z5026,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1971 37),Z5632,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,Z6800,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),Z3885,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,(R Z5138 u78 78),Z1351,Z1351⟩,⟨Z2232,Z5786,Z2232,Z2232⟩,⟨(R u57 Z2955 57),(R (R Z6996 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z692,Z4332,Z692,Z692⟩,⟨Z1505,Z5317,Z1505,Z1505⟩,⟨Z2418,Z6040,Z2418,Z2418⟩,⟨Z3198,Z7199,Z3198,Z3198⟩⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨Z1645,Z5416,Z1645,Z1645⟩,⟨Z2594,(R (R Z6536 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3447,Z7554,(R u65 Z26 65)⟩,⟨Z931,(R Z4906 u78 78),Z931,Z931⟩,⟨Z1811,Z5459,Z1811,Z1811⟩,⟨Z2661,(R Z6632 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3757,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),(R Z5071 u78 78),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5710,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 Z2839 120),Z6890,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z592,(R Z4128 u78 78),Z592,Z592⟩,⟨(R u91 Z1388 91),(R Z5164 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z5820,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R (R Z7043 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z761,Z4436,Z761,Z761⟩,⟨Z1531,Z5350,Z1531,Z1531⟩,⟨Z2451,(R (R Z6129 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3257,(R (R Z7310 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R (R Z7739 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4951,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1874 37),Z5488,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2687,Z6715,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1199 u88 88),(R Z5089 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2141 u34 34),Z5736,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 Z2924 57),Z6921,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z656,Z4196,Z656,Z656⟩,⟨(R u91 Z1422 91),(R Z5191 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2351,Z5866,Z2351,Z2351⟩,⟨(R u57 Z3106 57),(R (R Z7085 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4516,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1559 27),Z5377,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2484 u108 108),Z6230,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3283,(R Z7378 u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R (R Z7763 u34 34) u98 98),Z141⟩,⟨Z1035,Z5009,Z1035,Z1035⟩,⟨Z1905,Z5556,Z1905,Z1905⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6768,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5113 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z5763,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),Z6950,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z680,Z4276,Z680,Z680⟩,⟨(R u85 Z1481 85),Z5268,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2388,Z6006,Z2388,Z2388⟩,⟨Z3173,Z7162,Z3173,Z3173⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4588,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1598 91),Z5398,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,Z6334,Z2568,Z2568⟩,⟨(R u120 Z3304 120),(R (R Z7449 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3716,Z7844,(R Z193 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5033,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5674,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2792 120),Z6833,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4052 u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,(R Z5145 u78 78),Z1355,Z1355⟩,⟨Z2236,Z5790,Z2236,Z2236⟩,⟨(R u121 Z2975 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨Z1509,Z5324,Z1509,Z1509⟩,⟨Z2427,Z6048,Z2427,Z2427⟩,⟨Z3202,Z7242,Z3202,Z3202⟩⟩,⟨⟨Z909,Z4652,Z909,Z909⟩,⟨(R Z1654 u88 88),Z5429,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,(R (R Z6550 u34 34) u98 98),Z2626,Z2626⟩,⟨Z3375,Z7478,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R (R (R Z7524 u34 34) u98 98) u108 108),(R u1 Z7 1)⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5442,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,(R (R Z6560 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z261 8),Z3743,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1108 24),Z5054,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1996 101),Z5680,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2817,(R (R Z6843 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z558 91),Z4080,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1372 27),(R Z5151 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u121 Z2980 121),Z7008,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4388,Z739,Z739⟩,⟨Z1514,Z5333,Z1514,Z1514⟩,⟨Z2433,(R Z6074 u108 108),Z2433,Z2433⟩,⟨Z3207,(R (R Z7253 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R Z7692 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z4937,Z936,Z936⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R Z2672 u56 56),Z6656,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u8 Z354 8),Z3775,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1141,(R Z5076 u78 78),Z1141,Z1141⟩,⟨(R u121 Z2100 121),Z5718,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6896,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z605,(R Z4148 u78 78),Z605,Z605⟩,⟨(R u91 Z1393 91),(R Z5175 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z5831,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3074,Z7062,Z3074,Z3074⟩⟩,⟨⟨Z771,Z4460,Z771,Z771⟩,⟨Z1541,Z5360,Z1541,Z1541⟩,⟨(R Z2461 u40 40),Z6154,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3263,Z7349,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R (R (R Z7751 u34 34) u98 98) u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1001 24),Z4963,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1889 101),Z5496,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2693,(R Z6724 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5095 u78 78),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2166 u108 108),Z5750,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2932 121),Z6932,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4228,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1427 91),Z5201,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z5956,Z2358,Z2358⟩,⟨(R u121 Z3136 121),(R (R Z7132 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4536,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1571 27),Z5383,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z6274,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,Z7391,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z175,Z3649,(R (R Z7768 u34 34) u98 98),Z175⟩,⟨(R Z1041 u88 88),Z5014,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5596,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2775 u56 56),Z6778,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1330,(R Z5129 u78 78),Z1330,Z1330⟩,⟨Z2225,Z5772,Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z6983,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z685,Z4292,Z685,Z685⟩,⟨(R u85 Z1493 85),Z5283,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2404,Z6016,Z2404,Z2404⟩,⟨Z3187,(R Z7181 u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4612,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1622,Z5405,Z1622,Z1622⟩,⟨Z2585,Z6380,Z2585,Z2585⟩,⟨Z3309,Z7455,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R (R Z7528 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z924,Z4700,Z924,Z924⟩,⟨Z1773,Z5451,Z1773,Z1773⟩,⟨Z2647,(R (R Z6568 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3749,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1112,(R Z5058 u78 78),Z1112,Z1112⟩,⟨(R u101 Z2000 101),Z5690,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),(R (R Z6847 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z583,Z4096,Z583,Z583⟩,⟨(R u91 Z1380 91),(R Z5156 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2246,Z5802,Z2246,Z2246⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7023,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z753,Z4404,Z753,Z753⟩,⟨Z1518,Z5339,Z1518,Z1518⟩,⟨Z2438,Z6086,Z2438,Z2438⟩,⟨Z3211,(R Z7272 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R Z7696 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z4942,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1838,Z5474,Z1838,Z1838⟩,⟨(R u120 Z2678 120),Z6676,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3784,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u85 Z1186 85),(R Z5081 u78 78),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,Z5724,Z2112,Z2112⟩,⟨(R u120 Z2896 120),Z6902,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4164 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1397 27),(R Z5180 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z5844,Z2329,Z2329⟩,⟨Z3093,(R (R Z7072 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z775,Z4480,Z775,Z775⟩,⟨(R Z1549 u78 78),Z5366,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u104 Z2469 104),Z6192,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3268,(R (R Z7356 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R (R Z7755 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1013,Z4989,Z1013,Z1013⟩,⟨(R u101 Z1894 101),Z5508,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2706 37),Z6732,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5100 u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨(R u121 Z2936 121),(R Z6939 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z673,Z4252,Z673,Z673⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2376,Z5970,Z2376,Z2376⟩,⟨(R u121 Z3143 121),(R (R Z7136 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z796,Z4556,Z796,Z796⟩,⟨(R u91 Z1585 91),Z5389,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2542,Z6308,Z2542,Z2542⟩,⟨(R u120 Z3295 120),(R (R Z7434 u34 34) u98 98),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z183,Z3663,Z7790,Z183⟩,⟨(R u85 Z1077 85),Z5021,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1941 101),Z5616,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2780 120),Z6787,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1347,(R Z5135 u78 78),Z1347,Z1347⟩,⟨Z2229,Z5778,Z2229,Z2229⟩,⟨(R u57 Z2952 57),(R (R Z6992 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨Z1502,Z5310,Z1502,Z1502⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3194,Z7191,Z3194,Z3194⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4624,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1636,Z5410,Z1636,Z1636⟩,⟨(R Z2591 u98 98),(R (R Z6496 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3337,(R Z7471 u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7534,(R u65 Z22 65)⟩,⟨Z928,Z4728,Z928,Z928⟩,⟨Z1799,Z5456,Z1799,Z1799⟩,⟨Z2655,Z6584,Z2655,Z2655⟩⟩,⟨⟨(R u8 Z308 8),Z3754,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1127 85),(R Z5066 u78 78),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5706,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2834 120),Z6874,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z589,Z4116,Z589,Z589⟩,⟨(R u91 Z1384 91),(R Z5160 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z5816,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7030,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4424,Z758,Z758⟩,⟨Z1527,Z5345,Z1527,Z1527⟩,⟨Z2445,Z6096,Z2445,Z2445⟩,⟨Z3233,(R (R Z7297 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R (R Z7736 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4946,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,Z5482,Z1854,Z1854⟩,⟨(R u120 Z2684 120),Z6686,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1190 85),(R Z5086 u78 78),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2130,Z5730,Z2130,Z2130⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6911,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z618,(R Z4184 u78 78),Z618,Z618⟩,⟨(R u27 Z1403 27),(R Z5185 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2347,Z5851,Z2347,Z2347⟩,⟨(R Z3102 u108 108),Z7077,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z780,Z4504,Z780,Z780⟩,⟨Z1553,Z5372,Z1553,Z1553⟩,⟨(R u104 Z2476 104),Z6222,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3276,(R (R Z7360 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7759 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1029,Z5004,Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5550,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z6750,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z489,Z3860,Z489,Z489⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5108 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2209,Z5760,Z2209,Z2209⟩,⟨(R u121 Z2940 121),Z6943,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,Z4264,Z677,Z677⟩,⟨(R Z1473 u21 21),Z5249,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2380 u78 78),(R (R Z5992 u34 34) u98 98),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3158,Z7158,Z3158,Z3158⟩⟩,⟨⟨Z813,Z4572,Z813,Z813⟩,⟨(R u91 Z1592 91),Z5394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2564 u34 34),(R Z6324 u108 108),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u120 Z3301 120),(R (R (R Z7446 u34 34) u98 98) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3670,(R Z7824 u108 108),(R Z190 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5029,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z5661,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,(R (R Z6829 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z541 91),Z3886,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1352,(R Z5139 u78 78),Z1352,Z1352⟩,⟨Z2233,Z5787,Z2233,Z2233⟩,⟨(R u57 Z2956 57),(R (R Z6997 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z694,Z4336,Z694,Z694⟩,⟨Z1506,Z5318,Z1506,Z1506⟩,⟨Z2421,Z6042,Z2421,Z2421⟩,⟨Z3199,(R (R Z7205 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z901,Z4644,Z901,Z901⟩,⟨Z1648,Z5417,Z1648,Z1648⟩,⟨Z2600,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2600,Z2600⟩,⟨Z3359,Z7475,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3449,Z7560,(R u65 Z27 65)⟩,⟨Z932,(R Z4910 u78 78),Z932,Z932⟩,⟨Z1813,Z5461,Z1813,Z1813⟩,⟨Z2662,(R Z6636 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3758,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),(R Z5072 u78 78),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2067 57),Z5714,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2840 120),(R (R Z6891 u34 34) u98 98),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z593,(R Z4132 u78 78),Z593,Z593⟩,⟨(R u91 Z1389 91),(R Z5165 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z5821,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3066,Z7052,Z3066,Z3066⟩⟩,⟨⟨Z764,Z4440,Z764,Z764⟩,⟨Z1533,Z5351,Z1533,Z1533⟩,⟨Z2454,(R (R Z6130 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3258,(R (R Z7343 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R (R Z7740 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4955,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1876 37),Z5491,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2688,Z6716,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1202 24),(R Z5090 u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2150,Z5737,Z2150,Z2150⟩,⟨(R u57 Z2926 57),(R (R Z6922 u34 34) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z4204,Z657,Z657⟩,⟨(R u91 Z1423 91),(R Z5192 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2353,Z5867,Z2353,Z2353⟩,⟨(R u57 Z3111 57),(R (R Z7118 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4520,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1560 27),Z5379,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6252,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3285 u56 56),(R Z7382 u108 108),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3642,(R (R Z7764 u34 34) u98 98),(R u8 Z158 8)⟩,⟨(R Z1036 u88 88),Z5010,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1913 37),Z5559,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6769 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5115 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z5765,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),Z6953,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z681,Z4280,Z681,Z681⟩,⟨(R u85 Z1482 85),Z5276,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2389,Z6008,Z2389,Z2389⟩,⟨Z3174,Z7163,Z3174,Z3174⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4592,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨Z2574,Z6336,Z2574,Z2574⟩,⟨(R u120 Z3305 120),(R (R Z7450 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3718,Z7845,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5036,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5675,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2793 120),Z6835,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4056,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1356,(R Z5146 u78 78),Z1356,Z1356⟩,⟨Z2237,Z5793,Z2237,Z2237⟩,⟨(R u121 Z2976 121),(R Z7002 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,Z4360,Z726,Z726⟩,⟨Z1510,Z5325,Z1510,Z1510⟩,⟨Z2429,Z6060,Z2429,Z2429⟩,⟨Z3203,(R (R Z7248 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z910,Z4656,Z910,Z910⟩,⟨(R Z1656 u88 88),Z5431,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2627,(R (R Z6552 u34 34) u98 98),Z2627,Z2627⟩,⟨Z3376,(R (R Z7512 u34 34) u98 98),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32417 ok32417)
