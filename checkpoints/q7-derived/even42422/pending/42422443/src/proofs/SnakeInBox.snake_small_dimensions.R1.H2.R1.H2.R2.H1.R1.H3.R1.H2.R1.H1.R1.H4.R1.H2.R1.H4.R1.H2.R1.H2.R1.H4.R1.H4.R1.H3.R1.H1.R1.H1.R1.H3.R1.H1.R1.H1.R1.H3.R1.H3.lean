import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 7231817308207136849932) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931085) (lf 8781650085962545086532) (lf 13758931085) (lf 13758931085)) (lf 131407411994799)) (node (node (lf 7379454317793297612932) (lf 131956697333860) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 9445453619753585475598) (lf 101716705222793) (lf 101716705222793)) (lf 14967087323) (lf 8523849851)) (node (node (lf 83418980732527781374738436) (lf 1135039058768003112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320616) (lf 129752305074196) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12987084341976450695200) (lf 141304358969537)) (node (node (lf 18143888236565) (lf 7231790284410349322248) (lf 18143888236565) (lf 18143888236565)) (node (lf 70922862469153) (lf 8781641058972081029152) (lf 70922862469153) (lf 70922862469153)) (lf 136904835916005) (lf 3506479))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 8191147079233580695564) (lf 106113677861009) (lf 106113677861009)) (node (lf 14966972559) (lf 130857722298476) (lf 14966972559) (lf 14966972559)) (lf 132507057856689)) (node (node (lf 918828892453732493) (lf 1080987066072563736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344107682) (lf 8117450176030667472910) (lf 128655344107682) (lf 128655344107682)) (lf 12839366271999406669852) (lf 68727329366109)) (node (node (lf 5838725143) (lf 1080987067951611956) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 8560081968405024210970) (lf 1564839) (lf 1564839)) (lf 15504007331) (lf 3318163)) (node (node (lf 88521223348365) (lf 8117360100739585015816) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 8560172052492199690288) (lf 680003) (lf 680003)) (lf 7449976939) (lf 3522875))) (node (node (node (lf 882786900221427845) (lf 131956428505099) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6778363939) (lf 127552744914956) (lf 6778363939) (lf 6778363939)) (lf 1744981) (lf 137455329886418)) (node (node (lf 97316511015053) (lf 9150593952646429409308) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567662002214) (lf 8560289127390813863950) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 10330428896601853558792) (lf 1144046260975550548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 140747824168986) (lf 12953526425) (lf 12953526425)) (lf 1099008067021611234) (lf 3211535)) (node (node (lf 52228882915343) (lf 120955406614536) (lf 52228882915343) (lf 52228882915343)) (node (lf 15503908999) (lf 1605700) (lf 15503908999) (lf 15503908999)) (lf 68726792478765) (lf 3244363))) (node (node (node (lf 1122313) (lf 837764098355052588) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 6493920524759159963662) (lf 15503515783) (lf 15503515783)) (lf 990909030104334484) (lf 16980549845)) (node (node (lf 10134659219) (lf 8264952085320225423400) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 8191147083631627206676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122610245099679) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 5460866824533992112136) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 107762877497376) (lf 8523341883) (lf 8523341883)) (lf 66527500755045) (lf 3162395)) (node (node (lf 122608365592719) (lf 7231763265011608305676) (lf 122608365592719) (lf 122608365592719)) (node (lf 127556839309448) (lf 130856648556636) (lf 127556839309448) (lf 127556839309448)) (lf 9298240007368016167084) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 10625756967207516225564) (lf 6493974566855176880140) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1062970472097415308) (lf 122060555403356) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9372026984762366017710)) (node (node (lf 122891) (lf 139654084034686) (lf 122891) (lf 122891)) (node (lf 828759099802173576) (lf 8117360104038119899150) (lf 828759099802173576) (lf 828759099802173576)) (lf 14967070931) (lf 17114833147)) (node (node (lf 117110136316053) (lf 8412670155297269645356) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827363070096) (lf 8781641052375011262484) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 141302345474209) (lf 141304224751809)) (node (node (lf 51129237069845) (lf 8559955857719852957704) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744817) (lf 8781650066171335786528) (lf 141300197744817) (lf 141300197744817)) (lf 136904835915945) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 120955675049996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 22549217352) (lf 8707863122861712195676) (lf 22549217352) (lf 22549217352)) (lf 1153054011731837104)) (node (node (lf 9961593097067773902854) (lf 1080956280014962716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7315267629) (lf 8781532962685419290638) (lf 7315267629) (lf 7315267629)) (lf 139103322218715) (lf 141304224768221)) (node (node (lf 14429659287) (lf 1080980471687053376) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 127553684439066) (lf 3825639449) (lf 3825639449)) (lf 59930430971973) (lf 3383707)) (node (node (lf 720662262378037388) (lf 1114120) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910847266882) (lf 127555160834096) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8255299691) (lf 3522881))) (node (node (node (lf 2617319431) (lf 1026904287588679704) (lf 2617319431) (lf 2617319431)) (node (lf 10773132750418941853700) (lf 8191345237617185357836) (lf 10773132750418941853700) (lf 10773132750418941853700)) (lf 64327135043605) (lf 8121131093)) (node (node (lf 88520417976457) (lf 6641602572536254922782) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702671) (lf 8781695092272004923406) (lf 11879702671) (lf 11879702671)) (lf 69825498701911) (lf 14093889002893577273406)) (node (node (lf 84122774184073) (lf 1117024664016584800) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 7231916398394055458848) (lf 16711622809) (lf 16711622809)) (lf 1099008067021611204) (lf 3358995)) (node (node (lf 88521357615255) (lf 130851011411976) (lf 88521357615255) (lf 88521357615255)) (node (lf 126458200129670) (lf 129755526299716) (lf 126458200129670) (lf 126458200129670)) (lf 13429788191944845590572) (lf 3244369))) (node (node (node (lf 9740205152083657170950) (lf 131952939237420) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2751782921) (lf 8707529813608332689422) (lf 2751782921) (lf 2751782921)) (lf 1761367) (lf 16443416757)) (node (node (lf 14161207443) (lf 8265006128515753967656) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879528) (lf 107762072190996) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8265145767599913156766) (lf 70927023841345)) (node (node (lf 85232590957988797898440714) (lf 76974940848136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575611) (lf 8707745996286051516448) (lf 12953575611) (lf 12953575611)) (lf 66527500754985) (lf 3375389)) (node (node (lf 8191210140627843104910) (lf 8559928838321111941132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 876611) (lf 129757942218856) (lf 876611) (lf 876611)) (lf 9298240007367613317292) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 8117288045344570212364) (lf 123705863954589) (lf 123705863954589)) (node (lf 647183) (lf 140752253354076) (lf 647183) (lf 647183)) (lf 9372022478413690945710)) (node (node (lf 1206988890263601156) (lf 1080950782188306456) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8560118009301034123400) (lf 107761669537806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16846119067) (lf 17114816747)) (node (node (lf 7822230218758660702340) (lf 9150611975841031946284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16376070325) (lf 9445804903823055896596) (lf 16376070325) (lf 16376070325)) (lf 140752589668512) (lf 9482770506747171700928)) (node (node (lf 51129505521677) (lf 84671522357256) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 8781713116566119088160) (lf 141300197695649) (lf 141300197695649)) (lf 136904835899561) (lf 3522869))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 107761535320076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6107603027) (lf 8781713149551467921500) (lf 6107603027) (lf 6107603027)) (lf 1007699)) (node (node (lf 113810124972175) (lf 9371720694350722990108) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250925) (lf 127552879132686) (lf 15906250925) (lf 15906250925)) (lf 139103322218709) (lf 141304224653533)) (node (node (lf 14429708439) (lf 9371954901322555981888) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8191237158922709663770) (lf 8120705081) (lf 8120705081)) (lf 7315693637) (lf 3326217)) (node (node (lf 990879889489035404) (lf 129751499767816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 8191345257408394657840) (lf 125908377215173) (lf 125908377215173)) (lf 1941739) (lf 3227973))) (node (node (node (lf 10134560903) (lf 131951999713310) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 8560289126291302236172) (lf 3154452519) (lf 3154452519)) (lf 121510330785989) (lf 8389566517)) (node (node (lf 720655664502898824) (lf 9150359766565317345310) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403519221903) (lf 7231817312605183361044) (lf 131403519221903) (lf 131403519221903)) (lf 69825364418591) (lf 141304358887647)) (node (node (lf 101715094446217) (lf 9372063005305799114848) (lf 101715094446217) (lf 101715094446217)) (node (lf 172631513325594) (lf 8560081971703559094304) (lf 172631513325594) (lf 172631513325594)) (lf 131407277777123) (lf 3227925)) (node (node (lf 88521357582479) (lf 9445723832432693313544) (lf 88521357582479) (lf 88521357582479)) (node (lf 4899512329) (lf 1818718) (lf 4899512329) (lf 4899512329)) (lf 139104127639781) (lf 3391829))) (node (node (node (lf 110511187370117) (lf 131953476108340) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046832169) (lf 8559982882616152113166) (lf 7046832169) (lf 7046832169)) (lf 14967038103) (lf 1693419988130267192)) (node (node (lf 15944596496403) (lf 9371846801737359360040) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318524493969) (lf 107762072190996) (lf 97318524493969) (lf 97318524493969)) (lf 1843297) (lf 70926889590881)) (node (node (lf 120409073885339) (lf 78074452492296) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 122056528871456) (lf 12819325103) (lf 12819325103)) (lf 57731139051561) (lf 3211553)) (node (node (lf 18144022470681) (lf 6493920523659648335884) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794253) (lf 127556503011396) (lf 1794253) (lf 1794253)) (lf 13503516619794991923246) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 8781370831999322030092) (lf 88521223381137) (lf 88521223381137)) (node (lf 1827023) (lf 140752387571806) (lf 1827023) (lf 1827023)) (lf 141303419363561)) (node (node (lf 95118293082253) (lf 1080958478769815576) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774947) (lf 127552879132686) (lf 12550774947) (lf 12550774947)) (lf 68725987057749) (lf 16846119099)) (node (node (lf 1677910035) (lf 1080980470479093806) (lf 1677910035) (lf 1677910035)) (node (lf 1396149973103722518) (lf 7231916395095520575514) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 106993846205060452603936802) (lf 9482761497348356702400)) (node (node (lf 88521223397517) (lf 87970057289736) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119008) (lf 129754184122416) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8855486620552901755048) (lf 3473719))) (node (node (node (lf 13221568645) (lf 16107307019) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 8781532961585907662860) (lf 1368227) (lf 1368227)) (node (lf 14295916691) (lf 9445777922907221852254) (lf 14295916691) (lf 14295916691)) (lf 2007251)) (node (node (lf 927837191354318991) (lf 1080973872201269276) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1433647) (lf 8560280120191559106574) (lf 1433647) (lf 1433647)) (lf 9298167940976811344076) (lf 1153060609606975708)) (node (node (lf 18143619751945) (lf 1080980472223924296) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 122056126218266) (lf 12416622761) (lf 12416622761)) (lf 134706081112293) (lf 3260685)) (node (node (lf 52229017165851) (lf 8191237149027105013768) (lf 52229017165851) (lf 52229017165851)) (node (lf 1026932878649892996) (lf 8560289146082511536176) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1925347) (lf 3490121))) (node (node (node (lf 11208351879) (lf 1008898685172187176) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 8781695091172493295628) (lf 11745435815) (lf 11745435815)) (lf 121510330671253) (lf 16712114405)) (node (node (lf 792721505079361672) (lf 1080987066475216926) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040583343) (lf 87970862596116) (lf 16040583343) (lf 16040583343)) (lf 105785658228184424395685918) (lf 1153061709118554334)) (node (node (lf 828746454143238280) (lf 1117024664419237990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 120957017227296) (lf 4362592303) (lf 4362592303)) (lf 16040911075) (lf 3408153)) (node (node (lf 122608365609119) (lf 8781695088973470040072) (lf 122608365609119) (lf 122608365609119)) (node (lf 15638012101) (lf 2097280) (lf 15638012101) (lf 15638012101)) (lf 132507057627309) (lf 3178845))) (node (node (node (lf 110512261243017) (lf 131954818285640) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 8117288046444081840142) (lf 57727649128457) (lf 57727649128457)) (lf 6241869851) (lf 1153058410180968632)) (node (node (lf 46731190542357) (lf 9298167911833444024360) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390276241) (lf 9445615752638705991700) (lf 97318390276241) (lf 97318390276241)) (lf 6510338081) (lf 141304359002353)) (node (node (lf 981886983952629915) (lf 8559928836122088685576) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 140748226822176) (lf 17114325167) (lf 17114325167)) (lf 108807751456828358694338600) (lf 3227941)) (node (node (lf 53328528793625) (lf 8559955859918876213260) (lf 53328528793625) (lf 53328528793625)) (node (lf 1925339) (lf 8560280149878373056580) (lf 1925339) (lf 1925339)) (lf 140203907735783) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 84671790792716) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906611405) (lf 8781695121958818873412) (lf 15906611405) (lf 15906611405)) (lf 140203773485231)) (node (node (lf 7379454317793767399558) (lf 1117018061578109028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 96766553096206) (lf 128105521225897) (lf 128105521225897)) (lf 14832853203) (lf 8389615675)) (node (node (lf 83418980840616371454885892) (lf 1144046258022760488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855234388183685070992) (lf 130851816718356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 141302345490653) (lf 141304358904033)) (node (node (lf 18143888236557) (lf 81372987424776) (lf 18143888236557) (lf 18143888236557)) (node (lf 11806492703664705568816) (lf 9445723845626832846880) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 128108608659625) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 8560081960708442816524) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040714383) (lf 140753327095916) (lf 16040714383) (lf 16040714383)) (lf 141303419347121)) (node (node (lf 918828892453707908) (lf 1080989265095852056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344124066) (lf 8191237152325639897102) (lf 128655344124066) (lf 128655344124066)) (lf 12839492374438441861148) (lf 14020102025499227619420)) (node (node (lf 10268893331) (lf 1080989266974900276) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 107762474844186) (lf 1564823) (lf 1564823)) (lf 1053968771944571042) (lf 3326211)) (node (node (lf 121506840682645) (lf 8191147077034557440008) (lf 121506840682645) (lf 121506840682645)) (node (lf 811075) (lf 8781532981377116962864) (lf 811075) (lf 811075)) (lf 7315742819) (lf 3350935))) (node (node (node (lf 1105927) (lf 131956428505155) (lf 1105927) (lf 1105927)) (node (lf 3557138473) (lf 129751768203276) (lf 3557138473) (lf 3557138473)) (lf 51132995625029) (lf 2007157)) (node (node (lf 88520417992841) (lf 1080989265364287516) (lf 88520417992841) (lf 88520417992841)) (node (lf 91277957943850287122137102) (lf 8781650056275731136526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9298167940976408625308) (lf 70927023726687)) (node (node (lf 10330428900450345598984) (lf 1080987070233313366) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711688377) (lf 8707854079378573721626) (lf 16711688377) (lf 16711688377)) (lf 1062977070778040516) (lf 3244303)) (node (node (lf 52228882882575) (lf 122054918258696) (lf 52228882882575) (lf 52228882882575)) (node (lf 126458200178888) (lf 120959433146436) (lf 126458200178888) (lf 126458200178888)) (lf 1639378441399517284) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 954857688666898476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 81373390077966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1098999269653364884) (lf 16980549813)) (node (node (lf 10403094675) (lf 1080962877890134056) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8560081965106489327636) (lf 1450033) (lf 1450033)) (lf 140202699612319) (lf 2105473)) (node (node (lf 85231410240267290920763402) (lf 6493884492663606050824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228243487) (lf 8117450185926272122912) (lf 4228243487) (lf 4228243487)) (lf 57731273498697) (lf 3195163)) (node (node (lf 7010483411371519295630) (lf 78074720927756) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 745551) (lf 127558247841886) (lf 745551) (lf 745551)) (lf 8855504637150434525356) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 10625756967207516225560) (lf 87970325725196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1695823) (lf 127558113624156) (lf 1695823) (lf 1695823)) (lf 8855513644349823500462)) (node (node (lf 221195) (lf 6346382606463792283672) (lf 221195) (lf 221195)) (node (lf 1044936280432255142) (lf 8560081961807954444302) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16846151899) (lf 16980599019)) (node (node (lf 6641530511650192507012) (lf 1080981569856520236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8560289130689348747284) (lf 1482805) (lf 1482805)) (lf 140752589668572) (lf 141304224686305)) (node (node (lf 51129237069837) (lf 6493947543058389352456) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744801) (lf 9445732852826087604256) (lf 141300197744801) (lf 141300197744801)) (lf 136905372803301) (lf 3326257))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 8264866511433774596240) (lf 122055186694156) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 22549364814) (lf 8781650099156684619868) (lf 22549364814) (lf 22549364814)) (lf 1153054011731804336)) (node (node (lf 9961593105863866925062) (lf 6420241642551826022428) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416781) (lf 9445615749340171108366) (lf 59926672416781) (lf 59926672416781)) (lf 139103053766869) (lf 139105067180253)) (node (node (lf 10671546515) (lf 1080987068756918336) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 129752707727386) (lf 8120639541) (lf 8120639541)) (lf 7315726437) (lf 3178761)) (node (node (lf 990879889489084564) (lf 120955406614536) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868501719538221060) (lf 129754184122416) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040960235) (lf 3547567))) (node (node (node (lf 1543626759) (lf 131951597060120) (lf 1543626759) (lf 1543626759)) (node (lf 10773348923201055637508) (lf 8560280119092047478796) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 12544200348022960848916) (lf 8121131061)) (node (node (lf 97316510998665) (lf 7822194193255813709854) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040468655) (lf 9445804900524521013262) (lf 16040468655) (lf 16040468655)) (lf 53332690001951) (lf 14093889002892771967038)) (node (node (lf 88520954929289) (lf 1135039062526099552) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405299277976) (lf 96767761055776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1892455) (lf 3391763)) (node (node (lf 88521357615247) (lf 140746616209416) (lf 88521357615247) (lf 88521357615247)) (node (lf 126458200178822) (lf 130855037943876) (lf 126458200178822) (lf 126458200178822)) (lf 1639378441399468076) (lf 3260753))) (node (node (node (lf 9740205152083657170948) (lf 1116987275252531244) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 84671925010446) (lf 26940786663433) (lf 26940786663433)) (lf 188022327492630) (lf 9298276040562678857908)) (node (node (lf 14161240211) (lf 1080969474959999016) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430828) (lf 1212436) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9371954918371161194654) (lf 70927023808609)) (node (node (lf 85232590957989897410068490) (lf 8117197971152999383048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 8781532972581023940640) (lf 12953575599) (lf 12953575599)) (lf 57731273269289) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 8707502790911056789516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876635) (lf 130857453863016) (lf 876635) (lf 876635)) (lf 1957999) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 8191075021639542636556) (lf 88521357598865) (lf 88521357598865)) (node (lf 7449862223) (lf 127558247841886) (lf 7449862223) (lf 7449862223)) (lf 132507192107241)) (node (node (lf 1206988891270258698) (lf 6346436649659320827928) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1044936280432255112) (lf 1163278) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 7822230220957683957892) (lf 1080990365949673516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152768102548) (lf 87971265249306) (lf 134152768102548) (lf 134152768102548)) (lf 140752589652128) (lf 9482770506747171569856)) (node (node (lf 51129237020685) (lf 8191047997842755108872) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197630113) (lf 107763951239216) (lf 141300197630113) (lf 141300197630113)) (lf 132506789159081) (lf 3359031))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 8265006124671490523280) (lf 8117450174931155845132) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5704933395) (lf 9445795936206219739228) (lf 5704933395) (lf 5704933395)) (lf 1666398940121808978)) (node (node (lf 783713206245908614) (lf 8264952078723155656732) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906218125) (lf 129751902421006) (lf 15906218125) (lf 15906218125)) (lf 139103322218701) (lf 139104664527069)) (node (node (lf 14429642887) (lf 1117024661869101120) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 8560172040397571784730) (lf 3825541145) (lf 3825541145)) (lf 130307766132963) (lf 3178765)) (node (node (lf 1302559) (lf 130851011411976) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 8560280138883256778800) (lf 125908377182341) (lf 125908377182341)) (lf 16040943843) (lf 3260741))) (node (node (node (lf 11208302727) (lf 774711504548495400) (lf 11208302727) (lf 11208302727)) (node (lf 6912548903) (lf 8707863078881247084556) (lf 6912548903) (lf 6912548903)) (lf 121510330785941) (lf 7852564565)) (node (node (lf 792713258540826760) (lf 1080962877219045406) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11745419407) (lf 8559982885914686996500) (lf 11745419407) (lf 11745419407)) (lf 105785658228184424664186958) (lf 141304358887615)) (node (node (lf 101715631349897) (lf 9372081019704308629600) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325083) (lf 8707655924293503942688) (lf 12819325083) (lf 12819325083)) (lf 15638257891) (lf 3277077)) (node (node (lf 122606352326807) (lf 8560289124092278980616) (lf 122606352326807) (lf 122606352326807)) (node (lf 57729259970569) (lf 1900648) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639725) (lf 3490133))) (node (node (node (lf 110512261111941) (lf 1008911879311720512) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541129) (lf 87970459942926) (lf 3825541129) (lf 3825541129)) (lf 122060220809366) (lf 141303956283625)) (node (node (lf 46730922074131) (lf 1080980470076440616) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783057) (lf 8117450179329202356244) (lf 106114751783057) (lf 106114751783057)) (lf 6510338141) (lf 70926889590849)) (node (node (lf 120409073901723) (lf 7231763262812585050120) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 127554087092256) (lf 12819325087) (lf 12819325087)) (lf 66527500509225) (lf 3277089)) (node (node (lf 35736342749213) (lf 81373255860236) (lf 35736342749213) (lf 35736342749213)) (node (lf 1925325) (lf 129755526299716) (lf 1925325) (lf 1925325)) (lf 13503584176538449985582) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 96766418878476) (lf 106113677893785) (lf 106113677893785)) (node (lf 1958095) (lf 129757942218856) (lf 1958095) (lf 1958095)) (lf 132507192074417)) (node (node (lf 774704907479523460) (lf 1080966175351324696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791331) (lf 129751902421006) (lf 12550791331) (lf 12550791331)) (lf 53332555767837) (lf 2072701)) (node (node (lf 2080579607) (lf 1080987067548958766) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 96767358402586) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 3162371)) (node (node (lf 121506840682651) (lf 8560009900915381501960) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231053472) (lf 107763951239216) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9150666052579047833768) (lf 3522871))) (node (node (node (lf 10000375941) (lf 16107307075) (lf 10000375941) (lf 10000375941)) (node (lf 1859747) (lf 9445615748240659480588) (lf 1859747) (lf 1859747)) (node (lf 14698602707) (lf 8781713150650979549278) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 927837191354310790) (lf 1080980469271134236) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637904994319) (lf 8707854072781503954958) (lf 34637904994319) (lf 34637904994319)) (lf 8265136760400524181660) (lf 1153060609606910172)) (node (node (lf 84626873552489231146975240) (lf 1080989268317077576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 127553684439066) (lf 12416622745) (lf 12416622745)) (lf 130307766132933) (lf 3293453)) (node (node (lf 52229017165839) (lf 8560172030501967134728) (lf 52229017165839) (lf 52229017165839)) (node (lf 1026937276696404100) (lf 8707863098672456384560) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2056427) (lf 3539273))) (node (node (node (lf 1171591) (lf 1026913083681701928) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 9445777877827245113356) (lf 15503532199) (lf 15503532199)) (lf 134705007206549) (lf 16712114389)) (node (node (lf 1204243) (lf 1080989265498505246) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 87970862596116) (lf 16040452239) (lf 16040452239)) (lf 123710025195679) (lf 1153061709118554302)) (node (node (lf 828750302635262088) (lf 1135043461646352504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362592287) (lf 127554087092256) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 3424537)) (node (node (lf 122606218076303) (lf 5903597691702104670220) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490495625) (lf 122060555403356) (lf 13490495625) (lf 13490495625)) (lf 139104127590605) (lf 3195229))) (node (node (node (lf 6198790635083801870468) (lf 131955623592020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 8191075022739054264334) (lf 97318121824393) (lf 97318121824393)) (lf 6376087579) (lf 140754200461496)) (node (node (lf 46732801155093) (lf 1080989266169593896) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 120956211920916) (lf 106114751766673) (lf 106114751766673)) (lf 8657838173) (lf 141304359002337)) (node (node (lf 981886983818403986) (lf 8781289765007005958152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 8191345248612301635616) (lf 17114325151) (lf 17114325151)) (lf 13282196222757367775272) (lf 3309861)) (node (node (lf 53330676293663) (lf 8781316788803793485836) (lf 53330676293663) (lf 53330676293663)) (node (lf 128657491869900) (lf 8707854102468317904964) (lf 128657491869900) (lf 128657491869900)) (lf 132507192058031) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 10625612834976808796184) (lf 8559982881516640485388) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 14832738445) (lf 9445777908613570691140) (lf 14832738445) (lf 14832738445)) (lf 140203773452463)) (node (node (lf 7379454317793767399556) (lf 136355549151352) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 7231916388498450808846) (lf 128104984289417) (lf 128104984289417)) (lf 16846135515) (lf 8523833435)) (node (node (lf 83418980840616371656237060) (lf 1080962878158569516) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320592) (lf 8560280123490093989908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123710025212065) (lf 141304358904001)) (node (node (lf 51129505521691) (lf 8117233999950018412552) (lf 51129505521691) (lf 51129505521691)) (node (lf 11806492703664705568800) (lf 8560289137286418513952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905372803303) (lf 3211569))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 123708011454617) (lf 107761535320076) (lf 123708011454617) (lf 123708011454617)) (node (lf 184724396556360) (lf 140753461313646) (lf 184724396556360) (lf 184724396556360)) (lf 141303419314353)) (node (node (lf 1171471) (lf 1144046256949018648) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 8560172033800502018062) (lf 1417261) (lf 1417261)) (lf 12839492372788973043740) (lf 14020088513050675347548)) (node (node (lf 10671562903) (lf 1144046258828066868) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 1261594) (lf 1368215) (lf 1368215)) (lf 1876069) (lf 3514795)) (node (node (lf 121506840682637) (lf 8560081958509419560968) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 120958090969136) (lf 1613893) (lf 1613893)) (lf 8255283307) (lf 3375425))) (node (node (node (lf 1006706695) (lf 702645114417414168) (lf 1006706695) (lf 1006706695)) (node (lf 6778363945) (lf 130851279847436) (lf 6778363945) (lf 6778363945)) (lf 64327672045637) (lf 8389599349)) (node (node (lf 97316511015049) (lf 1144046257217454108) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702695) (lf 9445732842930482954254) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 70927023595583)) (node (node (lf 10330428900450345582600) (lf 1080989269927690336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416524441) (lf 9445723842328297963546) (lf 12416524441) (lf 12416524441)) (lf 1099005867797004484) (lf 3293455)) (node (node (lf 52231030431759) (lf 127552476479496) (lf 52231030431759) (lf 52231030431759)) (node (lf 117661570236550) (lf 122058944790596) (lf 117661570236550) (lf 117661570236550)) (lf 1639370194860933164) (lf 3178833))) (node (node (node (lf 9740205143286557491204) (lf 1026915282704957484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1384489) (lf 8191020979543525720078) (lf 1384489) (lf 1384489)) (lf 1098995421161226388) (lf 16443547861)) (node (node (lf 14161191059) (lf 1080966176425066536) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 8707655917696434176020) (lf 35737416622121) (lf 35737416622121)) (lf 140202699579551) (lf 70927023841401)) (node (node (lf 85232590831888008332066826) (lf 76974940848136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341871) (lf 8191237162221244547104) (lf 8523341871) (lf 8523341871)) (lf 57731273498665) (lf 3277083)) (node (node (lf 8191075032088930599054) (lf 8117206980551277395980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 876623) (lf 129757271130206) (lf 876623) (lf 876623)) (lf 9298240007368015970476) (lf 3211615)))) (node (node (node (node (lf 548871) (lf 3342703) (lf 548871) (lf 548871)) (node (lf 88521357631633) (lf 7231844329804901122060) (lf 88521357631633) (lf 88521357631633)) (node (lf 778319) (lf 129757136912476) (lf 778319) (lf 778319)) (lf 9372026984762365821102)) (node (node (lf 1155085) (lf 1080949682676662296) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 8707655914397899292686) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14967070875) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 1080987067414741036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387172460663054356) (lf 8707863083279293595668) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 123709958095008) (lf 141304224686273)) (node (node (lf 18143888187405) (lf 84671522357256) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8707908125872637149216) (lf 106115288670369) (lf 106115288670369)) (lf 132506789388457) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 127552744914956) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 22549364808) (lf 9445732885811436437596) (lf 22549364808) (lf 22549364808)) (lf 1153054011597586608)) (node (node (lf 9961593105864873598986) (lf 7084324429206577840156) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7315234829) (lf 120955809267726) (lf 7315234829) (lf 7315234829)) (lf 121510733455517) (lf 141304224719085)) (node (node (lf 14429642899) (lf 9150593972437638709312) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 107762474844186) (lf 4362543145) (lf 4362543145)) (lf 7047258181) (lf 3211529)) (node (node (lf 990879889489084556) (lf 122054918258696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 130853695766576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726115) (lf 3178821))) (node (node (node (lf 2617368583) (lf 131951865495580) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599102148612) (lf 8707854071681992327180) (lf 10773348927599102148612) (lf 10773348927599102148612)) (lf 12544308438262509879316) (lf 8389566565)) (node (node (lf 97317584773261) (lf 8412490003615593103390) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015240155279) (lf 6493947549655459119124) (lf 105015240155279) (lf 105015240155279)) (lf 69825498701855) (lf 141304358985951)) (node (node (lf 88520954912905) (lf 1144046261780856928) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 8117360113933724549152) (lf 1531963) (lf 1531963)) (lf 1612345848116297766) (lf 3178773)) (node (node (lf 105014166282395) (lf 8191345235418162102280) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 140750642741316) (lf 1646665) (lf 1646665)) (lf 139104396091627) (lf 3293521))) (node (node (node (lf 110511187370119) (lf 900818891184865332) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825606697) (lf 7231817309306648477710) (lf 3825606697) (lf 3825606697)) (lf 14967038163) (lf 2039929)) (node (node (lf 945840594210685075) (lf 8265042157312772997160) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1369129474381430824) (lf 120956211920916) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9371954918371161129118) (lf 70927023808577)) (node (node (lf 102815008792731) (lf 8781280757807751200776) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 9445615759235775758368) (lf 12953575583) (lf 12953575583)) (lf 66527500738633) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 8781289767206029213708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12175328519692063621130) (lf 120959433146436) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 69826438324271) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 8560009903114404757516) (lf 106113677910161) (lf 106113677910161)) (node (lf 6375989263) (lf 129757271130206) (lf 6375989263) (lf 6375989263)) (lf 141303419363565)) (node (node (lf 9887652997285959254020) (lf 1080956279746527256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745468579) (lf 120955809267726) (lf 11745468579) (lf 11745468579)) (lf 1810525) (lf 17114816699)) (node (node (lf 7822230220957885309060) (lf 1117024660526923820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16376045716) (lf 87971265249306) (lf 16376045716) (lf 16376045716)) (lf 6913040483) (lf 9482770506746634698944)) (node (node (lf 10478164982626875818004) (lf 8707556831907562078216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 869299194036617376) (lf 1441840) (lf 869299194036617376) (lf 869299194036617376)) (lf 136904835670185) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 8191237151226128269324) (lf 1335331) (lf 1335331)) (node (lf 14430150867) (lf 9445804943405474496604) (lf 14430150867) (lf 14430150867)) (lf 2056437)) (node (node (lf 927828394321764486) (lf 1080962877084827676) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304007577741) (lf 130851414065166) (lf 130304007577741) (lf 130304007577741)) (lf 139103322218653) (lf 9445872513900345131228)) (node (node (lf 7895918115861830975622) (lf 1135039060378615872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9445615755937240875034) (lf 8120639513) (lf 8120639513)) (lf 128108474425541) (lf 3195149)) (node (node (lf 18144022454287) (lf 107761266884616) (lf 18144022454287) (lf 18144022454287)) (node (lf 1026937276964864197) (lf 8707854091473201627184) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16846282987) (lf 3293509))) (node (node (node (lf 1122439) (lf 900812294115098664) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 8781650055176219508748) (lf 6912598055) (lf 6912598055)) (lf 117112149942421) (lf 7852564533)) (node (node (lf 792721505079378060) (lf 8265006123018195828766) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16040452263) (lf 8707556838504631844884) (lf 16040452263) (lf 16040452263)) (lf 105784551419033653416149022) (lf 141304358756543)) (node (node (lf 720660063086346376) (lf 1080990369707769956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16845856923) (lf 107762877497376) (lf 16845856923) (lf 16845856923)) (lf 16040927463) (lf 3326229)) (node (node (lf 105014166282383) (lf 8781650052977196253192) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028745) (lf 1933420) (lf 7047028745) (lf 7047028745)) (lf 132507057823917) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 1026926277821235264) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766601) (lf 7231844330904412749838) (lf 7046766601) (lf 7046766601)) (lf 1794139) (lf 141303956185273)) (node (node (lf 46731190509587) (lf 1080987067146305576) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849681) (lf 8191237155624174780436) (lf 132503030849681) (lf 132503030849681)) (lf 53332690051105) (lf 70926620958785)) (node (node (lf 837756402579759250) (lf 78074452492296) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 129753110380576) (lf 17114325179) (lf 17114325179)) (lf 13282196222757368004648) (lf 3326241)) (node (node (lf 53328528793629) (lf 7231790286609372577804) (lf 53328528793629) (lf 53328528793629)) (node (lf 1794255) (lf 130855037943876) (lf 1794255) (lf 1794255)) (lf 13503584176538181550126) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 7231916387398939181068) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695887) (lf 130857453863016) (lf 1695887) (lf 1695887)) (lf 141303419363505)) (node (node (lf 918820095555379332) (lf 1080969473886257176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128654538801314) (lf 130851414065166) (lf 128654538801314) (lf 128654538801314)) (lf 68725718556701) (lf 68727732019293)) (node (node (lf 5838675991) (lf 1080966177230372916) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 8117360110635189665818) (lf 1515687) (lf 1515687)) (lf 15369789603) (lf 3195139)) (node (node (lf 86322065875085) (lf 7231916385199915925512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 8117450194722365145136) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9150666052578913616040) (lf 3359035))) (node (node (node (lf 13221601413) (lf 774706001822973982) (lf 13221601413) (lf 13221601413)) (node (lf 3020234787) (lf 120955675049996) (lf 3020234787) (lf 3020234787)) (node (lf 14430134419) (lf 9445804944504986124382) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 79724190736521) (lf 8412724189696705167388) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 8781641049076476379150) (lf 61027123601455) (lf 61027123601455)) (lf 9298167940976811344028) (lf 1139548161054703836)) (node (node (lf 10330320810210796666888) (lf 1080990367828721736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622837) (lf 129752707727386) (lf 16711622837) (lf 16711622837)) (lf 134705812644037) (lf 3326221)) (node (node (lf 17044242358287) (lf 8781532959386884407304) (lf 17044242358287) (lf 17044242358287)) (node (lf 1026937276964839556) (lf 8781650074967428808752) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941613) (lf 3162443))) (node (node (node (lf 1237127) (lf 131952670801960) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 8781713105571002810380) (lf 15503515811) (lf 15503515811)) (lf 134704470204565) (lf 16712114357)) (node (node (lf 1812111379) (lf 1144046257351671838) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 7231916391796985692180) (lf 131403384938639) (lf 131403384938639)) (lf 123710025162911) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 1144050660901109880) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 129753110380576) (lf 8523358271) (lf 8523358271)) (lf 1071984270166999206) (lf 3490073)) (node (node (lf 122608365592731) (lf 6493893502061884063756) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638012041) (lf 127558113624156) (lf 15638012041) (lf 15638012041)) (lf 139104127590573) (lf 3244381))) (node (node (node (lf 7379382255801213173892) (lf 1026943870007279712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 8560009904213916385294) (lf 128104984289447) (lf 128104984289447)) (lf 6107586587) (lf 136905574121656)) (node (node (lf 46732801187861) (lf 1080990365681238056) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751733905) (lf 122055723565076) (lf 106114751733905) (lf 106114751733905)) (lf 6510321697) (lf 141304359002305)) (node (node (lf 981886983952621714) (lf 6493920521460625080328) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581121) (lf 8560280130087163756576) (lf 1581121) (lf 1581121)) (lf 13282196222757233557544) (lf 3359023)) (node (node (lf 35736342732825) (lf 6493947545257412608012) (lf 35736342732825) (lf 35736342732825)) (node (lf 14832738501) (lf 9445723865418042146884) (lf 14832738501) (lf 14832738501)) (lf 140203907735759) (lf 3195245))))) (node (node (node (node (node (lf 90119) (lf 3211631) (lf 90119) (lf 90119)) (node (lf 10625756950164884652056) (lf 9445426597056309575692) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15906480269) (lf 9445804930211334963268) (lf 15906480269) (lf 15906480269)) (lf 9372026984762366017742)) (node (node (lf 106507) (lf 138554572406908) (lf 106507) (lf 106507)) (node (lf 128105521160329) (lf 96766553096206) (lf 128105521160329) (lf 128105521160329)) (lf 14832853147) (lf 8523833403)) (node (node (lf 117108525703317) (lf 1080973873275011116) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 8707854076080038838292) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 141302345490593) (lf 141304358772929)) (node (node (lf 15944730714125) (lf 8191020976244990836744) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 8707863089876363362336) (lf 106115691323553) (lf 106115691323553)) (lf 132506789404841) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 1146892) (lf 123708011454609) (lf 123708011454609)) (node (lf 184724396556360) (lf 8560289170271767347292) (lf 184724396556360) (lf 184724396556360)) (lf 1085498367919587504)) (node (node (lf 25840603750407) (lf 8264898035527627112476) (lf 25840603750407) (lf 25840603750407)) (node (lf 3288702989) (lf 8707745986390446866446) (lf 3288702989) (lf 3288702989)) (lf 12839492374438441811996) (lf 141304224768237)) (node (node (lf 10268893319) (lf 1080973874214535226) (lf 10268893319) (lf 10268893319)) (node (lf 104465954029718) (lf 120956614574106) (lf 104465954029718) (lf 104465954029718)) (lf 59930162520133) (lf 3547567)) (node (node (lf 121506572181645) (lf 107761266884616) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 122057602613296) (lf 55531042054213) (lf 55531042054213)) (lf 7449960547) (lf 3440961))) (node (node (node (lf 1543577607) (lf 774702708455473176) (lf 1543577607) (lf 1543577607)) (node (lf 6778429481) (lf 140746884644876) (lf 6778429481) (lf 6778429481)) (lf 51132995510293) (lf 8121131109)) (node (node (lf 97317584773263) (lf 1080956280149180446) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819243183) (lf 8707908115977032499214) (lf 12819243183) (lf 12819243183)) (lf 53332690034719) (lf 14093889002893577404478)) (node (node (lf 88520954929301) (lf 1080990369439334496) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622825) (lf 8560289133987883630618) (lf 16711622825) (lf 16711622825)) (lf 1099008066820260036) (lf 3326223)) (node (node (lf 86441664369572614550798358) (lf 129751499767816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 126457663258758) (lf 127556503011396) (lf 126457663258758) (lf 126457663258758)) (lf 1639378441399517228) (lf 3211601))) (node (node (node (lf 9740205152082650513412) (lf 1035922481959714860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288670247) (lf 8559955861018387841038) (lf 3288670247) (lf 3288670247)) (lf 1098999269653250196) (lf 16443547829)) (node (node (lf 10403111059) (lf 7379562412976084877352) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 8781442893991406600212) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9371954918371161194702) (lf 70927023841377)) (node (node (lf 85232590957989897477251082) (lf 7231754255613330292744) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341855) (lf 8560172043696106668064) (lf 8523341855) (lf 8523341855)) (lf 66527500755017) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 8190993956846249820172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 647179) (lf 130856782774366) (lf 647179) (lf 647179)) (lf 9298226494919463764140) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 87970325725196) (lf 106113677910173) (lf 106113677910173)) (node (lf 909391) (lf 130856648556636) (lf 909391) (lf 909391)) (lf 9372026984762097385646)) (node (node (lf 1206980094170578948) (lf 6346391613663047041048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1044936279962468488) (lf 8781442890692871716878) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14698569883) (lf 16980598971)) (node (node (lf 7822230220957885309074) (lf 1080989266438029356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12349513876) (lf 9445732846229017837588) (lf 12349513876) (lf 12349513876)) (lf 1153045214564941984) (lf 9482770506747171700960)) (node (node (lf 51129505521685) (lf 7231817306008113594376) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695665) (lf 9445777888822361391136) (lf 141300197695665) (lf 141300197695665)) (lf 136904835899593) (lf 3506485))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 8265006124671624773776) (lf 129751768203276) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5839167571) (lf 8781695135152958406748) (lf 5839167571) (lf 5839167571)) (lf 958547)) (node (node (lf 96217938927759) (lf 1080958479038251036) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686285) (lf 122055320911886) (lf 11879686285) (lf 11879686285)) (lf 139103053766813) (lf 141304224719069)) (node (node (lf 10671546503) (lf 9298167925027583557696) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 8117450182627737239578) (lf 4362543129) (lf 4362543129)) (lf 64328745918533) (lf 3227913)) (node (node (lf 990878240020267148) (lf 127552476479496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 140749300564016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846266603) (lf 3195205))) (node (node (node (lf 9597689991) (lf 774706006990356510) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927599370584068) (lf 8781641047976964751372) (lf 10773348927599370584068) (lf 10773348927599370584068)) (lf 12544308438262509764628) (lf 8389566549)) (node (node (lf 97317584773257) (lf 1080958479172468766) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458762415) (lf 84672327663636) (lf 131404458762415) (lf 131404458762415)) (lf 69825364451359) (lf 141304358985919)) (node (node (lf 101715631349909) (lf 9298276029010826690656) (lf 101715631349909) (lf 101715631349909)) (node (lf 172631513350203) (lf 8191147090228696973344) (lf 172631513350203) (lf 172631513350203)) (lf 1612349146718330918) (lf 3195157)) (node (node (lf 122606352326811) (lf 8560280116893024223240) (lf 122606352326811) (lf 122606352326811)) (node (lf 7047028805) (lf 1802332) (lf 7047028805) (lf 7047028805)) (lf 132507057873069) (lf 3342673))) (node (node (node (lf 110510650499205) (lf 1008905282241953844) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288670217) (lf 84671925010446) (lf 3288670217) (lf 3288670217)) (lf 122609976631447) (lf 1693423836756607032)) (node (node (lf 1220629) (lf 1080973873006575656) (lf 1220629) (lf 1220629)) (node (lf 1369129474381414440) (lf 127553281785876) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9371954918370892693662) (lf 70927023611969)) (node (node (lf 120407194837147) (lf 6493893499862860808200) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 120957017227296) (lf 17114341567) (lf 17114341567)) (lf 66527500738601) (lf 3178785)) (node (node (lf 1318945) (lf 9445372553860781031436) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 122058944790596) (lf 1695949) (lf 1695949)) (lf 13503584176538450182222) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 8707583855704349605900) (lf 123705863954577) (lf 123705863954577)) (node (lf 7449731087) (lf 130856782774366) (lf 7449731087) (lf 7449731087)) (lf 132507192107185)) (node (node (lf 95117487743109) (lf 8412490000317058220056) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016813) (lf 122055320911886) (lf 15772016813) (lf 15772016813)) (lf 68725987057755) (lf 16846250171)) (node (node (lf 1237015) (lf 1144046258291195948) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 96767358402586) (lf 466967) (lf 466967)) (lf 7181492323) (lf 9482770504547611443392)) (node (node (lf 88521223397525) (lf 87970057289736) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119024) (lf 127555160834096) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9150666052579048063144) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 811043) (lf 8560172032700990390284) (lf 811043) (lf 811043)) (node (lf 14698586323) (lf 8781695136252470034526) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 927837190414786694) (lf 8265006121918684200988) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 129754184654988) (lf 140747018862606) (lf 129754184654988) (lf 129754184654988)) (lf 139103053717661) (lf 1153060609606975724)) (node (node (lf 1253401) (lf 1144046259633373248) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 120956614574106) (lf 12953526453) (lf 12953526453)) (lf 130307497681093) (lf 3244301)) (node (node (lf 34636831121435) (lf 8117450172732132589576) (lf 34636831121435) (lf 34636831121435)) (node (lf 954875284611965060) (lf 8781641067768174051376) (lf 954875284611965060) (lf 954875284611965060)) (lf 1958123) (lf 3342661))) (node (node (node (lf 10134610055) (lf 954855489643642920) (lf 10134610055) (lf 10134610055)) (node (lf 11342766243) (lf 8707908114877520871436) (lf 11342766243) (lf 11342766243)) (lf 134705007206597) (lf 16980582645)) (node (node (lf 792721505079378056) (lf 1080973872335487006) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12819226767) (lf 8781343814799604269076) (lf 12819226767) (lf 12819226767)) (lf 105785658228184424664121374) (lf 140203773386943)) (node (node (lf 828750302635278484) (lf 1117024664285020260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 137451705688218) (lf 1310752) (lf 137451705688218) (lf 137451705688218)) (lf 15638257831) (lf 3375385)) (node (node (lf 122606352326799) (lf 9445732839631948070920) (lf 122606352326799) (lf 122606352326799)) (node (lf 1477237857281671176) (lf 1949806) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 139104396091597) (lf 3490135))) (node (node (node (lf 110512261177481) (lf 131954281414720) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061833) (lf 87970459942926) (lf 31339370061833) (lf 31339370061833)) (lf 6376104027) (lf 140754200461544)) (node (node (lf 29139004497941) (lf 9150593959243499175976) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 8560172037099036901396) (lf 106114751766697) (lf 106114751766697)) (lf 8657838175) (lf 141304359002361)) (node (node (lf 981871590655615122) (lf 8190993954647226564616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 130852622024736) (lf 12819226783) (lf 12819226783)) (lf 13282128667113555558440) (lf 3195173)) (node (node (lf 35736342749209) (lf 81373255860236) (lf 35736342749209) (lf 35736342749209)) (node (lf 1925327) (lf 140750642741316) (lf 1925327) (lf 1925327)) (lf 140203907735787) (lf 3539303)))) (node (node (node (node (lf 89070240841860) (lf 3506553) (lf 89070240841860) (lf 89070240841860)) (node (lf 123705863938193) (lf 96766418878476) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040845519) (lf 140753058660456) (lf 16040845519) (lf 16040845519)) (lf 141303419347177)) (node (node (lf 918828891648401540) (lf 1080973871932833816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344124076) (lf 107761669537806) (lf 128655344124076) (lf 128655344124076)) (lf 12839492374438441861204) (lf 70926889492573)) (node (node (lf 2080563219) (lf 1080973873811882036) (lf 2080563219) (lf 2080563219)) (node (lf 1515671) (lf 8191147086930162090010) (lf 1515671) (lf 1515671)) (lf 15772475619) (lf 3252619)) (node (node (lf 121506572230797) (lf 96766150443016) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 8191237171017337569328) (lf 565315) (lf 565315)) (lf 1925227) (lf 3391803))) (node (node (node (lf 13221666949) (lf 131952670171176) (lf 13221666949) (lf 13221666949)) (node (lf 6778331171) (lf 122055186694156) (lf 6778331171) (lf 6778331171)) (lf 981902380739747986) (lf 1859795)) (node (node (lf 88520417992845) (lf 1080987066340999196) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060943) (lf 9445723835731228196878) (lf 61026184060943) (lf 61026184060943)) (lf 9298167940976811278492) (lf 1153060609204256988)) (node (node (lf 10330428900450345598996) (lf 1117024662405972040) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526441) (lf 130852219371546) (lf 12953526441) (lf 12953526441)) (lf 134706081079493) (lf 3162383)) (node (node (lf 34636696870927) (lf 9445615746041636225032) (lf 34636696870927) (lf 34636696870927)) (node (lf 15503909065) (lf 8781695110963702595632) (lf 15503909065) (lf 15503909065)) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 1368199) (lf 810742500590780460) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 5682263785514463297550) (lf 15503581351) (lf 15503581351)) (lf 1098999269653364932) (lf 16980549861)) (node (node (lf 10109185061857406386195) (lf 8264925063722461151272) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 131404458745999) (lf 96766955749396) (lf 131404458745999) (lf 131404458745999)) (lf 140202699612375) (lf 1153061708313116862)) (node (node (lf 17044376608787) (lf 1144052859924365436) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228341791) (lf 130852622024736) (lf 4228341791) (lf 4228341791)) (lf 1908841) (lf 3522841)) (node (node (lf 122606218043535) (lf 78074720927756) (lf 122606218043535) (lf 122606218043535)) (node (lf 128106595131529) (lf 129757136912476) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007368016167116) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 131956428898400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 8707583856803861233678) (lf 128104447402121) (lf 128104447402121)) (lf 8255135771) (lf 140754200363192)) (node (node (lf 83417800140907063963435012) (lf 1117024660258488360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030800529) (lf 127553281785876) (lf 132503030800529) (lf 132503030800529)) (lf 8657838113) (lf 141304358969569)) (node (node (lf 1286173) (lf 81372987424776) (lf 1286173) (lf 1286173)) (node (lf 70922862583857) (lf 8707854082677108604960) (lf 70922862583857) (lf 70922862583857)) (lf 132506789404901) (lf 3440943)) (node (node (lf 53328528777241) (lf 84671790792716) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906480325) (lf 8560289157077627813956) (lf 15906480325) (lf 15906480325)) (lf 140203907735727) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p27469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e46b34d9f8ce61c62505cb13141627fc0c28a2896272c4c0c18191164d2c4e5ac818b162536763968735904a1cd26cdc38117b12f365e1869f17991f7e3ef88090f65366634986dc9b2f0adc4344d2f804234ba6cac4471605364e18d8158852f0a5c1fd4d9185ae0c9a6c7c04f1b1b00dc03d47898fd20ae43c482ea9b170dcc1ab4d8985b631326c3c27905dd36162dd86409b0716dc14f478b8f461e2a6c0c4350c81204640886329aff00ec0ce80e3022535ae16d85b71ad51db63f6876c9afb35d43204d7b805a14a438f4d77824a33d26abc7db0f8d34ee0d5809c99ab076c69d47fd8ffa20943e348178e2a355c306474f87fa35da397c8250e9d01ae40b872f00d301ac0008068990f321c2948cd49aef35dc25c4d79867e0a2a6bbc45708a235b23a8c8170ea135d62dc83fa9ae716ec2dc86408ec31d84411876e9ae3013c05e80b69adf0b6c6a547758f461dd26b6c3fb0b6716d42d986409ad70a8c00d80ba9ad3344c19386750e3133061758209057206cc05d47d199821f426b3c23b0545347e2838d1e9acb1b5c2764d638da218326b0c6570d79357e33086409abb12046a44cd98332336404e4d5b86820e521cbc33f072d33661f8817687cf0f9c1f18cd89ab3053403e4d57857235561be82ea9aa7006c69e473d8f461cf23b9c8090ee535461a68d4f8b6e0adc14f47db904a1f6a6a6c26f00cd352e2db860c9a9316dc1fd4d47890213b26a2c0b90176013c06c4d4389021b4428184ec9a83013c05e80b49a7f013c06180b49a7b16dc1514d3b81c612340bb4d39880a02fc0d2809c9a6f00840484d359a061f32699c3e51a2134c61f983ef0aaa186c30547f9804e14b413a87f9075934be04787330e6a208c41287610e5a059400480669a5b031c695c2d1016d34a601080669a4f060c67b80dd19a51d9640487649a4b183430e82b69a4713f46074d2189fa2d8268fc6d109d9347601c80809a3701541ed83c69a3309c4647482f905e0e1268bc26f05d1344668880909a2b00fc0864d1387160e441934d1198aa171a687cc0909fa2dc2686c40d1a1710445574d098aaa0f641e34d078e3217fc3894d0585b602da681c7e90f1134063e787e1084e0f8c2504ccf805a333a67fc01519fb101c051425798a20c9c1e383c904ae106400f843d08e533ee1438151010133e601f83fd08b20eda63dc40318f533de0438029031a023a67ac07f00fa0d140ab4cf383a207541934cf189fa10b2400c7e9100113be20080a289d713bc1fa84ea99df04b42394cbd86ea32f239fc0650e7e208c3954ced9412062c5a64ceb863e0c6c0f64ce98f5e1f1a673c02d19cb0244671c42719c31cf43d187ce99bf205c3974cdd904a1ff258ec191163920be3d28831105d336e23d81c102c9336606e816499af333404847af904a1eba66acca30759334e0b28cd198b21cca667c08f0756333639e87a30f6d332e3f188230f89332607d830c8f3b20c43ce4ad183162b42663c5330c810486090842f08d5331607b8cbf997e0c3258bc5910cf1206e31e86b88f230de430547278e4e1e4240cc6890db11e4e18c86710f2620c440c47a78f4e207440d4aed8cbe1ae2392c725103d2b3e58b8187143507a607b8ad883c70dec0f141e583ca0c8c0f4480f840e1cd441287708d6b18ec35a47a9959e062c576475b8e4e1ea20a1c75b02851fce40787f29987197419e8678997f32fc09f4cc190561d623eac7d50ead32fe3ac878d90561e3265ec6950db91ca639487930631319609f831918ca1d5a3adc75b103a1e9a3aec6570cf11c96392875c99771a0c1a747d590621f5265cc6890db532de0d182328ea720243a94465886a119235fc48702ed1aee35f86350d7532d60948cb3886a11ca2a4c6591935150e33086bc8a430974290855c873b18d431e846282b7150c31b854882ab056c18f815487370e7418d839a99631ac438c84b9195f0d1c32d867c92b724cc4ad86e912b932b60e78cab81c605da654c1a5194f00f404e4ca5834200ec04e438f871e0e2419347f98f6a15dc390c7210ff1328e3ff87b1902e1ec2148c33f052232861908396993f101401d81a70139312e1a1867e8eff00f462542c385860c643bf881d0f2d327601e8401013d17de1a3867e88cf17dc1fd843b09be1a4c23983230db91186230863908cd0a4e31a863d08bd0a36146831d0525326e1a3867c99330d2433f4c97869219f264ac25f1927146c2ae4c918cb219da647c02b054e0244646c2e90e6a20943c24c8b816a02dc03f807d02620ddc1a28c5099130b2c305471f81221cdc38f87b10759321e29485c4990b128c641c739190320243ef4c7f873e14c401983ac98fb009413a806698f716c41fd4c798b560fea63bc23b0c8131d615985e28ef71fa43bd4c73857e02aa638c2b30bc931be24683fa8ef300ac3bc8091810e0242055c089015531b616480b698d70a1403f4c6980fe01f4633c34505153196418879298c715541e34c618272081a62fc73318bb208c39f4c5b82960c9a62cc8230ec1315e3b188250e81315640087e90e751de61258737102e1de2629c52b0b89314612d8326989f0dd434a8356989b108c05d4c4b88020ee2624c345025231040ac841900aa01e41e34c4792b231162b288fe9887096c2ae4c41825211ca13ec28304fa0c9a61fc05d0795) (q (ReplayFast.packedGroup 6 0x3a9e2038ea69d5300d4064809c9d4f0acc0514ea5880e033415a80a09bcf33346f34ea38ea61ce2750c55707913a7e15380909d3b08ec291467b8cba19ea412c1c110493a6e1ff853b19dd0216067808490db0b1414e4855812221b412188549d3310540e080ac9d2f042c334810c84f71a3c6c5425784ae09ea74ac1d7084234fa749c0c31d23013c682c4231a093a3e28484be9d1b0ce41884e8b88d2152c1e54d2d884634b2744c02d054e14b40488e87999a0eb2742c5af1d0716b43204e818216043433483109cff03740c388049cfb188c73dc6b10bc939e640586410b5e0fea73bc525075939d61ff83fa9ce7157431f84729ccf0f4c7334e718562178a6e5c5ab0836184c6e5467b867a19ea08ac5ab1b45043e08a8015021d39be153826f1cdb34dc6ce8d289cd716c4158829c9cd3002c3bc4e67804209d463b8dc31a5139960e580ba9cc70ffc29b853f0762202c26085d107f5398624786409cbf100c2ef8e5d8d66202c1fd4e1f830e387a72dcd9d011d39660c98447106138be2d882b11c5d395e203803501923956159809e9ca7108c6a04e518e6a02526fec0391bf9393e140807a9c9b1ab43204e4b880620a635885de8daf14b41d642578c2e106c2d580cf00aa0ffc01c83db1bfa0edc03f83c502a6052c65a82570dae0b3c306427b819e01541ff803907b637f467783b700fe053429b853b04f615744144e49888e0eaa723c3390cd20c4a6afc3ff07b214ec1fd83c7078a0ed42ef8553086a1a346af4e4583660df41184e438e321c5c720c6890dc138fe05b820d017538f61ba86950dc1331e29c8cc69c771fcc18c4057816a015c1934e398b56185c2f14dff882e37fa71bc5ab0c26178a71acdc3075538ce23b84a098b7054c62d434d88e204d20b1c73d011d029e04382b9053e0a741a68235014e1ccc04740a798b21c6c053816298ef14b41e983ac905320a41e4437186e20d5a0b8c171091e124463b82a09c630ffc29f85e70cc20ef2717c3ff0c4214ec2f14e2d879a0f1a6fec3db00aa01f2409c61910261b446fe4e2b8da2139a714c0dd03120592713c6991b1538961938e23825604bc00f4e2198ba02a270fc0dd02c9387634f85ca9c3703341578e17002e026a70cc01900f9385e15782dc9c2b15541e14e138f5a11e43ca4c6f883e31ba708c2b90155383e1db8e0d8cca1502705c69f0b8d382665a83c49c0f370c1d64e0586760c42701cdb300f5329e2008ca69c030abc64e47a38d921e8c41a4dff808a31ca6fec3f90c0d37ee0c580929bf30e4c06782309bef065c6554df5819e0a141834df3883a016c15c80ba9be311543204def8726187418348378f4220da6f6c1930052025268fc1971a3d37ae00b829c9bd312344094de7888e0eba6f2c6590b02146c2a04de382960a026f0c7e90be1377e01c805507b601fa6eccc5908f237640b24ddd888212826edcc5908f205a46ecc00f0f29375e31987a1069d36ee1c38dba9bab00840474d8d829a36326e9c3fd007e11641de4dd187b233e26e7c5b71b9b106c6e5c5550c15372623d88249b8f01140544db9828e053c1934d7b88360f126b7c0c705a2108c05c4d65808a02aa6a1c3f70539349e20e805b0175347e071810c9a13024400080aa99f707044028cdb801202a2669c5a1057e17ca667c05b0f790a0613d8281064d32c620e805b0169322e1fe8cee9893108c6b54c45880632c22fec04f1915119e2fe84669063021c667482b8116349a3fcc3d30ff120a621a8c488e3f00b438f48258052334a411c39f1af520761cf8db8902b00dc67d4813883e347a408c41f1ac920160458cda87570e7c1d543af873e0eba1d4c39f07510eb61cf83ac82d7022c0b541638116058a0b4c08b02d1059e04581668fe31584622416581160592056c089015902a604480a8811f021c0474093810e024a04ac08701291fb62118d6e8f7b106c68447ab883e350a3d0c7ab0f411d7e3d5875e8f4720743de474b903a1d2a391c7a30e451d9e3d187668eab1e8c3aa47478f461d1a3ccc8250f31004641280108eef20943bb47d78fda1f5a3e9c7ed0fa51ee63f687b88fc720ac408471d90561c723e1c82b10511e7e415879e81bf20c406f477d90621df228cc8230a311e5641187948e37208c38d47c1904620123dfc8230fc518ce40a86328f7b204c31945198fe214621f6c7c107d91e663df83ec8f2f1f0c1f647958f7a0fb218cc79906311d2e3cb83188e931e5418c40df8e92037a38ec74b01bd004638e80108e471c8c008471b8e360042677c03907712c5e21e8cee8b230d1c58b4059884601622a4c5910a91202622084ba8fcf20243f34cd3810e061c06e8cd30129371600e829902f5370e3d7872c9b47106c1fd480b890a368a3f4c7e91015370629a853d0c8136fe36185f29a57108c6954dbd857217c26d8c14d1b6136ee1c68db29b7300b415685310e3d36de34782a09b6701446d94db58a9616626d6c0c91b5936ce02983269b6336c40864ca987fa03346544db1803201ea6d7cca30b8936b620281a51b5700d404e47318f461cc26d4c3fd1951369e0cd86be810b0a14041c0830026021235bc65f0d6d0b762db82cb0539016602c82dd016d369619c810a9b47120c3204da1989e35ba143c287064d1e6e18c87ab0f35358638a8d610e2d1d8e41287629acf) (ReplayFast.packedGroup 6 0x18547b682b31f660b5403743519202231c45488e311ca1a0c32881610d4a0d443ce882680df18541f883f90bbe12f4232806f124f14cc405406f81a60c441fa806e88cb120c2428ee280df01542a2851b064e0f1c1e5806f025a042c2324705805a335c1d541338e1a08b41c5839107f20fd449381330c321c1430882d51f8212f2629c3e518a52eee0128b0d808a019a546c3f907e2028c00b82a094d32c345348e990e821d143b18d031cfe0bac5724a69951a3eec5344b0d97762c347ddcfbb05d53eb6405823b1f593f0e11d880a9c5b10440558429008638b27e0c3f907ea202c1938e9d02b60ec47dfc05d078d3eee3c287351e3504ce116892704560fe41fa860b05aa04cc7dd471f873e1c7a7decadd030e3eda7ddc22d07ea3ee661f8d129f6f2e7c7da8a848267121c2428f7f0726120c24083f9162e11cc099880b04760a8400f8097056d249e386822d090e12147bf83911f663ec42aa867c91af154433e48b9924e22e40b088d69f6b3a64402cc5710093ece6b3880a9f6318142fd870e8e1b08b41fc83f50d5e1bf438686071f5f15644054fad856e0a827d5cab3182a2c044128b3c8adb15b447f857112ad15b62b9856d11f53ea6477893b0ade24fa7d3c485090e0fc41fa82db1ade35ac7138d4f1a7a005c69c4d6b845a3dfc6b54fa58b42103c3ca4fa3885a17141e68525077513660d9846909b13e8615585c69f3f336c0b24f9d832606fc641cc8309413e6e23b840d0f31130e39b87350f621f1c1d58427088213c425ec4bd07e2130a76ec1811db93e66097812500f93e5e0168f469dd300d47744f958d86135a7c9c48d039e13a27c8c03907b617f2714c4791c51393e2118d3e8b4b1f7c25245a399c210aa222c0cf1c9d06fe0148193011d06f6013839f08f2022c3e387c50f921ebc3cc8c5d19be0eac2d185a501520194033844508861f8c0de81bf066609443a44f8f83161d36016808e87cf04e40c080dd02021d3462e8c5907cd3ba62038ee89f1b108c6b845e98b2a326a2f0c5e107e617a23f7c5fb0ebf097c2ae468d8ebe1fba345c68b0d1a0fea16fc2df03aa02e2062cf8d018a031c4cc4f8d9696030c4cf4f8b87ba01546314f8987fa0fea657c549195e0eea7c3c7170e2a195c64d4f85805614ac7914f83873e0f4438f4f818c9619c27bfc36906ad3df602d841d016d1c9634086c68c93192409f87250cdd3dee331868f06ae0c6c188438586ba0e127bcc35b0709362e07d813e82db05b46c54f77881a3dd62128ccb09a51e9e1ad83318de60cc433787a707093dce1f287c908513dc620884291edf3cdc0554f6d8b5617927b5c481083e0fea7b4c02b1ecf0ab40484f658c2e108c3054f63881e10a27b0c52b0ef13d7e27984249adf0b242db84231a5a35bc1fd801b03963d767138d3c9eb71b0c4a64f5983223ca47974f5787f2178a7aac19b1ea7121c25d4f518076069c0514f4f8d3605fc2514eab80463aaa7a6c19d19553d2e7a48ce11e5d3d260108f478322023a7a2cf2d084d3d0e243817a9c57107c7154e219c421caa656c19719593a0e2f485e30d163a0a7a0c42103ae02d279fc6b10a1212fc1fc85de9e7b1f1c21345ad8b5e16b422b84510c813cee40085c49e7338843e24f3589fa06d42088f35084d3cde3a387ce9e6b1f1462e8dc69e670ad471c4f31836a02a2797c4fd084d3cb639887ce8e3b004438e87489cb7008472d4f2b8d6212e2794cce1011d3c9e66e85c49e4b171440087cd08513c8e2e28c5598aa0242790cce101213c7e23c87989e3b075c6b74f1b8052024278cc2e9015a1e0e62e87829e2f147428d801f07920f1c20c8b169e2b140c25f4f13883232d2788c557064d3c3e20c83c6990f0e7c6434de18b5618323cbcde10f2d3c361d687b50f6e1dec398824b0016019a785c68f06ad3bfe1548efe9cab101c72a4eff8b423bfc76b4f0781823c1a784c26506053c1e15782c9013e02dc1f9801b05393c163d783ac9e07146c3204ee189163b82780c48b09123b8a77fc8010f2d3bf63cd88209df700cc29883ae9df3156c3084ef7879a020a74dc3df1d353bd66a083771ae13bce26a8469078935b620d8d6c9de30afc05645fd883a01541e385fd07893b6601a8ed898e7105c6394eef90023b5a3a9c7b30f6e1d4c3988ec19d820402776c4bf0976198434586409d830024032469581ba3b021bac69506ea1b6a724c0311c913bae21081db1a813ba60658ee7856a027a772c491091e3b8e29b853f0c8119b6336834a9dc316ec1fd4edf817a17f21f3c04507cd3b7601180451d561cb4395876318ba0f9a6bbcd7700f93b6e15780a29db3032c157809e9daf14c47664ed587b633e2769c4030bc53b460f08d449d9f14943bc4ecd8b421712636c04f18d90a1e13f82868677120463d431386760c4a765ce8701293b2618580fe9b230b4c6c841df83be07841934e3389ea38ca636c0c518d93b1e00481009d8b1cb439a8dd488df11bc21f4ec381ca1e86236843e8c671e843194ec1837211ec0b24e5b831a396c7554ebf883a31ea742ce8507f51d863b082069d7b05241934ebb80be0c9a75cc4151d710f9e0da83e701513ae60dd80a89d6f16c415886210bc53ad60548c5f011d3ace20186b308b61302758c5ab18dd3abe02280649d5b3a1c0474eab82720192631c41b18c5))) (q (q (ReplayFast.packedGroup 6 0x4bc46548b990a6029c171820f06a20fd41f883f9090e121403781a50b2e12bc24184811a9e0d5c0b681190646034c339847300aa0f1409783db1195214e107806f034a290c05382e3041e0d441fa83f107f2121c242806f034606942cb84af095a05fc24088b911a20adc15488531a9e0a7408c80170cb20ef2429c2d505b228b41ab82a1002e0ef432c8d071f6208741c8886710d60a2c2b4885291730b8c0f786e30c3219cc38c8701043a0e4418788b891a328c44f18a41147e280c1e78411111e1f14214466b8f8a10aa053c20f06a20fd41f883f9090e01bc0d181a50b2e12bc256848108ea029c3358673107a0e4c165861d0e2a313c14f8d3d054a005c1de88cb034a289a465c1a3090e120423a8fab1193068c0bf84870902024c39d87330e6a200462c87c7119210445e98429079e2cb45f78e7f15e123265588c5308520f3c54f488f98b2317420a8cfa907b2a1c50f8135174e2b7c4128b1a904f1cd43e384288cd7029c1078351090e121403781a3034a12bc256866b118e04646a78d0707220c3a053c48707ea0fc41fc848500de068c0d28597095e0d4432c88c7041e04646a782b914363ec438084ad02fe07bc37180a70052023c39a87c70e6631747168a828233313c7bf8712814f121c24083f914c22b8456689f10cb2199c0e08ae5056e0ab4001802b111e20f44138119014d231e1c9861d0e31083e1a8806f095e12b40f786e30c2a04cc33386590e32087410788b990e2212c43d8851110a0ca407d811b0c9122d61e78ab0914714a41e783ac913718547b6416d82da3dfc118482791922344465888f066a1fe607d86488e03083c0b68d071a9d0d461fa83f107f2121c03781a50b2e1c047d982cb1f861fe415082a5095e068c0d2817f05720d444ef848713fe12045158fb501ba27ca1a8c1330572226c2418485090e12044138ee306a1209e413841101261ccc62e80ab008614943ce83cd118d209e2928483090a121c240880b1dc614cc1a888271515226e09982b91136249c2928483090a3b8c4518aa50f3a0f341e8897900aa231a451c0930e76340c45a489b8266226c45184150a4a0ae42418485090e024c39d87331a06317405580431172231c1e6879d124e3b8c59948c787ea3ebc1e348b9857222d2451c52509061214243848110163b8c2998b31104e2d1a44dc1330572000c44d80290572000c24080950e761ccc6818c5d057210446b288a3116b09c417448a3935a227e7c58be29137149424184850902202c771853315ea2c2c413c3cf0f39000e74c8fb50e82000c72847f980de1c047d982cb07f206947d6479d805a3ab2392c48114d11c06243848500de12bc62783571efe1c54389831b0c3219f22cbc2db1c7e35bc00d829d1a7a368430a82b680df121424383f500de0b6c7d38d6b0d6204cc71387c31f65116e2ac83ca85330e7c3fc4135855a04be1538b9880ef0aa4517406f80de121c240845b026a01dc1b982990257388c0f64077826a116c037812b0d5e01dc25e412b890e12042cb81ed025e04ac7d98295003d01de037845b026a12ac380848709020fd432d80768e03121c24083f1042a0e2c1c9809d03da04bc095801f052a0adc7d987c3026504d6037848709020fe41fa8e2705420a7c11d82d903da04c440586af097a196c09a445b890e01bc1fc801708b6389c150445b802e01bc243845b05963d72341c53114ad116e380845b00de120424380170e4a07b409883f10d063cfc15b47018f3a01bc2408487002e1c940f6813107ea025c1198e270dfa1c0409a8d3c88b701bc2408487002e1c940f6813107ea116c3e1c6af0cca12f23cec06f0902121c00b872503da04c41fa86830f3a1abc22d479d87f20fd43038481090e33ac25e870f0cb6235c405472586ee0dcc69e470d8d021c94352c6a30f8620ca341c01700de121c24083f51c4e34f416c85fb187e07b222dc45b1015165e1bb8fb28adb1044056445b8ab230fa09acfb1187d01de38987190da617e40f68131187d01be38684bd00de116c22b80770c322bac25e844117a612045e083cf02690efe5518289882210a209ac1350f621f24686842882c333a4214413580620eaa03bc70d097a01bc33281330cd2196c22b845b045a121c2428f7f07260e2c1c8870f00ee181469e8d4f003a006c11c8dad064e0a2409a8555077e15b434181611152091c45a416182c222e448f889f01ee2b4a0b0c5970d4a24740b088d28d4b03dc448889b02c3058459246839186228c491893b01ee165a2b6c56d1f51165e4c483d115ed01de38684bd00de199432d8457045a0e4c1c5839107f20fd430582d5064e01dc6d682890b2e0f847df40778e1a12f40378665026619a432d845708b608b41c9807686a32b7458c80dd1f7901de1fc83f50c160ae425e8441045a121c2428f7f0456120415b82a100360f1c1e680d31f1601dc1a88b990d061e721a8c2b7097a11042438351104e1a0e352868286a308b424384851efe12545f4827106a1209e15488ae8f3b2e64413839f10621e74511482796323edc06e8adc8f3b14a446146a58d4a24544898561121d1a961548acf15ba20744f84683856e2fa434186a505522e5a352c89901ee2412341cae313f22bdc155870482670fe41f886150bbd01be386822d090e12147bf839307160e4411583f10266) (ReplayFast.packedGroup 6 0x21ae3fe85c490cf009c1e883aa90c700b41d5486187be33ba27ac4770f7e317427a8eb90376010c779485f808a0914694485388060fe42e684c08b871a6c2e1484f8556024241ec3e5055a1712404c17f101120961558d328fc304c423941638946058c3f0443f891a11b4075843e8fff198423147f9817e1e4e0eb8cb08c5f12042818f2a889f320c049444b881e2c0a18bc44f0c5e112a0a2c3291b1504f60a2831702791e1e01084ac8e7f017c750465d80ba3aea19ec65d067a0c42392c401076d1be60cf8f528ccf223c39944e789021064273439785fa0e5a25ec3d1008a1044399873718ba337c05580a900ce199c08d836304a20ccc63244af807a0ef2256c04508223d1403243c39e6e10aa1d9c0490e510e6612388b286a3023c20885a2868b338c047420f841e2fca173c7c7085909ae2b7826b0f250b660c1874c85ab016c20e83c4852b106c70a420f87a2271a0acc3410731054e1e284190a21053e1e88426828f0ff41de413385f60e6a097c411084d04660e08dc6822f0ff41da40a7880a06940504097812e14b42988ac6812f2a9c2958aa480ef3c3c2394071808a3884033406d825e01da035c6af1b3d010602086af00e201ac3588485090e0fe415b8fc300d901c624383f907ea0b2c30e8fb300df313c306406d8df20a72035c0410d5e01bc0358147029e0d447d7872480d736b40378485090e01ac1ab83231b2501ae02086af1f5e1204243806f00821abc7d982db05b2029c2578a8d052a0ae403886b1054a36b434d806b09060fe41fa880b1d3a14940ad86190c0e1bf41178097024603b41a8801f068a010c2cd83cd00da3dc44ba40a7824a07b2036c2db026e048c0768351003e0d14021859b079a01b45e485cb10021f34107406d804e381c333404187e2010405384ad00de01b4110809d0026120465a83f500e2121c2428119002e34f47d883ca80db01bc03880a7090e121408c8481196a0fd438c87131a0e17e469e801b0795010603680a700e2231c035806f090a121c08c873f0716045c09986651f663f0c16a82e706a2048c6dc8040822f01bc03888c7090e121408c873f07ea12040538cb51a9e0b547d88fb880db1204037807106821c6430c815300d60f841fa848318821c4c2fc83c280d701ac03683b300e212ac22b8485090e0fe44058e9d1f62045a036c06b08b2115c255806d00e201bc25e8d07072205647e18122897b01ac22b807109561214243811782323eca035c06b014f12f40d287f880d701b40378483090e0fc434d86b1095e1abc05381171c3600f469c80a3077a0edc15285250a820f3411d851b024601ac392c48707f20fd47d98c4f0c21048e0938123003d01ae16c82d51b720ae409b80ed003e010c39287ff17d209c4174878700d6271a3ffc5cb10061e2c174826f04e23dc44bc47259732172c39287ff19be009403247259ee225ba08bc6af014e1ac4242848707f20fc41fa8725022e0ef2053c3f9014e202a392c6af0d62121424383f907ea005c37c8fb3053a313c69246f985960b6415b83570541045e2a0823b0a361be4303860b189e045a37cc61d0df20adc30882a105b20d5a036c06f0906121c1f88dad029a052c01c80ed0e4a0ef41db806d07be007c11d87f90d621abc2a047f980e201bc2428487097a231c08c821b0e7f1c6468386151a9d1c96243848300de05340a580ed0072054c03884850956115c39287131efe01bc1738fb28e4b1b4c7e18db3003d1c060d18459007e044a337cce9084d199e1e8802700c9190e01680908b2f1044055458f88220efe022873f01550d4616a82d9064d0a3e13888fa814f14d4053407180e201bc1a4867d0906120462083f5051e163c2c083c2851f0fe4053880a82671ac409940a78aa23a72038c06f0692121c24083f907e20fd4357865b0ce6196425e813302fe068c0d2859700e20a3c23a883d11a2029c097c2ab025d0b9e16a82d918b50a3e03786af0cb612f410d82190ce60d241fc83f5059618746f787150c16096c3698c5b051d029e7d580a715e22cb454f882517dd083e1df816d881a10a2053c0930e6e1ec4399802d1146029c59d4071890a121c1fc83f1076a0ef400b807102b20c8c1ab8d3d022f0a8416582b6814f304c4478ab080df0d441fa83f107f2121c242806f034a165c25784830902083c05382e310a6199c15581171a9e0d5c0b681190646034c339847300aa0f141ed88c8822f1c940378487090a0b641ab817f10a6029c33382ab01261cec68182e3041e0d4432183f507e20fe40d28597095e0adc08b86731195045e16a82b905c61b8c3808d071f620df410e8d1310ce0b9c4278861108e21ac08b825306660d7c77e866e8e4b01bc243848505b20d5c15c817f10a6029c33382ab01261cec68182e3041e0d440d284af095a0fe41f882b70542005c1de86591aaa341a333c853014e0b8c107835107ea0fc41fc8487090a01bc0d181a50b2e12bc25688b905720b641ab87f9056e04bc1508017077a199c32c8d0706fa08743928863108e217c07d8ad48ff301bc45c82d905aa0ae442980a705c6083c1a881a3034a12bc256817f03de1b8c5e4874d0e76340c46986190ce61c646b4837d043a0e4408b82b7025e0c3c431884710d60b9c42f83330ff1234e03783f507e20fe424381a50b2e029c171820f10a6)) (q (ReplayFast.packedGroup 6 0x154c1e289f90a3211b44e48999081e3bec795844110021f3461f842b138213c427f84050902272c7709003097114664fc89c91332270c48e8fff0f8d112629882a90b8910c67fe841d079a35bc50f8237883a35bc521841d1ade016c1e385570a960f144fc839f200213142388a0f148a103c2d08efb0a623cac3fd88010f821f342f885ef08560ae415e84ff1a8a076c0f08a03064e022c40a879513ee10c434284490d9220cc3f182370a31400620e8d6f200228fa801c6af0c814006800841d1ade3cac40087cd123a283a800c41d1ade27e45224fff99ba3caa7fec41d079a0f441e789c5148235be02780bd006a35046b78d709ff70e04177486b90d624727dec4051f7931de2d58c769ff304e40344ff788f2062c2514ff587e20fe42f248538806178442985e6999b2d640c98ad8812b025466683aa93af103c2068c2a871b13cc27d89d685070e3414183089fe705346c74f099e1239227f8c02d1e433c842144e718b6239c25c5c4f309f62e2a73cc4031cf13f261f78fc89fdf103c2124fed8c46108416885ab1ac53eee7dd883681ff04e4755800901fd3fae2d882c9053d3fa625184a707c60e9c2134fe789f213fc6164fe5879e10a27f1c1b30d82135a176c2b905d939862488e609fc3013c7efc0c31ab10dc615083710539247627c891c9fbb1cd47ea4fdb881e30fa7eccce908593f5e1f883f90bcd3f563e3891e9fa713e420685a29fa3168c0474fcf8842075c05c4fcd884202ea0bec0e302f93f2e31a863b0a89015e679805698ef155463b4fb18e361caa7d3c7c10f8936fe2098dbe98db10746364f8599d23aea7c0c52d1f613d9634d85e09e7f0f947d34de3819e378a566c19715993b7e01a8ede82e30fe40b84ddb8116376a6ecc08b1bb134262088d08828707dc0a147a788063cfa324c3350c91191632287a69ea30ab47c24813883e204a6aac5071aa90f9e01183e6808314240204c7785a23d921a6c02518ed017602e834c9cb30e7c72c45198746146204ec0bf013914562b2851488b7106c22d432b86563e0216fc42305bd37a60e78de89b5f36bc1d64e9d880a3d42392c03d0e4912be20084ae8b7316e474e45918cb216427e4c3f70bc93f1e1d68fc599d20a227e0cfbb08513ef62438da29f7733a41d64fb988320cea7dbc487033612fa7d9c38105d50b861b582e09f630f3c1d68faf99d23d8a7d6c5b10bc93eae23b84d49f5316842f84fa788ee13cc2f6891f1997332c26b4f998e6a3de63e38c3e9ebf3a5c22f4f5d82c20eaa68fc03701c635640a68197019e0204085833905151e4601b814d1a3d0dce3c8860682f70f1401b80e3090e1afc0bd801f02620dcc563825d102a0c9a7abc51b0b06310a6f3c02d1bce06fa7a9c4fb0855202643188090e9920c61cf883089df00f42774f4587b633ba795c2a91dad378e795807d1bc601fa795c05300a2316c14080829ab300dc6ac4f0f857e323a784cccd1bd93c1e61f8ce11a5131ae01c83df18d53bf620c83fa9de705dc1fa80b49da70ae46b24ec59b3a01a2760c4a907f53aee2068f5e9d5b16c47694837881a20da750c4031c713a7e0228eb890470aac4114e058cc6381234ac1810d291d5627e83d1004e111c09c818f1a021cc43aa8ec09ca3067466a4e2d8cb619da713c2b91e1132262db861b191132b62468cac9c4716c414e44f5882a13d2710c03907b60eda70dc27507aa009454146f9880a1be20b9c1731c4d362e1378a82906f13e421346c788223cba307c3610d0e0d3c41b86c68c13183c1fb860882eb038c0ba46558252055a189c65506190426334810906250cde1b08d8a8287046c19781431ef10c4619b86630621385632b86769c0f0de436f4def8d021b22222c1d303b211126f5cf371d310cc632283309b4300840228ec500cd367e67080929b2714943ce4d8b8d0e1334364474b809601343a54d779aee29dc0dc8aae9aef07040da8b7099b313ec52343ed8f620fb204ec1cb0332336404e801907de02d26b7c37700fa01fc7cc8d7702a209641934d6b833e07926abc25f05c1355636a81d909d917de64c85f70105350e3a387ea9a5306440494d2589e213b2686c2e9065a0baa683c19f0145164e03e859300f533ee0158e9e94d31044022827907aa29a2671c26f054e0bba641cc4f09d50ece02383b298c337fc15f87828233105408c47838f060ba2629c5b31ed530fe27e842a97d3063c6304be39e5a10b25ccc6a90c812e5e21a811095ef0b6c3134af584ca323a4d6c05b0f9a26b43f483eb0bdd2b9602a807e95c311a41e54ad585a203047be4ad39aae128a45cc2af11712b3e7108064959b038c6fb848f0d7e3a5c22f810c958f006c29083c6954f01541e34a8d836604dc27882309507104402284291e5a019a534c4291e5a34a2161c3590585298615f8c8d012528be202819f1b5528ae07381c902ed27e602d8c6293e3168c0df49ad883a1f343e287e90f7e135c26981b308d202ec1e582b90a9617d2108c21f042232c2491c0bb042e02da48fc4f3123b10342154913881e103460048e387e23d5a46bc0390775145612985150a99234e211805b0ab20f1a468c40f0855232e2d584031ed636641fd48c9906a1b22463c3cf02c2228a45cc0c1059222e404f8013002e350c05b48b985920fbc1f98deb1e0d22ce23c818502c9) (ReplayFast.packedGroup 6 0x29e0b380a717552cf60c3808e914714b43ce40a782ce029c0168531055a3e0c4cf881d079e2ea47c58bad0a5f1684791452799c2375223ec1831e510bb62078f20857b2c5c5cb847282f309bc7628cfa82cf029c01683a502ce05e415e83cd07a20bb429382ab109e11f439d880100b6107479589c9182e34fc7ef81b303962c0c6e48b3e8a4f0f34107805b083a3a5469f8fdf054e30540d981cb1602372459e42ed87a20f342af8e9305d90af60bc8167014e149c15382bc8a4f3dcc01682a71e4210347c58c1500b6271c101851984de0ae4647447d805a213c39a8733010e0e7c2108e9503ae2724693840f1f4a0ae423a8d24857b00b4790840f17ad05e60b380a7057a0f441e78179138a030c28c8f7c857b3dcc7448c1a82cf0af40538bd502ce00b4427873b100211f439b87b105563bec1d3847f9d9a2f5a23ec3cd13f10af60538bd5005a213c39a87c71ec62f5c0538167011a016c7c58bb082cf029c016808d074a2ef4155884f0e761ccc39b87351002340c3f48c590f621f1c4518f73079a0f444e28b73009e247420e83c71826152c5f38b3b03060af460e844907d60b6c69381b31aa2059a15ec02d109e1cd43e3891d0e761fa440087330556021c1cf840f0b4223447668fa50ff217bc27f852f0a4e11f423f82bc97cf152c0ed8d2705721fe47d98c1d183e18043d5840918dd2ef605382a702f2029c01680910e6e1ec41d6852d183505e61e78c1a81e7066c0bc406581e601925d8c0d91a092bde15b829c93ab323442747f9881e3ea23cbc5870c4d0fb6292859c86af103461d42df89fe10b204ecef30139080e21081d70175029e1019015017e029c1e683d105be267c01a85fc85bf0f441d282df0ff20d5c01a8ef3041e26444ea89c9200e270a1abc3d10ff20b7c1e680bf074a0e7c04e83570bfa26444ea89c91386016c20e8f7d078e022c23d85a10572152c3cb4357879a17f410742df879e0f441e682ed006a0b7a176c9f913890b7e05f85fc814f080c80a80bf15ee009c5ea82ed05be0d5c0098ef31e82029c206839f16362eb4045847b0b420fb21abcbd505da0b7c04e8d390ff2350216fc0bf205a3f3c5d38d39013a02fc02c82df074a2e9458d84f30fbe2b7c0d08db905b6341400c801b021a34f41498356814f0e7c5de8b1f18fe14c42d087ad1b5e406c15280a717611f7e72487df17cd192608d86489deb11a40d98faa9de7004c00a80bf039606647794be788f2111c0c484a095ef080c80a902f15ee2f9c4cf902f15ee2f9c80b89c897cf3a5401a8dad013a2f9c6a0cba5174e0e7c75d87c51636406c5d64be79d2a350481c901717cd35066d69017181d2bde4e38e952076305420684f31e7a36b43d78af7017e2c046528ff310b60fbc60d8ef51a820744143503b9b5a3032817c05b205d40e68088ebaa06f056c44049d5881e10343fc89d4a05f02fc682502d802634127e7c0bf05b63f3a80ac203202a0f341e883cf12d22904811c04f018610741e38cb10aae07540e89021850e316c0415015a042287a1f6c3ed18fd357627d842c8cdf19bc7244753804e04e47248447031e1d4a218c36f0dbd080e101843120460bb46ae9015081e2eb280ad015205935761768b4b05da40b48178d5d004e2e9c2988fbaa06b1f1c6785033906e2ec26aed02d05da35745a542998a960a626aecd5d20623f6463f4d5d88463572629c6af18a540c627e8ba4a05f0bb44cf502d85da2eaa6aec4051ab940ae1e283cb0aaa0f82814c44716dd0bb67b98bd483ef06cc0fb82ec9fc7108c16d87ed1fc602ea176c2ed1a4d409e35784b8a037022c80d4f1589023c522e3c5a10b8d409615c85f28e3710140d384c081e703cc38d5023943e10c4810cf731485407e1f08878a03b13c4212501b88f23e9280bc5a1202d40663378c7e81cf039c00f5017806614c41548daea02b40442145013870213fc1054c878062231a57bce49181921d62148d3505d1216e01986d69093013c6c447a3906e288215ec2bd0f4508de01988c6840710c420e8237017a00d46b885fd07ba2bdc5d5841d1ae200d405e85fd07ba2bdc5ba83a502b602f460d803304e214b442d83ad00f20964145833f0f62212443a87c9040610b257bc0bd0a330e940ad853115ee220211bca43143e404c20e804f07ba0f1c2ab83c5190e205411b84710a31404e2188a410a5200cc15488c707ca36ba808cce918fd3dce63f80330a620aa43d88f731b5d321e2188c871f1627dc52280310a620aa4805c5a11b5d08de1ee8f8b201608da643c431148227dc01882a9118e0f94643500f89f2343a788c3dd102a3c441e34df3836637ca804cb17003d35be23c9008886335bc1e884310f6a20041e683a5201a27e4107899f1e562722806c3cf1ffb0f444e24d6f879a10746b78a43083a0f346b784310f6a20047fe89f9143e3cac522500b8f621f248058a09123a2882805c7b10f921ed4400900b123a3cac50c500b9e562952768c3811da23872804c1850941341e2028d06a00f022c23d8eff873e3bfa692c5a10f8e201c46885f30d823492802c19f090e1302800c1b908f61352768c2ef19ba1e126a2c18f1a893646071819d021935162238e328fc7067c0bcc48702f114661938d911da105f6246817c88633ff41e8843112d2267c1e883cd074a083c20e805b078e)))) (q (q (ReplayFast.packedGroup 6 0x26ac02281951cb63332078c0f11f063d044cb40119cb20a7407a89c100220e4c0ca8e59054a05fc0c38b270e462f640978f6309ee2f845ed82dd091a073c00e817681eb26a414e80f1880618840168f831ce2149407883ac80230a94310802d073e021c0228a9b02fe1da41d580f901ea3abc2c7872d0572004411a8e2283e3396431081f1152a34e46c9879c9a73063453941f19cb22ab4201862103e20a94016818714d6121c69c840b18f534e620186210b6239c42f285250a6614e435886ab075a19045ec87b101d61f246d38427039e2a5e27b8a96959f037c5754a9b882236846ea82650e660c0462e8ed290bf0eb41228b0c8e4700b442f87c6847b100c2f08ff5153612fa078c045005a0e7c04387b70e623abc586823d01e21c8a3b4c0450f5a1edc3d88c5d0e621f243b449d19b6e0dc24e6c333008a35940548251159d037e69c80df0c390e361c689cd09ee27426d8c2b10bc9364e292815e9a732ac406f802d01221cd43e38bb11ec62ad2229c0910e6e1ec42294cab87260ac41844c6587f21302595c02d01221cdc3d88b2b07592f962078ac2977b34dc01681f909792b3e08d836318c91f4611c82a2827f1f4409f4a9b82fe364a229c3ad0a4a39c20f8cd931ce1037e0f880df17a60a9440e802d1f522f54310845302fe1e7404785250e6a17843e3812f09fe2f643588bce88a73ea45e784030c420a94016845288670f741e240df83e2037c2198bd29363053401b805500f510ce152828508220a743108b57006e00b4067814d060601ec15c804301561d0439a87af011e0eac0bf84411b610a7640e8bd483e307c414e8a9883e3037c0f88ab083eb3f641d641f1806e0a9440e828514e62a6c067814d0c4201ec6dd830881bf037c0fa89af153207c40ca41ff9eca3fa20fac0df011a07bc06882a5005a0a7420881ff0c4207d43ce808f0a4a1ccc39b87350bc2317466f87c708661b1c09789ab09fe1ac45ec41f58c420a94016817f03e22b3c79d41f1882200b40f881f5029d07fe40e81ff13610a76152881d005a2a6c3108bbd0f3a023c29287390e6a17847388c810f8e1a6c201829d15292ef640e8a9b0c4200b40bf8191152a2b3e201845388a639dc73841ff805a39a20fac1f503fe2b3a14ec4fd1fd1037e06f89af053a2a620cac1950f390a76016828915061f1c1228f0484830e1c18440df854a2074016808d01be29cc0688b5d132e1044310829d075a0914120817f1b410a763d687b718ba1cc42194241854a00b42928241048a238c14e85e081bf2a4c06f8bbd1351114e31084031ce214cc29c8452977b00b45de8fc68efb04fc3ab877d05812ef65de817f03292ef631082a50a4a17844718411005a0904122829d80e206cc655829c96571494310815f880639c206fc81d005a26c47e3841101de00b41cf8087048209146d08b0d02be037c66f8b2b0f9232b475d8be488a716c4201880b0bca1aac320845318f612ec205901c8ed33abc208812f015204dc2788bbc88672c347138d64877f1f24144429d805a0a720cac2451b41037e1cf804501be019c39687af002210cc1d5411f8316264206fc04500ce1cb4008807102be047c0ca80df0ed10a76022829d00ce110471a429d9f6204dc2d8802d073e021c0228eaf077e1cb415c8011053e0a7406d8f7b1a713ec62d8810f1ef60a8400e8fde9f2b105c23d81c11f29057e022807100ce057c7d84fdf802e0432354c6a90e293e0e0168f829f9f1cd43e382889f531b1c6708f969f073ca41444f41831a25fa79ec191031a261279dc191135518263688d4a83f3024439a87c70e66317420886091b8e07e40974d4b8596352a73bce770f8d3c8e1648d269de719d40ef4e778f5e39da734c28903e310443e387c50f921cd462e8cdf1baa371c0f88eae88ff11fc0638e691ef93b5e7218f87193618d43704e7383a239ca734c2c908fd384e3fc87e91beb1f347b14db987a2270a6d7c4f7084925e64bc85ca910710543ca46f18d3e171a2fbcc1f1f16272a23fc81d07a20f3c15683cd08fe16f401683a51b5e056c2988ab1138a307c0488411019e1cec39a85f710021f1c44185cb0de210aa6d7cbb117ae14be156802d0a6214ba6cec73b0b423cea6c2c055079116e62a985b89acf1a7c5e74d519c263922567c045159d350623b849e90bf1ebc3e483ad19be217a69cc017022532de20882891e6e02b2646c3eb093d32260a680849593298c7848a948c3b00b44bd46099a6e3674757447f855a2074304847f079e322430e8531005a2b240484c898a6216f41d2815b019e220262ac4111cd202a2564c73b10023b3460e49c9916a20724bdc4111e4125e60168c548c13182423f802d0822231c7fe881c8c1311fc4bc82ad0c1125e62de83a508fe025c0ad89790c3a0f8449d4979879e0f444bc4609805a182429483cf1f06402c4bd4609805a25e456483d105d911fe1c989c9019e18941428309054a37d401680910e76200429882cb08fd166e312841b0aaa166c7df860904f927265f38bb1055a00b4048873b10023b5c4e4459b8c4a166a572c3dd15c930ee0a68cb697cf0f4440e459b88361554631859b1f7e017c33a83270c130b3c3698608977b06cc1164bb18836155464448098e6a1ebc4044b9780b60f1204ac02d097212fc220817f0129059e1518d671b09) (q (ReplayFast.packedGroup 6 0x2f4c1e7842c9c673b8c7a24d8787fa3daa343c0b706ee02d21a7c687069d10f620186b1113504b60c5808e81db10f409680ec814704dc071803b033a04340518441054a38cc0fe8d869dcf00ac4bd4ed980560ab47a883e51e413b2602d841d078d35962088d649d6f101c05f8ca49cfb09bc6474ce98b5633a273bcc6d014d14ee1ff853b07b20ee2721c3d518f937ce2b8897a9b730f542144da18f8e1f1439a8c5d1a11364e7b8800112f5080620882011a1202b439d87351a061f1c175874583f610aa100c7410e8a317439a8d030f8a024c1758201085534d669a8fb2898700b43ce809102fe130a674c4031ed52f161ff853b0bbd2ef61e88bbc972f0f447b94b4187d612924c4c4051db1261620881b51b8e31744c1c7c5187d25fe3e288d0913b0ffc1ec8ce89123100c08a488d83063f4c6ea47a585a2108c2d586170c150d1601483448e2b05cc693470b855a36747b446a987aa29022e1c3d11ced147e4da83cf13890ece02d841d172e2b1c804438389f22f12196c007001a3e9218ac18316450b3638c87150cea1b541934205871e140c03586410d9a1aa207fcf991e9100c60188c6d01fe08144b4840f18da0b3418a82ad13090c562078da113810b3620e8c6d07fa12047c489830902016c20e8cf70e761cd43f487c711a23d8c27883cd172e0f1c236854b0a3e3bb43fc82b91a4e076c0d4420581fe31b44b48c6d040a1f1c39a8cf705990bd62888f5a859b31b44bf4205923a270a07fc0ff15d5077e0108f6681ff00c410281df18da055407f840f027229041ea84290f92337c0f9c27500d103fe02d8139083a0f645cb83c708e2155c16680ff030207cc0ed8a02859b13fc5238625062a0e3c1d942058062077c16680ff031e28f409c8c6d0062170c0aa81df059a03fc0f988d10f9a1fa41fe832d040907ce6588d2705ea0bcc44881f311390cb616688d10f8a1f2466f83cd1d56001c0068fa508ea04e4034826501fe05fc3e787750f8e337402d841d0366082c1be832d079604c423984350976130416485110d361c2c2e382a506010cb616688d10f92337c09c83cd00d21f3c3ba81b304160cb43e28eab000e00347d287cd0fd2152c51f82e30705081602d841d0b7a2e5c1e3854b0ff20ae43d287e11a4d03fe46887c919be1f1c3978cdd004604e402d841d040a152c1e383cd00d23b4c07f45c38062077c09c805b083a16841ec8b97078e152c16688d1040a1f1c3e6817f031e33743f487f90572349c0988473087610d451e83fd0982170c08b42cd89f228fa102c8d10f9a1f3c3ba87e9040e37cc3fc41df804604e402d841d081e17ac67b818d1b421cec39b87390e6a1fa43a887730f8e10a44688b5d123a0f341ea84f1172e0f1c2a587f90572349c7be81b3026208141be82cd08da076c27081df18160ff47c4851f03523bb20efcc6d02aa076c1be8557111a18942c282ff1682077c06e8ec9069522360ed81a911190b3660984f11a1e016c20e83c7172e0ff460c84730c4a114416685810769258628f855c8f4b18e431f84350a82045a18ac38f0c4a078413e8314876722740fd8890862b0c9c33a859d069614f418a42cd9c861c5c166837b1a4d00c66368d93076626d4636803112c226241e7881c8063103c6368031118e27121d9cdb915d236e46c9840f1cfa28c21c1c4f90272103c2d087f90bde0d9426786c30766082c3d283829cfb33dc39a87c7085239de1ea8bf09b73364c20783d1004e20744638a409b2731b473b89b518da260c6c9805b083a103c2d0881d19ee0f3439d8735172e0f1c3f487c70a96155c48e842b16ba1fe42f784f105721b04693813118da36e44e5838f1cf939de73b8af11d6e28c2769c24704863b3275bc13900b6107420785a119ee063439d87390e6a1fa43b987c7085224742158b5d079a13c41e3854b0aae1fe42f782b90d82349c0d9820506fa2fdc5f78e7d8c4a3bcc38b4e7787a22a6a24dcce70e0a126c3ce4e698f8e1cd47b44e3580560242493c539124d2cbe0c18b2e9c4f0fd42604df59d9a20046fa4dbb88821c926dbc1db0175368627e89f0930b3cf44c28f990125170e29285c29b2731b44b44d3988420cea674c53b0769336e2038ee6999b076c0be4bdf8ff63b323b3c7670d292f6e1588fea8fd700ac23ec47d12391d9e80087670fd52d7627f842a96570fdc1f78e7c95b33f4c67b402f805600bc4fa4acf8ffa3b32564c0331f012a6e7d78c7e927f13e480c493d859239aa42acce910b5214e1e78a40903713f42798a128ed3216c5204723881e103452a461d830e2c9a2e9c5d307f5163e31c881a81bf00b439a87af011e0eb41d5817f01bd114e8148ada85bb13f47f3429d8b460242141c93f127a15a447741f1931a061c4bf4195888e30320afc1b519b622ca07acb5d03222f7a008c01117a503c61d683ab01bf149422088528023037c549801101ea03c456d8fa915f503d6008829d01ea18840af85250f3a06345ab40f5853a100c0088a930c42037c016845308063adc292802d075a1ec43e482a5080618842d8812f0bca1ac456c84ff17b1004606f801115d603c672c8bce80230a7400880df1656100c06782850c4200b41528eb70506149418783ad0f6e1cf401683dd10a90046008861d00220a7406f8b2b159100465678e5901be0a740f8801101e2) (ReplayFast.packedGroup 6 0x13cc5e8818b08f23a54549841106be12942208a1b178200e41ef83bb0a4a0ab42e54a1b8e660e7c80d88179f162f5a2e0c4fd0316024c70881bf05560fa65ab89a915d632245ca435f86be1a6c27d8bd909e62f442788bd5031611e4045901b0f2a167c2e080930e76340c5eb841f0da218646a5881717290d7e5ea869d0d42062c00283e907460e8404787331bb2376c1af8dd685333e2c0c5829913522f046ea83d90e6627e462e8a9308f23dec02280a9036612542aa8b5710262f6427d8a1b1fed3dee62c8c5d08223dea830c2cb1b05417e34886d88c5f100c24086b10c5e12fc220817f106141762238f9ca0b705fc7534c79884631e26cecd9d012517b62f6860ea0b316c414f49cf804a018a34cc69906e126864d08bb304de273a4d0c27104ea268282bc5310a562fe282ac52b17e12da65b48b6688bb117425750538c7e18ec2494b8d874a14c45b48b8ca0a318d431d8546a09f18fc31b845ea09b3e1c1834955837606d45a3456192aa23ec2b088fc92ab15bc2b4895496d314ac2968b6887832c5c1e0801ea0970acc74e5049838201c2742cf011d0906f60228411085206f47b845cd8b9a0fea823c5ab083e39d2822c5b71b0d410e1ff8e209a7f072c69f5041807e3b8c1dc4e7f807e14ea4bfcfa512fd315e73f8c5702313f9e15c87f89c83064c1a24acf959e2342396c491091e3702333c12d0316199a2ffcb0d0e5a1ebc1a644eb89d213ac24585fe86730ce4193437986f239026b3c35f1975286e6b38bd492b71bb447f4935926a256c7f38936826b2f541548135143540fe02a83db007237f403f8cb51eae3612102c62508e211b41024e1f8072387a807ce2f17a93ae675c8f37123936ae05e8daa893f110424f4e8f80b63df410180d89c670ffc71949af80720f6c02a80808d2b09bc13889ae837306e434a49358d8224d2497c6ed125d2cf62018e8e8b8700a459e451f8b86147a669c1ef201d2e2e27e8b8a86c3105c669434f86c20d3a761c4891d853fce0618ff289bb04c426e4d2f811634ba4d6c41313593bb61fc8eeca07b1a441fd503b9236381c4a64fb581ba06247da50398396031c65850359c423d14817c66508c531ae0678c6aa05b10440228f39029d373e15c8dce9f4710540448c5d0f2a003475c47619c323a0234ac69509f2060409c87609e23015478841dd836607042768bd082fb07741a9817c889f113c39d8735088220043e38fa29b3f0aac6cf842aa0570b6c0ed8dc29c133d1446b83ef1c11057e3e3815f0f8921561e788551fc940a601983cf0a5a07d26a6c0251a99407601e853aa0331cd481a4ed38d623fd47474bbb84de2eea397c7c70f9233743978cdf020a3b4c031501788523cb4757501587b2166a805c7c91e5d217e0138cdf0f62217a0fcc02103f102e621180b8a0131ef4009853a8a8318fc2a050078552092a7d0c60706e63662253c17f094d2d062d08fa08b9333bc01c8525076e17242208b409ffb0afc68c4fbf87ee177a69ec63f0c6e118a05ccd050b6e0b6c00d83fb017205cc69e4ef1882e3bc2659cfbf19653a3602a83db1d1a34727f5ccad17a1137626e8cb29fd31a7c5ec4e19802a38626f6c33919e532160c98c851bd91b6e58c8b9f03822a122ffc5ff06f21b6a35ac65f0d6a151a49ac95b126a3f9e3768fe6926b1b9449a4fe78de6257a497c6e50dd624ba40fcb9b174a111c56f47b98f72207a341c52d0d051e0e3c180aa9fbf101c7544fd9808a019c4e6c9cd1d5d18064058f8884bf180412f89609c3f3d141ed80551e2e3832668c0291c3e334459e4da9817e36a2407c18d101e33da7e6c0bd145d3a3e3588e8e9f8b13cc23b84a119021f2c48f4ea983323aa27d9c8b9014d3ebe25784ef0bba13027ccc2b31ed9019601180649f07015428d83c69f03029c0694f7b836a060c7cf4f6b8b5e0fdc02a8e211c6610d41e24f67891a3bf27b2c03b1d4d057e3b18c5d02bd3d6e2d68f889e83106479ec055078e3d5c03f4f33805a0e7c04384790f2a1ccc0964f0380421cd40964ea180260eda304c41f0c11226e04f801706e11ab6244848b07f2107c36886151136178c30386ad1e0538367a28e0d1c4138460c58dd48c5f100c3174dc3809e3f324ffc1a10192329a2c5c58b1921049e1538b92824b049409380b493e728a44f9818913fd31fe27b84f318211cae60c84fb18110a666e189a905322a4c022841117a60f440138c7f172a09bc7b98b0d17aa1cac6e58c5d1c2131fe54983d1004e00445138fc5075a31fc2928bd5080e3cca6e1c9a907a23a845eb82991526011463e8dc310b53a860138f80853326a41d28ea1014e3cec5e983e105323b2279dc2db1b953a86168842313520f441d2805b1a4e3df4696902b01822d5c5138ea117ce2f3c5ea8f4b0b56185c206860d1de713945e84ea1944e3a8477989a907a22f9c41b8bd519d22f42779cea103de289c79d85ab08063e2c5e983cf106e2f442408c6f1de62c9454980d5030604bc30b879d09fe14947258bd89e77289c0168bd51cee2a4c20888c71f162f4a750c1ef144e00b43e387350e9a060c59284871d423bcc54984111f1622445e988c717a93a86513802d0e6a024415287af135203641e88be7075a2f542928ea09de7030c73b8b571de622445e74f058f8e1cd467d4ef389fa3e5c39a8f8b0f8e))) (q (q (ReplayFast.packedGroup 6 0x20243e38f6311222f5a06fc177144e0f441df824515d61d5467b8bcf0e6a037c3e38332877f05dc51383d102fe375439a87c7106e2f441999019179d0cce67482519ec62f5a122c177144e07e454983d1048a2f3c20180df084233542408b251d66060c418879d0882149426085d30b9a3b0c74140df880607bc0bb8a27004e0f445e8840d111a13e441b8b2519ca1f1c24382a501be2022122c177144e07e454983d1037a3d2c592840d19aa2f420bbc1f915260e941228177014d09160fc88b9152507e61df8b9503f20114208802707a23ebc541842906661f1c3e287af18ba219c1d680a90156194c08d836304a21e6c3a488210f1a3324298834d048a2f545e98671056a188448a833d12090efe01383d11b1507e60138a2703f20efc0b0886701f240fa1dfca27097a2f3c02283d103f2396c5ab83bf164a10441d2806110620d1422084f11eaa100c74543bf87a23f3c2e141f987a2009c0fc83bf07a2217a25ec02707a206f47d48e59164a2d5c5758cad17a23aec3e287c918ba337c3c741bd804e0f443a98a931e6a06f45138e111cb212f20dec3d10ea62a4c79a8b5702c23924575803b03423a9c0de8bd482c310441e881608ea70e94030875317aa3b7c745475382ee2f041e88061144e384439a87c71d762f443a98e8f1ec60b6c5eb47539782289c1e88e110e6a1f1c3a980c720322d5a3a9cebb17a2016c3c98d2b16ae2f5c2078f2e8e2b10ec26f849282ef101c5e082b30f3226a41e88177179e1d4c59284790fbe35442078bd705b6360c38a81149aa311e4045839f1aa21e5457587c51d6e3cbc5ab4177856616c42038fb3164a341c0cf8487002a02840bb80b107f527464e885e49f6705741598e9d15d61e644d485b1080e107469c8c7b17a212140dc889b017e2d5a3efcbc10f3226a41e883e50ea62c943ef8f6590aa2f4a3a9c799135202745ab875315d63d3e0ce8f648fbf1e644d4802707a20acc2cf83e5080e05747d98bd909f610ac3ef81f50f8e2bac29287db1eca3d3c2f34fb38f3226a401383d10566167c1f284070c3e17942f186a70a4a226c1d680bf0f62402c5ab4edf8b7a3eca3b0cb9500b610742de80a717821ef41ec8bd71d920b542078d9f144e1dfc76f85250b0615fc4d482a904de20fc3b04edd81863e426cfc18b0532367a760c5b1080e0fea402c805023118be13c83d51505140e281862e9cf70f44022885f0e86165a712c415057e1b0c2fa4d638d0e079a02fc05f0ab60f1a441c2b31c45208e1e78822892f125c5a0482d8cc210dc23147d58a4a392a3e9c61f1cf51f062d3854c8f33101c159809e82af0afc3fd880310020cb43e0878b0f9a0d8417586ef11a1048e09181568f1f10447ec472788f2021c2d088d10f8e1cd43cc800502591a8e1f082d48c6316ac28685130967107c235c6151ac50c36044888281fb03f4186442f89663b021bbc3430cf105061bb8e24823b047421780fb08d61f540a0444d886a01da186c64f061a1e3c39387d3105a113431886a29d43417c40c85e49b770f547b1427f881e3d4a03ec28515c9014e03e805300a2408203ec07d00fe09fc62d4d618822103c4f64d478a4a335a698c47709e6058a631cc631a623a82464c6d11ac10f9e76e8dbb07cd075e210850503ae351a342c0c119390d7615f84170f050cb620787fb0f82200c3c58c5d057e0d8463980ad05d634341ae832d099e1d2c34288c8a0d3103c62e82bf06c231cc05682eb1a1a1a041ae832d099e419e3a588c89e4f1bcc5ec47858f060ba41f28f270f0941962088782a0c7008479049cd8ffa10aa2dac7bd00260f6414a83f30b6a0edc1dc84351b811ca61b1811b0e5107e60228411012207e44e68e6c9d0b14fc742503f87a23eba5a2c1831689406e5a784f31699335e0168cd7075d23ce479849d12012cbe5978a3293eb0dbc36e4189940228cc0c489f4949b29342988a32a02f036473b80d4820b00a4082436d86da0dac7a04ff18822321a7d7c411202d3dee15382a914993de601a8cfc965f2cbc5b14ea3881a21524b1c96304ea288a1dec3ff077904160c981bf1d4604127bbc3d11fe13d0602780b29183230445e856f114d389e20385de98ff0fbc7134c6599a62dba623cbc3164606145aa4bcd87de0fc427649f397b213dc5e8472b98fe1caa3d4c9f30f5218760c9861c92b3064c574495787e6319247ec3ef078d15ce6c283c5083614822b5ca2d1652060c5ad4567979a2f52141c56b0506159c2b988fc8ad70a0c4ac856b11fd15862b08c4712ad2f265e482ab14493a2e51389a917822f9e5f38bd49d0f168405c8bd68ecb1d9462c87cb0fb23aec2508dbb879a36ea70cc0bd1f21273639b8cdf0e66317401089cc9b4b11ec6684bdf88ee13cc82e4761a0362f7a38dc0831c3236943b046b79e8240fa25dc4111ef111661598bd4834f120420281a71ba611647d784bb0e36140c34586b69baf016c20e84f70d863d8c7bb8e8b1359037e28886b101bd345e0138e871a6d333e33b8c910cae177a50dc0171c2d17061548d16813f00d405e809e894b06ec778429983160a643a68e110b820d7e5e083df13510a6625289a905322f9c5e042998532103c2088bd7199e2a4a14cc73919021cec40087330b7a13cc5e8835f05322f5c15685c6894b13f45ab873919021cec40087330b7a) (ReplayFast.packedGroup 6 0x2f040108a27007a06c45ab81a717aa036c1528e9d1a0e2bac59281b907ce2f4469c8a9281b7036c5e98021144e037c5e0827503622d5c03081d7193a3a7457581550272224c44c82ff0519075e0108a2708b2069e0d88b5701b62f4c1ea80df178200845138401034e2a4c0ef87c70f92075c66e877719be002c00081f9054a14ac2e28e8701822e5413c824a83f31a1474e8b9515d609e47fc41df834e2a4c20e80db17a606c45ab83d501be2f040108a27080236ec41b82df085a2f5c5e88bd909e21204715874f08da314a0ebc0db17a61f2466f8e42834f036c5e981b116ae0f540108a2701be2f0420880451d7210a45e887c90832337c0d38eab15d506c606d8bd301be2f040108a271b5203fa06dc0df178200845138401203a0f645ea877f0e4a199429a8451101635b45eb80db16ae36a46548a93172a0aa41378c6081b7008451380df178240745ea83d90e4a1dfc3328451080214d44058d6d17ae14946e88aeb007a01840f7813902aa036c549804507ce3ae45928bd1033e341c7b38eed054a13c456740db9d9215fc2c1884b112a0304018c26f172900860188bd300421cd43e38dbb17ae036c06f8bc11b7210348228bd0804300c45e98021083a03fe70d8a928043036c010808f01fe037c5e081b1152600c470d8bd2836306c45758cf70b862d5c81c8b24836305fc6e98cf91cc606a67b48bd481ff2e5467d80db01be2f045ca803117a629a4549841d00b603fc5758dd30a4a09e41ea873b0e6a1c843e385771b7236ec216854b081a2f5c27883cb17a2361c240846d0b66197c3a740ff80622f4c5ca8a69152609e41ea80db01be2f0407f8b5702ee1cd43e38db91b7610345eb8bd11b0e080c30181d682ef33ec5ca40ff99ee04e4762403181be2f0406d83fd011a018407f8b571ba22bac0aa8cf7031a04e439a87c700622e5406c82a7108a211c48e884b03520adc5e885cf1ecd00c607f8b5701be2f0406d8dd115d633dc39a87c7027201840aa808d176238bc5eb8bd5081e00c45ae80d117b2189442540ff81b6023406f8bc100c2374457580ff172a09bc1538cfb191e1cec39987370e6a0ae46818c5d19be1f1c671837d02ee2a4c0698411008a02a42158a8d139d05de046841d00b63a3c6938e6517a206cc6e48b2481ff037c5e0900f01be2f0406d8dd115d60f641fe8f69055a1cec39988010fd231740ef8a930822011405480ab03660ae41038bd71d9a149408b85b90772114422b8015101619046d385bb164a3e2462b80f188322f4206dc0df17822f3c06d83cd07aa2f4c07880ff0e761ccc39a87e918ba1f1c0bb81b117aa077c5498411008a02a405581b3057207e45eb82078c3616d46e641f983be2a4c20885a111a209fc48f84f105322f645e88b250c4a10642468f931aaa13b4238846d04fa1b0436685ef1b8236d20d8c0df1782036c1ea8bd31c5e03c20bbcbcf02ee2bac0c980df1782036c1ea8bd301e203fc39c8773011a01845ab81b102aa13f409c8be9108a06cc79180d082ef037c5e08bcf01b60f545e980f101fe1cd43e383cd011a01840bb8b5709fa23445eb861b202a27e428980d110fd05de06d83d517a6037c5e08e7f17aa2f3c07880ff0e761fa41e681771526077e76489f9018e152c5eb8fe71ef905de06d83d517a6037c5e08e7f17aa2f3c07880ff0e7232043998c5d079a104402280a9015606cc15c8177164a062c23c82990e4e12845eb844118c505de01f8df707e21cb41dc40ff837e2bac73f81df17a903c606d83d517a62f3c01080df17822e540788bd1081a13cc48f89f10f8e2bac39a8e7f109e2f52078c0db172a0f545e98bcf004203c45498411008a03fc5ab81770e661cd462e87c718e602a42158bd7036613ec2aa881317b105de09681bf164a32b457540f181b6106406f8bc107aa2f4c1e68bcf00420234030805b1d9227e4747854b17ae0ae4078808f025a06fc0bf8b2519aa2baa078c40f0e761cd43f487c70be21fe413f859f17aa2f6430f8d5e81b7023403080f1081a10442078bd115262f5c06d817585b63a3a06dc0f1081e2f5c2088a93081a2f441f18bcf011a037c5e08f1d05a22d5c6938f49032213f40d981db0e661ce439e8b25035a31643b98d0102ca20ac103844101b62bac09b8d1481e32f3c0788b25104e3842078cf4b16ae03c45e8817509e213ec5ec8021037a2e540bb8de904a105de01087c70f921cd466f808f025a05fc59281cf02ed06f61538f2082ef0e4c117822d018e04dc7578a9282eb03c45e88f4b16ae0084720842715d61f1c6568735025a2c92078cf4b16ae008406f8bc109e63aec72087c70f8a1f24575873518ba337c01f808f025a1e3c0bf8b251526038c0e581750396016c693829b003d037e1e8802703f22a4c0bb8a2717ce037c5ab80f1179e06f472c8b2515d640e40cb8cd5172a2f4420684f3054e3392078c1f9152605dc5138be701be2d5c01383d1080609145e883330f8e1f3439a87af0fd21d34048817f054a03c43588bd9097a202463c8bd70d86103420e805b1bae248c1f59024897b07e45498177144e2f9c013824517a20ccc3e3873501220a943d783d10e9a05fc07886b117b21acc1d6852508060e9403084751016375c5eb8e37077f0f844694333881a0f44214424582ee289c5f3840301be2d5c1e885050902)) (q (ReplayFast.packedGroup 6 0x1884142808306820154572803715d60ac4181836b058a316c1938b5702522b6407883c481ff0a1431085eb1dd23a6c15885b106120c0406782c716ae03fc5e784031ce2179429c85330d6232e44058bd907f613fc20c82f517a103fe5138bc116ae3e5c39a84ba80472d5c01089a9004603fc0808a9318da3a545ca8bd1081a2f7c2798aeb1fc20f34082c2a719cd04061d28b57092a00844d483dd02022e541f48285191202140678de7088e118409b8857048e0412080c02113523e2c5eb82bf02022bd40e64101804226a47c58bd7057e0f7402a8411005a0e9424a8aeb08c2064c0df844717be27c439d87330e6e2f4427d87e918ba1d4420c8bd91de231cc55383c50012152c2ab847102021fe4689814317aa187c49440ff96ae008c01089a9011a2f0474d8bd50372030c0678a93172a0aac0d84023811a2f4c0fb8bc103f22a4c06d8023172a2bac09c82a701fd07e60108edd135107de5e98021135202341e78e5915d6008c5498c6d034d06e65ab8021135206e4016847f172a213c39d88011f16077e7958bd6837300844d48bc103723e4454941b980420d7c5e085bd16ae26a404681b915d6015463582ad01fd06e62088b57004203bc0dc83e91b3e2c920eec4d705721b0430641cd9fe62a4c046814d006e008c0eb8bd2837300844d4814d006e06e40e4cacd039a072414381d780aa0f7404041b9804226a40a68197006e038c0858e971d1906c65ca83a5004226a4513841102722f5407f8aeb00463b545e98bcf1f16367c5eb8b25057e08046d08b57123e3faa07fcbd5172a00844d48a27082200a478d8f210e761cd44008d030fd21f1c21580ff17a60f5c7c587bb17ae1d6c15f8361168208041758d0d0dce0e1207fca271e361cec3f48801082200a47908bd5172a03fc5eb82bf0b423b342b185f0827300844d48039144e14ec5e980231a3204e415f8bd6804700844d48a27082202942af80db172a06a45e08ed5179e0a9c011873b0e6a340c3e3842b187e247c27d8b5717a22f640a68cad083226bc5928265031629841748bd7057203fc2d5846a8353104442a41a79d122e5209cc41b004226a402a83db07fe0f145538f451c42156429f84350c82118c2428c7a81ff289c5ca855f082200844d48bd510460aac5e080230e661cd462c87c7085603fc0aa8bcf027205de27e8b5682ab0ff470f413995d613c420d8021135201541ed83c5179e247c27d8bd117b211b46f486d1206a2c941f881dd1c5103fe2088a27172a2f5415580230e6a1f1c21584f10e72320439d8801083600844d483db154e156402f8055078a00e476a8bcf09fa247c27d8b5717a22f6468f814d08e2344c3688b25135e062c7c38caf0fde1c4c34d85c91a9e09ec5e64023804226a41ed80231e36024c5ab8aeb03223b545e740db9526104406d88551781036e5138a93004226a41ed80db17ae03fc5ab813917aa0ffc6778e21005619940aa8bcf1fb633847a34155804226a41ff8cef0a6e104467c880b15d633dc39a87c716ba2f641588b2b18f504e651380db01be2f5a07fc25717aa037e2d08f5081b700844d483db00720154513855f1526104420d8aa70ab2036c5ab8023019e095c6f187330e6a01fc5ea8e0d18ba1f1c13282ad0a560fc41fe842b18aa2f3c27884f3036620445e840db804226a41ed841b154e156402a83c51526036c5e783fd1916388433284350b66180206dca270822033661f87c70e6a00ac7a340c180721ada011c0211352015401c8023144e10044ff8dad0e4a40d4051c435087215cc00f402382ee00844d482570351008606d8bcf00462d5c27e80cd17a60f54012827500422a4c0978f2d1619008607f8bd501be2f040108a27007a028c5ca80c119b5028e0668bd304ea0f5406d8bcf00462d5c27e80df178200845138401085a1f1c3e687c90fb61d8c6818cdf18fa01a4004813915d6028c59281f71165028e72880a317a103fe0668bd301fe008c5ab80db179e03345e983d519e21f2466f87c70eee008451380250a5609d463e800b1172092c06ec2a91729033606f8bc10042289c01e80cd0a762f52066c02316ae0334575813901b62f3c0c7802509fa008451380df17820f643bf87250cca11042318435052a0b545eb8a9311a2011439740cd81be2f041ec80cd0822103c54989f917ad033606d8bcf00462d5c27e842b01be2f040108a27019a2e541ec877f00462d5c06d8bcf0f8a317445c8a93008a26140548b2503661cb47a640cd84de036c5e7802316ae13f40108a2701be2f041ec901d0efe2f5429282a91da22b3c5ec8bd70c321ef42da89f91b9a010c54982b90f09008e06f8bc10042289c2008023017e03345498b950822011406e8bd307b240745ea82a904de0d743c18bd7057215542da829508363734308861908cd03760108a27004602fc07f40238042289c06f8bc1193a008c1578b94804703745e980db179e008451380df1782329c0cc8b2508f210046528aeb004605fc3178a930f2632c45e881b309e61d9471440dd8042289c06f8bc1194e06645928401194a055406f8bc10042289c653817f193a036c5e780dd05661d845ea40dd972a09bc57580dd054a036c06f8bc10042289c2008a93008a20141ec8bd10efe1c941ae84190cca2f5c23184371a91055606f8bc10042380451340db81be) (ReplayFast.packedGroup 6 0x13cc569891e905336b40d2898b1d4a2652413c7611191209620f8d490b6e0a82410c1371c891d263a48eba84ef0acc441829f002e09dc753821f1905204e2d882b313a11e3e3d7878e90130acc2d8827713a1201601d876d9d4e06843b6480389e62aba245c48b07f510862108db68a27144c1cd87df10e51ff62d5882884131f7c82d82088ff726d40658b9a8fdf13fc61247e189f2305a3efcd9b17291f56374888885ef0db417b47bd97c635323ddcbd11dd62a42366c6cd0e1d1176257845d1be11e4e7748a308f1f0eb43c2c5250f07101c2d88c748ac713f41c08c3f0f9e1dd42b182088f0318cc6b3476d81ae39522ffc5ff1c0a35fa3b2c08b1e3d1b5e1e786d68ec3107c770475b805a0f3c7904755856210f2378c7c5123d09fe37887fd04fd15465c58b828613184c2d5840318f20c2449386370aa23f0c29145a58b4a0ea23a9c2bf1ee11d3e15481568943111c2504103820600246394749911e1f12397c85516e51a662448cc685431a64150472d88ee13cc2514297880a027c2108481052e35c228ec61f1c95019e28e8e1680cb00943e387c50f921ebc66f83ad0756019c11f80648e5313cc720472789ee2db238dcebb169d1c267968eba861316ac21184030612397a373c6390925130e3538e4c86f318141bc423d81863d0204ac6b1080608f4152809509860fe43ea46dd9c1e33ba20ac1c1082a062c75a4021804226a201fc03f08c51ade15386428d5b19946c0468d93e20f8c7ce46858882235a338cf3709490dd679485cc84c30dd46748cbc80230f44008425d84ba098400f465d9b3240f436e465787aa10b224bc087092e3e92329c27113b1141624085048ca3192c0c18b1c8c9733b458a427984f21c62317c3db05a9171613782751771055e2d081570b89189627e8bec8c3b103c39a8d2481e310a40788f5c832b0654580461b9ad6143230ccefb19461122301cb9b0a622eaa070c02d1d950176070805c8ae701542b94601805a0eb22ffc03b1b21176e0118b94896f195c25b41438876050a02fc41b00bd09de00b8e5484d709dc13545d387e63daa2e8c3f10d59173e2018ed28b9b103c5ae45c983822c522e1c76d0f0116ee5748187144916e6015829c83032d2458c818115b912ee5e48b92831312ec0c445b597260e045aa45b3863a32822c1c1271449158e0d98d8882bf13f40af4543882214ee01685398a5a3f0229acc5f1a6d14ce1ff8e8487a709d41e985fe80bb052402e443380aa10ca282c03907e21224677902f076d1406243889089c3120422b845106d504f6280868d027913067b38472897b10346d744bb8c3a2b4457944b78e120dda0bdc17b07fe0ee21aec2ab06ba0afc00089d4893b0f6414a447f99ba1f6c27d869f191a382a196c2211ab5039e19685c680a30144073446b886e117a233c32901ee194465f40fd893a03f2232c4b70a850cfe01b871a8437086c6ad42f7867e0bdc1ca44598b22178221cc481097d0fa632e83ca84ab095439443e78c9633121c2c0331eb90dae7708d7c86d30ffc820415f8822057c21542f58d3e13ec17a435f8b56184c3034359a0ae2fea1a0c53110c90cce27d89cd1c390cc66f5891e8613249c63c4303805a213a14ec41105390bd64128236855f25244a586f31255081e59e861f040d09f61fe8e2108a2115c7a2805507b600e42428f170c8109e62fc871284a3103427b8236848b32447168146846f168c4274207924e1e9a0c3c187164908162208d46840713dc100cf05085507e662e85a10f2a003463941f788ca3f5a0f9c3fd090612146e083b508ae0fd41fc880b0aa6148c00d83c683d725444a986f31261073630b8f6c83730c7c18d81ea836317442ed83fa82f73c04823417387a2009c78640bb856616c421182db1c460a7c00d80bb02e63b020acc3d503e5050e27087e082730d6419841018d8636fc2fa83eb0a96134c2348d8481e3000479c40db99021f2c75d4023804226a40118a27019600d403e80db17ae00844d48023144e3ba45ea8bd301e22f041e78a9a81e3100470f40db804226a40118a270196036c7008bc081b700844d48023144e2ec45e98ee917aa31b45498411046d008e01089a918da023406d8bd3102e00844d48c6d011a036c5e980f117823a6c5ea835f0b423da4156873b0e6a20043e385c511a214946458bcf09fa008a078c021135231b404680db17a62a4c7c58bd702022f5415880f0820300844d48c6d1526104423f8b5702022f647348b5c820300844d48c6d011a036c5e98f8b17ae11fc5ab8011079a0a143128101154e166420c852517a213e41568ace8203040401089a918da2a4c04680db17a63e2c23f8b5700aa00441e685530aae04e41fb83c502861f1c39a874d19ee3e5c16c817f15d62f3c0bd8b24828700844d48c6d011a036c5e98a930822247461f8bd1040a2f3a09cc4111cd2247461f8bd1179e120477e4101804226a46368a93011a036c5e9847f16ae16f402a8011079a0e9420883ef08122a9c1e285530aae39a45ae891d17b208145e840ff85563b343fd880318ba1cf46398001109d03c601089a9014a023406d8bd301e2033c5ab805501fe0bcc00883cd050a16c4735829f002e08e41b481d702b20e3c0948149078a2bac20c8ad917a103c67c58bd701fe3ba451380a50abe3a6c5e08011079a))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3ba8bd10413104423a81bb0ada135c15c86c11bc21854104417b806a05ec3f54315806a0c540bd8b60862b0c5458a87eb16c6311c5b2888f0de11fae2d584071b463ba47c580551c420f6c21b8af51af50c562d584071b462d547728f4485b301045ad83150fd6254c7c5850114e6106c02a88a314e20b6439987350f7e1f1c41b833b158120de20684f9106e40041e684691af5228e53583cf0306228a4a9c7eb062a2d6c7c5841b00820cec4f483cf0a5a00cc4a989da8fd7106c5ad833b18ce0c545ad8501008229cc63a8a6d0fd62a8a18acb5b19d20c522b5c05f18d10c56502831516b6010452885431f1614044aa802d0822106c2b5874d1d6a1ccc0048c5917ce2d1c0b2847518f52f9e27c8c5494a3281418a8f8b0082150c5b94a0596b633a418a8b5b1f1601045f38c7d14a21404502856b111e1f14429883698fb06a418a4be78822215450a431596b633a45ad8be718ce140463a83150e6631f40c1888f17dd31f62808b2c862b00ac18a808e98eb0e745ad4c6796b6318e1ce8a2497cf2d6c20d833b17ce2d6c2808041162a2d845b88d771daa11ec6688ada97cf2d6c020839d14192d6e7c58b5b17ce318c6338a95005a3d1c39b8ab10f621b5a633cb5b13c5318e5ad804114ed317e53c8a7d14f62fee019851297cf2f9c5ad8b5d153d2f9e5ad8a9f008206b25adcf8b16b62f9c3ad841117f53156016835097f713f45fd8191005a3f42629ca4b149200cc29683cf1f75286e01b8a1a97f7214c36387698f8e1ebc3b44be797ce2fec5ae8bec97f72d6c20884fd17f631260c8802b1fa12fee5f38be996ba28c25f3cbe7008206b45f64be796b601045f3841100563d641e6841b0322023c39984f5035a2fba5f3c041035a28c25adcf8b00822d6c397c4110e5d2d6e5ad804117b72d845aec03902f70f6c0bd4b5b80822d745ac80331f162d6c2898bd096bb01045b081ad883601542d583ff007238847a283db1cea14fc6bd84371dca118c58b8c4108e606b445bc31f1d0119660198a13142a144e1e78f850dad095e1ff89ff1e8907fe69a8f5283db14940ff41a78a260e6c3ef8099116d010672b804081c30f3c5d4404180823e2c12b8b5d03da2ac454f83cf034d010607081ed0a023e2c12b8041169e150c5e942cf99d2304a020ca3119d2160c5f782cf03460104015829d09ee2fda020c04116790b3e01785bb01220b3c39941ed81c233a42808f8b083607b458e42cf911e2cb20f6c6170ffa1424358839303da1c6418f86590cf907b606786170ffa14243588393059e1c640f68659192e37e256cc47720b91d6e0d48c0a8937062c58d4305857206cc2b640e196ba095c182849b0eb6008c55686d31f162b6455883cf01c11d6e12b8b5d153e126e7c58bc10046104424d86d30eb6302a24dc41117a60f3c369852d093520c62598bf6860b2d745ed83051f16008c5568ab1079e2b3407787910882218c3d887c910623aec1a24acd879e1b4c7848a62860b3e2c182802317ce06a45d48873183d150e1e78542860b3e2c6f48305159a2f9e3698c0b17c710443ad4acd88223e2c02a81a918261b4c279847719ce41741e68aff00be347a078c037029a2b343c881b3088203c25edcb5d04ae008c2c18a9f17da2f6c6f48b9b10e62fda5edce350e6a1f1c48f8bee97273aec5f74b5d84ae28c44f18f8b169f1044595c85514812c7630b82b120c232f46a54305819e0c12580c54b0af50c161c9861705960ac4182466b882213dc447866a84af095c1cec27d1121095e12b839c95eb017c579ccb50d5b26bc145831f08e50e761ff8f451c420f6c02a8d7b0a6e1ab421a805f00723a6c1ce814d135e0a2c18f817b08e51b4e1538b9487130f6c6fe8ddf00be319a092c04f0d0e0c7c092828b1c050b3e16786d3071241322e8c5ab083e17441fd4ad9831629aa070c52d01c11fb616d87ed1a0a313c6a94ad38806121c63c4809880e0acc4048199014120262038808810b316c0424ad1880e0acc3b08cc71c6d127e34d849f1f612a362a58261884616ac16d86110c16185413088cb06f631222e4c1bb0b91081620185df040a12e2408c0e3032e3a020ecc1d9102124a63df80af884606cc057892909ad29a60968f47162927461ff85ab1c62178c2f3861513a11dce30a885c87030644694873b0e72340c3b98381198129867e58545a0a6124c31c854481cb039407184928d131a2437d86b89437038c00f46e78d161b9c35c49ff9dca0fea4eac19517e51a5634a8b9493a31a2c35c49cf888e27da4b1c26f12c5125e24b88d0939b2e840538a8a936b0a942928eac932b2bbc0c98bdc868b2a540c585c2830f061c1a247fd880618543fe45af89e63502245c5af0915262e16d84b2930b33a451f49539f76279a4a8cccd0536370a49ec1cb1c9d170e5e88a63195a29aa160c2c10b86071a0dec02b037924c666c8a3c8593142c43f40b38562031c5ed893d0592006c05b80b31f92072c13d49298d823782469cc0f09e6305a464c02d037922e67cd8fd4916704b459048958d4e1c42449c4fd112508f616b81d50479224e0c88fd0911b3f4c67d48839826307c259c5ab096521ce153802b09f60a7242fc02b0d0b0a9c14e447f89f610ac3e3833308fe14943424857856e2432427cf050511211e1558f20908b286c76d482b88ee) (q (ReplayFast.packedGroup 6 0x136c16d847700b6106c7be8d271cca248c46f81b3015e280c0b584d7016e17b22ebc46909a515de1c483d50ac63aec3e287bf0f9a1c84012851308ee13cc20684c50082157c092814f051a09d402d8fe30c2a28ec2bb82db016f185402d841b0b563df46938923016e06cc10a85d709ae23a437488f88aef036428788588ac704940208389029e05d451f44db81b232c442c84db0a19053e20d85ab0c2e0b4411f8d270c1a053c2af83e105aa139451f414f9cea138c51f41258c220e244f185630b56011409285770cae192c309814f1461192e5118a3714b60f4427d87bc824b158c2bb8125146118461c48611146219443258709176227a2384c64b0b56185c32b814f808a10445208a471b9a13ec15c8f6f029d195e20d8a3f14821b442aa835e8c970f44012861707a60d344f387b10c9519461c486111462278c092c12500c9184630883888c971f246ae860913dd18462b18577a01229022b1ce1b13c5110e19483e6873b0ffc2d586171a960ac48308e7113fe313a0eec41118ba1efc0ee856c871301044b4438387aa06f218accfb19c2195a0f6c79d19021f1c15881ec84af036405bc4c5084602dc62689230366075410a84d70cba23a430886ed160108fe23b84f3081a0b4430b80b507aa010c75d8d2b189a24a43e241ad8e122eea092c1c109e640b2032c3d1073e0094022808909e63aec81687c70f9201940e181c50f5e337c43383ad161a110c1398269047e1c7205ace4307aa1c2202cc04f18da108c02c81250169060e80c8f96808301043cc804104ae0c541c181ad00563e2c0278c6d030633ec39987370e6a1efc3d887c70dae0e246748c0b005633ec39b87b10dae0a9c02784230702262c60f4389967620dc6094183805603840c1852d1751060e0f7879d1f7619440c18ce9163d06b618a83830082095c0f78f8b009e108c0d6838919f60a9c39987350f7e1f1c1ce8b33106e2ffc6748bf90702262c602439d99f61cd43e3873b1a060a9c68c8271057224747fd883117dd06b65ae81ac871331b4211838916ba2e6a1c4c1ef035a2e6a1c1c383062a00ac020838919f61cdc3d886d7073902d66b180b4873b3e2c7498b72871301046368e9316950e0e02083831d2a2f6a1c1c31500820e0c1c48f8b08463a4c0d68b668713108c68c82b91efa030c5b081ad8b5639d413e81ac87070e0c0208c6d1d262d341ce8b4887070c5412b80410712158c24a8f8b18da0e0c76e8bf08ac712546368d1905723df40618383835a0e0a1c4c495005631b474880c3162a29a41c1864b203611e439c83ff1c4232046ee43159f160c541c4856319d21c6c51e456387120c540208f8b04ae290439e8f8b0a5a0f3c42d87b50e42158c1388c53151a15da2b1c7b10f921eb43df804f18da158a39ecf8b0e37290432cc4fd2051158e4fe883714410e265f483150082095c1c48c6303de06b45194389871212540f781ad09fa013c5008a3508f20614206891d0ac61f144248d0514761efc30a80ae87133e2c63684230b560e2450e431580820c5474a8a0e862b3e2c020865900663a4c50a8315142519667c58c6d084616ac7498a0d07130ffc71083db1cea18bc02f843715e50e0627e838084af0104815825700660e240208ad31f16196438d873d184e2234525473d8e7a33ec39a87c7123e2f4239ecf8b14811c6e7c58c6d14462ecc5dc86c7832213f42068fd08cb300cc29683cf0dae1edc3d8873d0f9219647448fbb19e2292232cc3cf18da40cc7a383cf18da1e8a12bc04120560e240208c6d084616ac12b8ad30cb2289467d87350f8e24745e84659973e2e7450e840d09f231221c4c04115a6108c2d58257205624f47c58c6d07060e245b98033079e1b5c3db87b10e7a1f2435b871b16990e2632c8a1087072d8c5a48a0d16ca0b667ee8cfa82f7106c3aa8b1c82cb3e2c1c440419f1601040b2817b05b233a41c18a99079e00cc2968fbb17a10e0e53e8ea314f50c5629683cf081a3f0216cc17b1f162ac4020816502f629dc814820989fa2ab20bdc1650b560b642038da308ea3ba47c580410412140467481e5062a05ec4aa83830d8d1d9e3b8876f0ec631747cf46c799d2227a1c1c03319d201541c183cd1af611a43f587e70f9624721c1c4f91f7614943fe87df0736144446a4209862a05ec1048f8b17ba057c59d42099f1605ec18a82d9080e3ac41c18c27123a0c5416c84071d623e2c0bd8383184e13e42d58da3006a3ba420d87c50f9e31743df877504110e0e16c840702f63e2c7588c13062a0b640b2817b1f16106c1c186c7079a13d43ec8d451e9e2bba1c1c7c50f9e1dd41c146f19f162ea21c1c31509fa1efc62e82d9080e16ac6d180351dd2106c10443159f1601045b9817b882221540b2c2d902ca05ec54f41658b560b642038da300820c5413e8b550b56101c6d1827d19d2140402a8165079a35ec2348b2317a2104427c876720962ba20b2c5ab080e368c13e8ce9006a14042088475164606d41c187c70f8a1d8c62e8f310012416c0b24383870610b218ac04105b20c540bd86f1165a057c5f646f180820b6418a817b0b56101c6d1847500aa3ac437883cd1af611a45e884110fd61f9c3e58c3f17851bc616c8ee900820c5420385ab1b4600d420d86f08fd710440dd84f909a91bc62038eb119a610b43e287cf18ba) (ReplayFast.packedGroup 6 0x12401f80630abe02bc069828d12ea267c138887310ba18544e540b5837a267a057c0630abe00fc003802b083601042d58617016a03142798513015e147c1ff85b9054a178c7b689ff0d36047c69840af89e610442d5802b1d7633943e382a50e6a04b44c889a707fe02ba062c617018a270c08284110b5600ac06883ff18de26440c58fd081a3157c28f40c58a86185c06280d1020b13ec30489ca81a300ac2088f59025e1f1c39a812d037e264475883ff132e32b44c040c58a86106c1ce89b8816b00fc024804112e902be4ff85e280c700fc02480070082018c4ba841b016a13cc23b89c50aaa0d7c36080af133d02d620d89c50aaa0d7c4cf887313861b444e54063807e01045d889c4807f01240038041007e018c0698e1b04ea01042af828d016a13ec3b98ab6816b0c545434063807e0f5400380490056106c2d58063081a13cc23b80b50a261ca475d8ce5008a1f1c3e482a50e6a1f6c66f812d011e05640bf813715220ffc0e68e3913fe127c52f4063807e386c01f80070092018c06284fb0c2e200c3048ab6818b031454f83ff083616ac01580d1025a02441528e3913fe29ba068c3ff083616ac13a83d50e6e1ce439a8cdf19021f1c721842700160f8c06882a5039a38e434d89ff1fee29ba068c6170b561de429285df0d363fdc64285c2818b031427e8a76818b29dc30b827507aa00ac2d58f4703223d6439b83e319be058c721869b00162a7c1ff81cd0bbe0a947674063807e0f542af800700920d342968e590f621e743e481911aba0d1430b8c5f0c122a0201fc0070836018c2798477007e15541af86c117622e54057c40d005633ec153873319ca0f343df85d7052900fe03184f3000e012401580af007e2ac43428ba8807f106c2d5861700220b8c0f7802b1562011420a80c5079a2f1c1ff8b3b13fe39d42ef83b50772123c330803e818b11dc279840d005617ac3948ebb0f0e1f143e48c5d03ba337c6b281c3038a2c3413982690ef902be031800700561b1c5b94063800e012402080af01a603140318dcb20120ae40a781251aca39ec29a406389f613f4278802b01a22ac42088045175209bc67d82a70e761ccc39b8d0318ba337c1778dc71042018a068cb8f16a22e1428c84b2818b012402080af01a6001c06881051b96402415c80c5029f2a7c6b287410e6a33ec5cd40c583de17ac06281259cfa2a1a082c28d1562304c5d4826f10e621642838c1e818b0f442088105018903460038049005603446e59009057204945b08f470e6631746b28a9e824b372c15c83d11cb2049453b8e7b177904961e8818281a32dcc00380490322001c0158351156102be0248007083602bc27d801101a240242aa835f17de1b445fb40d18596220a057c049000e02bc5d880d108360e74020851e81a307bc17185eb156203160158411008a12b409787c70f8a1f2439a8c5d19be04b405480ab161a046c1b18269058102be024804101a20b2c30b863110fd01260038041024a012405782d9133d02be23b84f3081a016c01582e31a5602bc3f287351e8e0312024c12508ee13cc2068007008217ac0e5814f07060f5413a80b5047e109c0238049051a1f2466f815905b602947be8d2701b2085c10a88df11d20cbc16141cb881a016c20d855513f20d7c1e583cd0d8211a47ba414f800e04940a7804105b613cc206802b1efa349c06c81b3039607b41e682d508d23eac3f2873519f622ca0f6c4f3081a00ac6728427054e1f1c7818b20829f11dc279840d00b631dc69680af0fca1cd47a48b72824b001c0158041024a053c0f68175138507b602d841b0b56185c1688c771a5a378469389d31336138c27284fd1e8e064473a82d50e721cd44dd83cd03d9053e09280070082053c173817505b613ec0208f7d1a4e372c06c820d03960a342e28c390ac62d1a173c007024a053c0208175000e04940a782db00823df46938dcb01b2085c10681cb051a17145a3818b114d053e02d8c771a5a053c27e84fb170a3fb45c7414f88360b4430b8de11a4e016c6968c770056304c0ed84e514d20b5439a83cd05cd049600380410abe04940a7828d071a0ae468c899e871b053c26d8f7d1a4e3a3c06c820d0396268c1c6899304e2158e30a818b1151136e0ba89a304e2346415c8f7d1a4e036410b820d0396229c0c58992829f2f4402d82d11a4e106c30b8de11a5a00ac2d58fed09c6076c2728e7514d20b5439b8735079a1ec43e3885b1aba26fa092c0070082053c27e84fb024a0b6c13a83d51efa349c74780d90366072c59c818b08f234ba221c52d1d12158c3ce412580b6106c2d5861705a21e946968de11a4e152c0928b711fda138c73a8b6c829f09d4003855f083601042d5814f051a110c73a84db062a0b6c02d8e8f1c7e399449188a70ac7062c58f444385b609d47be8d271d1e036410b820d0396229c0c590291661053e20d85ab0c2e0b446f08d27029e39d42718bd0829f106c16886171bc2349c2af804107c23bcc16a412584ea0f54015834d0a5a399c3da87b70f3a002c023877b0e421cc40c8824d0af2110c0ac4007800e28f2057c05b0c2e0b4469580af1a4d003627e8a0e800f04940038f3b1481001e1c48125083601042d5855f07aa09d40a7828d0ac6103427980b51d76001c004800d0f8e1f343e287631f361c843df85771cea))) (q (q (ReplayFast.packedGroup 6 0x1a023c0070b56101c06880470cbe31c2023c049000e101c08a8491083616ac24780d1198e00fc031804702fe123401280411cc2146c1b986070cba02dc2ee86fd0d1233f4050801301ae116c1e38c41079a08b40d98bd10d2a10340388a911532144c54a40b7880e3e62024c041007e001c2038115092216ac24780d1198e0a342928063008e123404e80db0cbe19942f282a5009202dc4798bc281b7001c0208407022a124424780d1198e018c1df8e6081a31e0c00340c595062ae205cc3d1017239240b08a988173299c0d68b0a80c7106c2d5840713fe1e0a023c41b0b56001c2038115091e1244246815d007e11d402080b90bc63fd42928cc70cbe1a6c730851b0c160ae41df8063008e02d473d8a9481730acc00340b784de09d45d040b582e609d40b9826f00ca2682057c86f10b2091c43e4065951601945dc4067813205bc6584049804a0f440b9826f04ea17147dd8b50807f001c020803f009205fc20d85ab0c2e101c15a81151fea1a2c2f1865f0d72174456a8067015e02d42a289b912e626dc4c7859b079a1d2205ac41b073902be249843b0a4a106c1d280330a8a372c2aa859b05720f2c1e68043075a1eb462e859712e9019e2038ff50bc6197c0b8403f800e01240bf803e8093101c422403f800e106c2d58617080e0ad408a8ff50d16178c32f86b90ba21a6c56a84750092018c249843b00ce372c80485550b360ae41e583cd008600fc2cb8c5d17da1f145c9403f807e2a82033c007080e045420d85ab0c2e0ad47fa868b0bc6197c35c85d115aa1a6c0248063073a298201fc80309461f746408cdf0f96390c75d803e80c716ac4ff848f1cc2331c28d860b0572018c208804501561d043a187db19be390c5ff872d17f1018e5508aa515460f5406d872c8093106c2d58617080e0ad408a8ff50d16178c32f86b90ba20e940248bb10a89012620385ab0c2e0ad42f181151fea197c0338e60808f00941e883ad0f66320434d85a50e5a110422385ff16160f4c53240118dc6142a003c00700920e22003c41b000e16ac062800700920104008804700c602bc80683cd0056140436980910e66269c67c81f112ea223c4c840af80220f340038403015d018e0208007009233a44e14011800e01240208011008e02d46748062816b103405a40639346213c4bb4047808e001a008c0070a020124201804118f200446748475090a120c03180b7081a06f44ce8ee30ffa374c5d7897d09ee061a05bc00700820044024850119d2100c63c8475090a120c031840d005606f429c89a480c7268c4c989d31a323a2415c89b91a4e3b8c0d98dd319a2261a024c0070b56106c06280490d52018c20680070a020124012804101a202dc05c896301f610342808025020a047c27b8a1f0f7a01144f140b980c602e4003411f93de412450341058ffa14fc29b880b112103ee4f09049140102de06880b7000e100c63c8483090a0104008841b0b560a942c18ee303ee39742558559028e005c29140b78082001c02480630022100c63c84850906258c520828d08ea016c20685ab016e3b8c3fe8a1f148e12f427b87cd0f8a340c39087bf05d20ae412b8f7c816f0104003804900c60344008840318f2258c520828d08ea016c2068a1d01f628ec25e84f70f9a1f1468187210f7e3fec1748fe3141a0ae405b40fb8c2a0f8447740d180c610340248b2a817313140bd4063809226140034049800e16ac20d8047009202e4062850100c60f341e883d515622cec62b81190e821cd467d8ba119f22b8a05cc007083616ac05c83d5059e0316309855506be0dcc2d5840307f6232c49387fc8173001c023804919d21b4c68590628093001c20180470092018c1e680af85aa31e402d81431b11018e20686d320c501260038ce90612011c369804907aa304a024c007008e0c2467485c51826009469b8e6d0e761cdc005877b0e42337c1248159026e0c2c003804106120a3402d840304c202e46c4854b0ab6036410a8cf30cda15ea023cce902f500fe55190091581004620d85ab0c2e1404201805b0f4a0b4463b801118f234b42ac8d271bc2120c73c8e5f06f614fc0f381310d45001e020803f000e2702008c617083602ba003c0111c36001c0248011081a0e0c01f8ba5000e0124008804707aa00fc5568617098a106c2d5805b05a234b46938de103661b045e18e7508ea31942068ccb084d011e1ea840d0a750046003803f018a00fc00880631e76302a008c03f155a001c01f80490022010479d83d1081a00ac4d08bb319f60a9c0bc8e6f1a2e1cec67287050016011c3bd84f904920ca407d81450eb21e341894011802231dc5ee4049800e00fc0248e1b018b03141e880d0818b011473780c501a3302c8048bec818b02940088ba480c72ae48048aa080930104003803f00923024556804102e90126024806318122ab41ea8617083616ac02d82d11a5a3fb46938de103b6138c73a8b6317fa2cbc29382de80c709d41ea802b069a14b473387b50f6e1ec43ce800b0086011c3bd87210e621f2412681590652018c16f83e70af9018e30b8bd100c6182455f406385a234b47f68d271706076c5a240498c2e106c024806307fe402455c8c27015f0b4463c8d2709c63782031caa118ee2fe2024c41b0c2e0e9400882d118ee349c6f08c2709ca1a8a01fc0070082) (ReplayFast.packedGroup 6 0x4861cd87df125502ce20e805b0d86103427b87c5016626b43df82b90a96349c26c83ca8233035443f4017802e2f42059c41d00b613dc20986c30f9a1f144d687e90f7e152c6df83cb07d6175a00bc0170dc6001c08c81210166005c27b86c3129a07bc4448227042e088c10f88dd114a231408d818709523afa0c3c6c30dc6257c49a867b08ce2492090c0170dc6001c08c81870165046636f8e0703aa349a059c0b3002e001c08c840d09ee08045224119817e2022059c017000e02cc5d6404d857e104c3618d19054e33ec787873b0e6609b41338d030fd231741758e250be63bc41bf85170a9a070c71d401797a2072c20681eb009a36b408c8017153e07c44b84017881a13dc15f812108561f1462e8ef11d3206cc6d681a5131a0acc00b4121878637fa08cc1cb009a36b40118119150a25bc01983d1097a1e3c3e34119839601340f5800702320694361840d09ee101c37185bd08561f143df8f9503e60484414411980461b8c0e5804d1b5a06940f586c309ee101c003899d02322c64090c2b3101207a467f82171b4d01360f581cb0bb62a4c361840d09ee101c15f81f508561f1c3e687c50fb61ebc68187e918ba1efc71285f31de237fc6398e990a2e0fac0e281c30002013426988550a9a1fd43fb87d7024226ac7ef8b2683eb0afc5e18331123e2c8c3e28ea918ba37fc4d341f3881a07c601383d10f0a3f020f5c00717ad07360038ab48397072c51f80230396001c60b8ba7081e1b8c4f982008397008c00384f7081a072c2ed81eb039907b64a68431125507ae27b840d04020afc0f581a908561f343e287e918ba1efc6ff8965145a0f7408041eb89ee10341008a2483d3253440c8fb68397103427b81cb09ee2eb442f8a4483cf13ec10041cd8402278a090c1210b5e0ebc34d85250f3617841528d0c83972a3c10089ec835700cc27b8685176e2b6457341a785623a820cec9bd1552386c60141999032253208cc1191a863e520c3c6e309ee1b0c285894c830723ac4ad890282f724340bcc921048623d20bac3ff000e012449a80d30dbe417c36c83210636177c31e8c9305160f6c4d78c411b0905ce56284f3157d05c64a688d909a2250a0b7c02502de1bd4377895c82df009449b86eb1265058e36f86d9063618d433c416187de3efa0aec3f51f41056617180dc829f09bc32940b58dc602d20a3c4030fa505161fc82a0826312243d040e589120392080c413020104be2018e5c825b02240fc41258c8e09aa08fc3fd09c104763718566822b0f640f9410586520472060c3b1018103ee5c68b6881db14c482a40e987b6174a072c0e908dd036e31b863b0d71034625a850e818b08c4119816f035d02ee10e8227097d02e657084d2803702d400d40679292019c4a540b7983e0f3c5fb40b589fe2e2c27b8b7a815f221444486e5110d01c64a6894b0dd224aa034c8770faa221a033c6e51299018e43b88850dda2222024c887110a1bcc43b404181da007a01fcbd3079e2f0201dc1eb125e253c374892c806322547268710804b25344a486ed1255006e16e8550802f33fc6d340078b56001c00d80250092010420381151f7a121420382b30542226c00b80d7034a3a9a012c407022a106c67485ab0c2e0ad40e6843d1cba15647d0401b803601044d4401b807e001c2038115083601042d580250092006c3b0848900760acc56888251136018c146801704763a9c10f821d041a174432080311c621a5403384df0a3e0f8447888ed11ce1bbc5ec406789d609da032cbaf09f62e92031c0d70356028201dc007007e012402088048037001c2038115004a012401f841b008200ec01e901d051a006c30a86e700c6019c34a82b31caa3a9c4e8821d043e1cac2c588f911d23c9c47b4063800e00ec01e8049007e01043b6401b808200fc003803b203a0a342038115004a012420d85ab00c60acc7fa82a10d16006c249843b079601a430682b900ca09bc13a807080cb101c08a85ab05660a8420d801b1fea1a2c249843b079601a4306829b00ca2bb437185eb11ca183c481407195162c845d98ae31f6a2ee2034c605189e4162033c0d71a750196257882d1c4d018e020803f000e00f4024876c807700940038407022a106c01d86150c261b9c53082b31fad00ee0128007080e0454031803b0036204a031c025000e101c08a8a610f05011e68784f318c900ee20d855506be0f2c34987148063178c5768ff4804b010401f80470c260a3430a8007080e0454247848d004a00ec0318f4f00ce175403284af0efe00c41e6872b0a16118c21686690f92238466f8069161a03dc5314067993a13bc0cc80d680cb1754257872b0a16118c33480af0132229c1cc88bc80c7001c01d803d008200fc0238613051a18542038115091e123420d85ab00b602744ff850f095e1dfc4e88e2d079a019c395842d0f92337c031806508c619a4018839b11d201a447087df03d1019601e848f0922123422e80e508b6310445b84c080c7069c45388c104de2d4201dc0470c2618540038407022a123401f8041009201c40ae802507a2018c152803b00ca26845418a9480cb0f4401280650a5a02e45ca406387a200940314071978e386c548406583ea3f0427984fb08222b1201dc03b033a33f2031c0b50a5a018c4d080c480c70f44012806504de2a0c54c40498176)) (q (ReplayFast.packedGroup 6 0x13cc4f18a3d05520ff46458e210a4a07e40b1823582ae29120ccc41b03b90426206820100720aac1ed805500c20e94279819907fa3b5470f83b70abe07a408482b7120e245448283d70f720caa0cccedd155a33ec39d87331a061fa462e806711a63e2c2db81991815089e27c8a0e844b13e44cc422385aa3bd4693422196821a6c6b4421b947a29142d088b8842b13cc4e042038e320de438b40a380aa028a089c3ef1c41042e58b810b022507f606481f683f30f6c02a80391c3e0fbc1e28d1b162e09740fe843503f2235a0fecc410d5907e631c854083ef10047108f4502ca03020f9c36d043507b6295828e821732d4085401b803621fa0f4c3df036226bc0f48cb5086636141f7858110c107a601c8e2107760fbc6f28d1a836301541ef85490b1223f443041098212391c04041a78d9e1c5a0d2cf510b3e066668c817b057208d457b41878a3e407a0c1c531206d05ee15582711ec105e665a88d682e30aac7bb416387b2155420d8cb3093905861ae8265057e0aac07f85250b32152c3fc8807101a1cd43a38d08829f0f7481140d78f9a035c3e2413f946a029c4f3413b85522abc0ab8c16824b0aa4298815682370afc3fc41198a1a011c43f4115806a0f7405e85fc81f30aa456740db90c23e2c0608e2081af039c68187e920d1034639d87e91a061ccc55190691801031e1fe83df00720edc22888610a7a09f420e8d731f1102c61548d9680e31434023811880d30aa4286804710ad019e15585a1057e105c07f835d18e60d847788d0d0be2094c28a804b06ce38ea01ecac70781009624c8cd6802702c40098025007a019c258889c80cf1b8c285802589ee21fc00980b1007a0094033901d1d36034c08a889d083a3d6a033c6e30b1e39fc3ff889c80c70ffc7a280c1208500f600980b10dc6019c031803d0bba3274277821f01a100f601e83bd0962142a031c0670dc6144403380070dc6004c40c80b1074a018c3618889044e087c1118217126e231445288dd065e046c28581ef01f1018e0348067000e1b8c009881900221acc25a84b10cee018a034c067002602c403480710962410a038c6e30a16019a034c067042e089c00386e30026206401280d30a161acc2548677051a060c693841d029e10bc0d88bbf04be1582033c00709ee031c36186e3004a019c0908b5e80cf001c27b80c70d861b1443f86e30026206401280b100d21acc03380c30cee05bc55a821d042a088418888bf02e223644508921162e070407b8da70e022b5a033c6e31c2a019c4a4816f0a6e08541108291128a236445088f50ade046c5df812513b101a600384f7004a004c371881910fe031c36181ef0d8a036c0338061018638544a4816f043a085411085b305c20c4445f88d91142157448d892101ee046c19a894704aa1d5c09d40678dc638544a4816f042a08842d9829111b222842ae88f502360cd44a3856904a638ec2a740138162019c00384f700261b0c06380250dc601c428880b107fe1b8c003806903e6142a034c6e301ae1b7c2188321063601a414580c90d2a23ac47f86f3120101c6371851101620ffc3718007002207cc09f401389ee1b8c003807100261442034c6e30092058c0344013800e02c427b802500e20ffc3718013007a00440d28dad048a0a3406b86df20be07d419085df18fe324c1d8828317d5004e00380b109ee009403883ff0dc60044009813f81ae10c40fa841d02e9035e49a8227015d01c6371894b018e01c43728c4b1291019e2d88bc4804b02c4717802509ee1b8c00380670d8614440634067804a1b8c00380671032144427b887f01ae04fc35986e30ced035e27b887f0dc6035c09fc16f05f60bf448688f50622061a06bc69b0eba12dc1a4892b11422d7c0bd8be080cf001c058802509ee1b8c28886e3018e01c436080670686035c0f64025816238bc01286c309ee04fa009c0b107fe1b8c0038c91199e19fc33b824502c20c7c18e8639002611cc4b083ca818f1b8c4a684311032031a09fc1ef01620e94371800702f2066440c8889043e088c10b8227118a229446e8937065e046c00880f9892a12c44a080f9027e0c5a0ccc00702f202c41ff86e303d207cc0d3819883e7058c7168ccf1112087c4ab41e9800e00440bc41999112089c49a41798dc607a40cc80d680e31b8c0384025804a157c0f940258562009206bc6e310fe0bec038c071018f058c1574025816213dc1ff86e3000e3a840f981f701ae1acc01284b5096219dc0638063909a018c11283111096043c43880f71605031e06380cf1366386c54e402587fe1b8c75081f70d66243443f8025070e0c441cb8178804b1b8c33b802481af001c05884f707fe1b8c75081f70a161b8c43f8e7115da1a3c82c82f305e2035c01241f787fe3eb20f9c0b11c5e001c60e41ed86ee1d7429f85e0830f090c490417b83fa20aa06bccc302f5009e01383d11f8102c60c38bd08143067c24384031ef2028467f80d70d7e02c476041e98dc607b44a6837d1032381c15784590601061e2ed818705c613dc00b81e883e31b8c2878120830f13dc0f8818703e507d682f86d90d260fea0f9c1f10d86005c2ed84f70dc6001c28881f282031f343e287e90f7e04020f9c6e320760afc53941f1802e001c5af41e98dc61444371812083ab103410141cb8b461ada0c3c0b311a1) (ReplayFast.packedGroup 6 0x8400f8089004e2f4420680a700a224743e38cdd01ce215455840519b5a29da00fcbd917a201a401380a7011236b400f81bb1d72002c0008051014e007c27c80ab102d014648e87c70f5e1ddc66e84f902b614c44a288db075e0aa4125824f0c36172c13680fd1185007e0798dad081a02b421587c518ba3a8c5b98f8b003e17247788b76803f0f7402a80351b5a121c0cf8d071b8a007c0288b1701d610cc39f8d8507ee154c07b87e3054606e40a040f79f160d541a98e3d0c820a1c33986af03ae0cb438840ad9b5a13c40568b730a623e2c12640f39b5a28bc12240ad881a14a41e78fe5118e1f1c3e280010f5e31741d480a908821be42e4408997a2029c04480f301ee278c5e8808901e603dc0349017081a089c0c3842b0f8a317450781bb01563a7c0568dcf12d903de20682ab005a08dc7bb822481e7029c0448bd101e6278c206802d046e13e453b40f38112405c5e8806901e6089c0c18f8b141e02ac52240f3881a0aac016829d108e13e41e6818302c23e2c5bb408981122f4405380f3081a278c0b8897481e7022405389e30552208c01680910e76200455880e79e563e2c55a40bf82c23092058ca59190e27ea044cbd1014e009c03480891f0202c2044c0bf00c2103415b80e7055221a4284890d0112233c675820d042622bc44c80f3061e241407b8aea81e733ac01b8e81003a2c5c095890b06f6132448b4089811210340e084c714063bfc4118b3b1f162cfa073c8550bee291c2978c24817f066c2438a2b056e0aa443480bf119e085c5ec82a9056e3dcc29883cd121e1f0c2a3851b0c7e11cc6c240bf8366369c07980e7197a245c26880be81cf06cc6d38509121a132c05fcb17121501c62d08618808b056c15b890e804f01a40138bf3004e3034053802700d22f440388045041e095475d4045814e009c559807117a213cc01380451f162dd461080ab8ce22342038cbd1004e01a403880a71566083c0d689c680e301c45e8802700d20324022809d80aa0f746ac8461032a21ea038c02717a20b64521404597f6306a013c06902ae2fb45e8815700d2009c022891f0f8a01c405580bf013a2fd205fc47709e6039a055c91f0f8a1efc62e8477081a2a4405580fa80e302fc279828d00e209bc28688f4817f02fc08a891f0f8a11dc2068f8b152203ee0968bca817f02fc05e8118817f2a4448f87c70eee1f140ad847709e6103409680bf0b6e106c0ee81bb0a1a03ec4a240bf96d6300c05cceb90552058a038c28d02b607b2022cbd108ee13cc0ab8069004e247c3e68d03008a02e454880bf00e23df441d8839057225fc2e089bc817311dc27980c9107620e44bf80b902bb04547c58aa8817303240ae404597a2055c034802703322f4448f87c508ee103409687bf18ba01a40228bf5015711dc279840d0b6e37342aa841b0572181c2cb86c1008602e2022c91f0f8a11dc206812d014a3174279828d033a056c2db841b03da09bc02288fb11ea20fc055830d057216fc30682150df6240210ace1b180907b60f689ba833311dc48f87c501921034096815d1f162fd20aec15b01da22020abc15d02ae2e5c4e0415782ba029c5e8802700d2085420682a90a6221540ab8f8b049210ac56787c70f8a2af45c08cdd0f5e31743df81bb10d6172c77d856d07d6193c15d870d09ad055e5be8ab909f224740dd886b02ae1f141f5859f033230ba10ac0c90306077e7c58aad024a303a0aec02117a201a40ae82151f16247c3e38cdd03bd0856279815b0a6214344a2415d804e2f4423b84f300d2032402a818307ba3e2c6ac8461073e20e443d897f1b29036635d8886813b16dc16d8dcc80e302fc04e87ec80b71c641b7870e804f009c034805b014e01c406c8a4d13ca3dec0ab81a9149e3e2c52540d980e2016c053802717a210340348477123e1f1410a815d01b108561e68f7282bb3e2c11d40d982b614c4429893a80e3016c0138bd1081a0aac411802d0c8608dc39d873309e6340c3f48c5d014e01c4069caad00ce303a038cf8b1815016e03480d91449009e5e8840d00d2102402d80a71f0208540388a4d004e25aa02dc06917a2016c06988391076036451989e112ce0aa413788b9008a386c8328c610b3e28dc15c8dcd147103665e8806902b9016e206841d00b6057451d8a3312ce0aa413784f308ee247c3e687c51a061efc17782e906fa0ae46938f7d044606cc06c84d712461b0447a87170b2a0a320aec40d040213cc5f6407180e2247c3e287bf10720e7c45c859f09e610340f78187043621fc23b841b0aaa368c303815d0d821c1c37d86ff09ae21dc44386451109085620682ab005a3ddc10a82368487090c09642558f8a31745ba89c71d3e2aca034c06917a9094e27984f916fd07de7ab8d1a80d30084034840117a238640fb8f45019214940fc8f8b049a03e45eb424d89f229dc3a78b76849313cc27c8b810e9e29e2122c5c903ca2142121c361099e3bc2073c50d1082210c7d2406981ce008403480d500e20ff406d81f880d3008412180e700d1090e1fe80c71c3d04e667d873b10020aac1388d190a560bbc2e581390ae908fe138852b200d058e138852b0016000412540e797a2008415480e682133cf40bc40e783f23e2c0848edd02c6103421587cd0f8a340c3f489e3148a41a4073423b93c604b4522416387b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2aac01481c112f501be55b802d055625ec1e680b71f1602fa034c003026a01a45188e9513c610444fb8c8714823e2c035c125148901a6001806917820aac74a88230c861cec400806f090210646aa806b083201542838e9515620f742198f8b078e11c455a8557044101ae24084191aaa015415586430e66317439d87e91a0600b4411850712f60f341e283c708e211b405885570aa6344c6b4806b173102c60338c1d0da21eac2db83050c1901be0dc83dd1f162ab40b08c0e80d32f5409a80031d2a01a45238bf700c2208c03785f707ba02fc55b406f90462bfc0768de680d3000c2838495026a11842048e95083201a4518806f016212340e78f67087e3e4c1ee8d5509da1a442388aa7050e155c2a98d1318b60c9c6b486410cea198c1a540b18832141c429806f091a073c6f484ed1ac21b0421480b10f8e1f343d787e91c920d84531406f892a06bc3d489cf117501a628384951d2a0aac03781c507ba01a40e3c2ab073e190c39d87330e6a20043e3849717ad071615581c312b2024c39a87c7153e0aac14483cd00d1070e4118bd280df107c6f487a90126209c39d806f06fa1e2209ac135172907061e680b702c23e2c60341bd90a63dca09acbd917aa289c0018135029a26bc1328e9502d22a4c1ae8bd6827b14c402241358006141c0a681ef026a289c5ea80ef098a0184155813c8373208c605413d856e243409e88988363290c60d8be3156504d60018507195a0adc5ea8135121a289c5e08b2510460a645e94041878a2b1c020405387ba2b940298aa70daa0e2c2c4871681ef141c0648035194a053465681a101ee0fbc1f883f3046608ac6aa839103a60c9c7018db304b2096c1e584e50fa209ec7bf870f0c6a17a20cdc3dd08662a9c238846d0317154c2ab8d1309860b32018c6d5006105a628383db02d2017c0a68c5b0a0a07620c4c3fd023e0eda0b4cf8b0da2015428383db135e35ec02f8f8708e2344a0b1c1b1195d01be2db806f1a9d000e079800302af0324404400381e6001c001815700c60424085810f148d055e00180f3000e055c0b18baf021e018a0b1ce9b000e3b74031810f183e30947fe8ab682af03cc001810b01e6000c0038109829a0422087c27d07fe3a6c28486b1167a02ec10c8c45135d042e1ff80391d360f6c7108f450a7e028c231410987fe3a6c1ed8e211e8a26bc02a84550a6e310c1e48077012b0c945794009947a27dc279866e8007289c001814f172a03cc0048003000e0254489810b02122fba085c0b70379042620180c3021e14243588fb7165a2bc4658847b0366334204ac0f30012100c001800702ae0254207840d1d1230da04ac0f3000e000c004840302ae00b47e089b51e41002600180f3000e00245d7810b17362e9c016881f01f60eac3d887c9174a2eb42798fee8013030c00380950216002420e8d3f031206bc42640098012042204ac72b059100260618f7d05720b6468c8c0a800703cc004840300062ebc28486b11f6e025410381a302c62e7c36d8b191b4a2b720b1c20702fe2e9c28484030d623edc3a68733150e223c58d4095973603ec00381c101f6103404a4003801205a40b18bef01e6001c004816902c62a7c5fb8bf5057e081c0bf819b024e000c596416397a203cc206839f0abe021c003818b156e309415f82a719f60804787873b0e6609b41338d030fd231741758ef106b6131c26681c302c5062e20185090d62081c7db817f15261d34399888f164905a60798009000e06e407981690315070604a819d88222f920c5cc13155e30641e784110a1202520b4c0f3081a05a40bf874d0e6a1f1c7f28bd282d3001c0b881691592307a0b4c509167a1e9c04a87c307ea202c1e68f82801300240b48ba7173600b45d28a8708ee13cc82e805507ba2b7c40a8037029a20443338b1a830f2e940168fd1030e126a0b4c00901e62e6c0038ba915922eb2004c0f3000e07bc0ce81c117de157c6048aaf182e104415f82a719f60804787873b0e6609b41338d030fd2317462c82eb1de231cc1ad800900961d2c3cd88350ed61fdc0e3847903163ccc0b485a7066e15342fa4199955e066460b41c183822fba084cc131812042457e41c198262b2460b41b9953e06b65f88ffd17e9067616c8bce83333c3c13281d6830f053401b81c882e71d6c5564171956a06a460e415781860f3476482d5083a3df4658875f028635d2087c509018605346c781a318762cf43d3822b07160e4420e81431eae0fa2085c04f018600dc0a68d8f083a3df4658868704b2074419c8d131dae0844087810b209e310c1e5414184e2070478c4103805a055c0b88b0f185a2b1467d81410326111c6f387330e6e091c62e8751020505c61cf840f010e33ec0a082010e761ccc136826709e61fa462e8abf18e63bc415f804b038a131c26681638f361e542fa87f70f81055e61a8c3d17be2c420a0c40f04023c3c0b9412b92b22f0a08cc5f50be60c6428b87f30a9904261e78e5881fb0e5410140fb81c22e6a07bc0c90342053419f40db9bfa01541ed80391f16036c1f78109078903ce00f8b9481d73e2c2978bac81c71bc45d640ad81c600dc0a68f5f0f2102ae68187e918ba019a044c2ab1e3501a654f8af117ea03fc1ae8161005237cc5f8405189f22d8200fc01f00d22f0200fc01f17a9009e27c80aa803f) (ReplayFast.packedGroup 6 0xc40168643046e1cec77788d2806300c44f240ad803a053401b80031f160f740578587154e106451382d903310076036815b056e000c31385b701561b8c204814d006e03bc0f780ad1b46051400e80eb041a087c10e80f702220cf40d885311222242444b8649119903de149843708ca124c22f86d10cb61c4a075ce9708d6043200bc017046d02b600186270b6e10240cb8da3091e02b206fc0550ad5034e77c828a8177106455340af806e05340eb40ab8c5a001c31540658e7602ac3994029814e001c1e68f7d05aa3b2465882d31ce500960c98ec6802f14c401289788007000c01480bb002e0ffc8218f450a7e019413e8451015e037a032c0f7002f00a4001801708320cec01481570176287c05d8b9b0176000c3718029002e019474a8007174a2a1c5d68ac908222ea44f8818715bd02ee01480ff1f72000c37180eb00523a6c07f80d32086114413e800700c63b740fe80bb0d5638ca07fc0eb01ef00a41ff8f45000e042c0a68109135e10640fb40bb87fe1b8c05d817481d700a4001801708320cec0148157000600a400b800701d6289c2078e9501ee079c55640f781ee21cc5f640f7883221cc076c02d057e103c0d482a70d0a33ec605873b07ba03b2075ce95156a29144398c0e81bf004c5d3409d806e0534021405389f6014a021c2a700863b9a014c09d17560274014800301be0ff476e81fd1c3e03dc52140df8006027406f802881a70f6c06940df83fa290c76e8ab310be13ec60640d3993201244d7409d805207f404e8a1f0052034c1fe809d1e8a14941568e1f1f163da439d88011d9a2eb2069c09d143e027400186e300ca00a476e82ad00560a74544869f00560ab47b48d330b450276014809d01a60aa41fe8f450a4a3b7470f8f8b046a278a06cc54b154d034e04e800300523b741548a3d07b611fc20889e2813b000c04e8028815f10641b5409d855600e40158cfb05ea094439d8801013a0ff476e83db1e8a387c2928f8b1d9a02dc09d409d83de3b7405783db1f160272057ccfb0e66317439d87e91a0600ac17a80d2813b00ac17a8e1f07de2a9c2a58cfb0e761c8468181391815012601c81628053000c01480af1cee01240148dad01922acc04e80b0809300a40018049015f36b406486e3023a0362024cdad019200d4371818300aa2b947c583dd1ab221e4230887b074e220482885910d6a3cf402480af083227d2014c029175600a45cd8029143e39dc01480eb01f614c430087b10f920a2454340298052000c5218bf31cee037c07bcab30822080420883dd1f1613dc6108c15054e33ec15f84190e7603b65538d030fd2152c17586ef0be9037e55980b18352306a047c2bf0201014e2078200808b04042154031824a293a014c029144a00c401483dd1f16053c5e58161152100c60148bc901da0112014c031005239dc5138a93005a25ec1e68161102d00c609e8029855a289a001c02903fa00a400180c9101236b40648c110d76308c7f48886800700a406488090006141c01480c9006a10640298bc1000600a46d680f70192118443d8183032900a60018029006201d652380071d2a2adc20c8baf098a01d45d78c2505120afc1538da080eb0f34553854b184a0afc20882a719f63c3c39d873304da340c3f48c5d05d617d42f88ef118e60d6c2d490668063000c014800700ea00c4014800700063a5420c808f143e0cec07d8bad1ec61f1c39a87af150e02c440f886315ba06fc5ce40b1995a03ec14487c70e6a2e6c5d28f8f163500c60018029000e00c403ac3ff1e8a10640318d1b021e3d5c085814d135d00c60018029011e00c474a8a31169e278a018c0b1000600a40478419000e00c403a40b1800600a404780b110a628c2058c029000e000c01880b0811f1064283819a80eb3a5403a8a9f05121f1c39a8bf5057e1d4c6d08001054a023c0bf85cf025501d674a8a930a0600b4283841117ae0afc7b182ed1f8232dc3e387cd054a14940d987350fd2238c2f0874d09da1bf437b817f0d822654117822d0bea01d43f840b180aa10642838e95079a2a9c1e2847108da062c05888b5153d02c603782bf01623ff45f840b18a0e0f3c57f833b08c2302c0c984471176246443d821d1aae1d7c18d86d50c6e19f438b406f97ea0f3c60e4031800600a400380311d2a213c55a8f051ec500c60a6803700aa000c20c8029079a2a9c04083c504b611c42368d1300de3c442a98589006101be001805508320f341e2847100522a9c01b814d0102096c689846d000e32b42838e95158e310c7c386370daa326c6ab87191e16059a021c3cd057e33ec647873304ca3174040804318e500a60148bab005204d40018a1f175e1064037816907b614146aa841900aa0f6c1e284711a3602fc5d680df175101be0378bad0a5e2e6a037ce950bd62a1c56f8b9b1fe2038a014c135000600a40378a43184610641ed8055078a11c468d85051d2a05a46aa80bf156630847fe8c1a80df289c0018135005201bc74a8a9280df2f6401c841907b6346c2a5806f0162022439d87e902d2046c05b40bf8aae0a1c62d89ae816f10640c48c0e816310641ed803902d202c415580ff057e0d740b085251b2615c46458b0481630624584406f8832346c2a58aeb037e1cec3f4816900d3046c5eb402997aa04d40018e9500d2291c155806f15f2)) (q (ReplayFast.packedGroup 6 0x1445f740d3880a3522068c4fd16ed03260038c0e818727dc2238a3c817f01b44c140bb88321204236843f01ca139c0f184e88167101c24587830d323b02058c07701e500663928401033e1f8c21c8f151e86137400c8152815f001c5ea40ad844e28fa04ec6b10c4601ea04dc40f06ad00561ec83fd0832047c77083b7022e00540988dc0812f094c61440918b423674688864d0d3a1e0203bc0b30b99006e31380f30dc6006a008c0f3002221fa00ec411003901b662e81bb00ee01b203dc5b11b6101de79f856c80eb168423c840f11a225fc3e387c507460e843ed8ddb094632ec350869d0c6501b623b8fa280d70ac482c40579ed21cd43e3873b100214ac41e8c3e80a7001c5fa401b8156143c00d4049809e0bdc0f9807a808b013c0ed89511435000e5ca804500120f6c02a800307fa09f4645805300ae388403580ab08a2030459e8537043234746218d1b1b0a113420c8094808b00241ed805500920114035c00907b600e400186270c5200bc4d7814b00be15fc05f8f4507760fbc1f884331aaa32d202fc3db00aa346c6c2844d022501260048003000e3e2c20d80ab1a3617e42fd80490836346c2ac86e300aa0f6c6bd805f1f1617ac0fe81ef02ca07e403682b71c1a13142838de908e22f343d481af1a26084c45888ab115a222c1b286cb065e20ba024c3db00aa053468e804900be3e2c68f841b1a3615640fe81f91c1a35e42838bcd04f209ec6a7406588323b8202bc3fd1c4211441ed8c8b00aa00bc2bf89af1b0a052c03b405380120ff4710845108ae09f46b640459d360ffc0858f45029a042429b8d1d0832310c68d402f8b0e163468d83ef1e8900260048b94805303ec76c401d881e2a3a00bc40d033900260048dad144e005c11e80c3009e341474a80091b5a000c00e802912263df40a7841d19620b4c0558c7b03a2316c67985090d62121468985830dc230ec389802f068e3bdc7904029802e08f40618e950012000c7be814f083a0b4c055805718b614241c8823302fe1d34014873517a21f1c0b6401d802e030c0278d050006053c3134017808a002400b8dad1461005e00b80450012000c6d680651f72244c029861f0b06007401780910e6a1f1c4f9842a80cb000c0048017008a014c3148dad09762fcc54f86e307ba36b400e802f01221cec3f4806508322a9c2a5806782362fd2032c73318ba1cec3f4880108222fd409685c706c23bc426780d080a7000c0048dad002e011405586270a121ac42018fb91f6e244c2c1805313c228e45008a37146a0afc0a04053824e2a7c6d68ee700de027401785bb01221ccc7fe806717fd011600b800900060194029806b1b5a278c1ee861f1f7236b46b08a45057e291c0228a3e80d7002400b80651b5a03aa029cdad00a6278a00ec3dd015e00742c380ba80cb000c032806b0c3e00247dc801719f61cd43e3809700ea234454b8ab6812f27cc42f407595860754565406b805a33ec39b87b10dae2f4a033c88f1651019600b8bd70a5e2f5200ec3dd00aa00dc0a681a3102a02bc7408587162e361200bcf8b001236b400b8a31002e2a7c00380091b5a12ec01f8ee6802f00246d68f8b000e01b400b801d13d606a452b401d8162025c45a871e802f070c0de40098012032401a8e550006005c02780090192341408a8626802f002406480351caa2a4c5e08009019200d400180171f160f745728587154e10645ea8bd103be01945eb40178012000c05586270b6e00d4064841101be0f3421487cd1a06005c7b989d50709005e01a80c901be0f3420d841100aa05340d08d8d01e2026c13282a505d20bbc15c837d045208cc283870319d6034a004c009002e030c7be814f057228c468c8bf08013005c74a80c3014e001c00489d7029e00a44648a3c8013005c05380071d2a030c001801d0e46053c0148009018632c40e8804f083a34fc0a78f7d1d2a00dc0a68ff304b237b403382bd0795019e2d885210aba18ec82983fb0bb20dc2004c009147d007600b8e950186053c20e8d3f00520b642218c12802f005c00e8bec80cb104448f8477025a1f1200ec0171462005c54f8003002e007403281ad0c3e21cc03a872b10bd019600e801717e600ac155809100971cec3998d030fd231740338bf4803b3e2c00b800717e606945f84017802e007451e404589ee011200ec017155a000c03580650c3e03bc2af8017003a02b40258c0f083203b2025c0ff054e0afc208802d0c860a7439d87331a061fa462e8c8f05d63434639826706fe1bbc025811881ff06ac615406581de005c556802d181a019460740ef9f1601ae0b98017802e289a029c06b1485005e00b800300a6187c003855f003a02b427d80ef01ef111c34640ef88960802056c007003a01d40814065855601940484053802e3e2c0e38bd4802f007400b800702e2010e2078f64802f005c5668ab0802f104401680b10556005a00ec053147a014c5568053003a001c0a680370086303a029ca2700060074056861f000e03bc55a8053156d03be001861f000e053401b82d9033221cc03a40ad803a001c05680eb9ac22caa056c01d000e1b4c0a68037005a05c4176804311690076036814d003a000c01b80550b2606c4001814d003a00dc02a859300630adc0ad8340803b000c00e80ad1f160f74057806d0b0e3034553840b0832) (ReplayFast.packedGroup 6 0x100406a40159f160552002c0050042008c00a400580423a6c00283fd00720f6c02a8ed504fa38847a28063005e16b422885371c661aac01e800301aa006400f89af1eae361404a805e807b3d1429b80631c423a6c067801f135e0bfc17c85e4803f0f6c01c801f007a1954094831d0aba017a01ecd8501e2324a00cc3fd08321a2c02083fb0d2e0062017c41d01be0eca00ac00502aa0ff47108f450182114422b800304fa00f400a8d7303d200bc07986e3073614440b78e3d1032381c25f8099053d00f60108003018e035200fcac71e2615ca00dc2ab0125005e13f80d6800b008401c83db007a001474d83b301ca007c5ac801f17c200f400f80171812009c54a4017802e007c5d24005803e039400b803d000a30c46148b7f00360114058401b81ca00f400b801f000a30c400d8bb516fe30a455d80d5094a00bc62e80f30f8a173200fc03d002e039401083db0072007c046805b1d36018c1d980d480b7016c00f80e5002e00f40028b8701362d4c129820080b700f401083db007201ec00f80e5007a001404d80cc803f00f401083db0072016c00f8e9b0766008402d801f00c6039400b80d50072416c02d801f0042410c01e844100d5007e0728017007a001401083db170e285c5a98b9104a6386401788d1003e023c53f405b807a00841ed803900b601ee74d83b30042039401c904300c6005c06a803d08823a9c0bf806b9f8a2f4202dc4fd01ca005c01e800500d6016c52e406b807a005c0728005004201ac70c80450162294a035c03d01ca13f400b801b01aa016e01781f101e500f6072800500b6303402d80e5000a2dd402d80e5000a3084048803d00b700841ed805508320f1423680fa807b039401080ed000a290a00bc02101de03940028017007a01ac5bf403d804203bc035807b002e008407780e5000a30c401e802118da2aec61481bb012e0f6c02a82851a3a00ac09b80b508fa203c5a18b07143620540a480f5047214340f4805f06ea016c619407b81b6005e01080ef002e01ae1ed83ff19de14fc29b8063208601540748e9b00720ac405180b70c82361465a8d1d05e20bfc035868f00f5005e00b80e5000a2dd200bc02101de021c63680170199016e193857f0a7a0e3c02d81a70d79021e01080d1148a03bc01080d101ca206c6368017000a0f6c02a80ff142e284c74d80e92086018c1ff844119de10ac3e387db0b5e1a6c03d82b105fe02dc04340ff81de00840688c6d13be3f6c3e2806d147d03be01083db00aa10641e2846d01f603940028c2101de00841ed805508320f1423680e5000a03ec60640ef81de00841ed805508320f1423680e5000a03ec5ba40ef812203ba07dc3ff0216122c1b440ef81ca001401083db00aa10641e2846d01a203bc2998a4281e30c7409140ef80420f6c0688cef07fe290a072c02107b6015401c800318d6033c6f18d591bbe0c8c190805f1926310c69e88d68037006c01040db804228a4068c3db01961dfc0608724816f14844368c92807b01541ed80391c3e0fbc68d803d078902d602a83db1c11024e69487350f8e13f421583e307ca03c2002c0050bb5024620780cc801f022478840058b7a00841718005001e024c1718091000a16f401083db0efe00bc29280f3016a03e2048c00f000a0b8c2de80210122024e06a801b81b6006a048c005001e005c17185bd00420f6c3bf87250a4a110401780f30dc602d4287809102422e02048c3330d3e3d4c15287c709de1f6c253402f80420f6c392877f00aa189c017857f010f347465a8d84801f001417185bd0042015420e8e19008a03cc007840f081a1c8c4eb8b8905560e02007c0050b7a0b8c02280f3016a080400285bd05c6011407980211c32003c5278a1100ee2922022c02107b63b2431780550c4e1e5c022400f8552008470c881b05c60f6c764862f0b7a0154043827f159e03cc2928797001d021e171802107b6386440d842b0f8a1efc3e68d031d9218bc2de80551432295411182b903fe0ba407982650c4e01162bf800f82f23472002c2a9004200e41ed82e301da16f400780d5000a103c0228087016d02260f082d71a4d021e20780d101f5011601080ed05c616f400780d501ca0012007c02100720f6c20c80ed00aa0f142388d1b1bfa377c79e8cf502a21e5c46b8c51020e05f4505884c800b0aa4010841901da0154007800d000a2dbc0108055083200e41ed80ed001e00340028d1b0a96131405b8087031a2c4c0228afa810f168427f80931b3a1cec40087e90b8e17bc2f8864d06ca1a043528dee800b008478380ef000a011424681db08422b6c15c861d011100162d08087162a2c4c6fd84790e663e946ec8ddb000a0e8c1d08090801b003451e400f840200840768a3d0042106421587cd0fd21f1c3b18cdd1a36152c262805501fe28642d0827f0b8e17bc2f8869d06ca1b2415c88331b8610843cf81b3162a0d3c3b28479001e05aa07fc02107b6106421587cd0fd21f1c3ed80551a36152c52285a1159e17c429282b911ae10842208d6f140503ee20783e507c62ddc078c021007234a40c8844e81df3c1c5bb40ed87b6015420c83c508da346c200877f0e4a146c3328ee10c8101d60c2807481171f343e287e918ba090a03ac40f0b42022c03a81b71bb103ae1048a7681cb103c52240df9d92010464a842080a3))) (q (q (ReplayFast.packedGroup 6 0x1541ee83c70aae00040028009019e0a143108085070e0b1c1834017802e1cbc022801788220084000800500123ba4014801710a6033c02a802f006e053401e844500ba0a041c3823109e21da4212402f80660014010800100123ba4067841108c2030c1d587b10f92109427889310c460e4c49c8cab019e01e403980c500d500a67dc8000802f001401080090f2600065ea80210002005c0388e7700523e2c2978ab48053000403880211cee005c4e4400f88e2003a00ecc6d1735006e0028021169231b453a4017804200a47c580a50002005c1558411003a00b411b83030e76340c3998c5d005e007c27c8847079a0234171800301aa305c20c8aa7056e006a017c02100523e2c00b801d00420b8c001812516ed00a60008017003a029404682e30042000c06a82ab000a00c200fc2bf1de207ec175401d8002005c171802100061044002804519f6080400e8f8b009500762088005003e2fc200bc0010042008c00b80291f1614bc00e40298002038440e40178042008c0008005002e3e2c5d186030e15005e0028029174100460f7800500a100060248021000600e4008800100ae01640178e77002e24743e38cdd01cd0166010811514ed015e0248b94805f008408a800b800a2a7a000c021002200e40248017005e1044030805709f206ec75c842b001600043e387c50f9e33743bb87af18ba1efc3ba856d172a0aa42988449049e092c77d83eb05ca1fac082820a80af00840088f8b0092000c5bb8021002200e40248017005e0294001805b0042012403e402f882200140108f8b005e01bc27c842b17961f142088005011601b45ce402f80423e2c208800500de13e42158bcb000a00843e2841100c2022c3fd802e802f005c5e84049804200e40658065002100e60088017000a008400a8e770046000c01c89db13ba04fc48e8f8b0f8e3ffc4f64039802e004400a8023009200e402b80271729015e0108003024a2822024c02114423e2c0928a54807300e401040418aae0b1413140399f162912008c017002200e40108e7700822a640118bd1008214c420680331f820f34024891d0f8a015c5ca8bdd004e13d420d8bea80af01040108023000639dc5e88049123a1f1c3d78efb088233742988495080a03742e5869b200a0794558891d0f8e1ebc77d853119ba172c327886b07d613e456787c50f7e3174206800502b606ec46d856d09ae02ac1b286e30e190126010800316e501065e8840d0046008473b83cf127e021a01ec9b1004100e600881bd0022214c01086831cee008c01e89dc805f00846d68005145e327c58c8181111d004600b85db002a00841718003000a056c017840d0082011c286842b0f8a1efc01c804f017a004443e862706b2108c7298f8d08ee06cc2fd8ae109a900e601082e3000601040238049005e103421587c70eee00e2024c02105c601ea020c021006a0b8c0018005080a010405e8fcd013e36ac02c80490c4e03cc2da8876808300bc01082e3000600145b08bf1153e247475c87c7001600043bb823e8073001454880b9178d00be0028bee802f008c01c802f002e029c01f85db0082106401083dd00aa0f1c2a58f8b09fa015c55a853101f1015e2088c3f0f9a1fa403440418bb6008c01c802f002e029c0ef8020807f008c010800316ad005e0108063002e045400a40178042000c02f84c5000a010400b803f00aa10647c583dd078e152c02b815d11a21f1400280210f7601d45364057800a104421587cd0fd2019a01fc005004229d402a84191f160f7420883c716d610ac2a5803e802f008400289e108223e2c154842b002e28e201fcfa7023500be01180710072001401f802100060014017808f1ee62d2c4e6841100ad023e0538659010f008400181a914ed01f60018b4a805f00bc7b98bb2805f3dcc017902880f7000c0224071800a2f02037c0050042000c5b0406b88320154222823109d20e1c238828080cb00d403e4063800a2fb202fc0051a41015e8088f2e8073120401c841f01a6015c00a80a7007200847c588530d0600f47b989dc80af00844c48021007200547c5868310a6008463689e3007b00cc7e340398032008c01c803d00ae029c00e8b77156a104401082a9080a120420c83fb0b3e017c219846d06d6112430c880108821f3421584f1204e1fba02fc0050a6201bc792401d814e008400e8033118e038a02bc00517e900f62028481007a029c20c8b9500b6015c06e853100e22b3c22084f109fe01946ba80bb0972400c55b40578042037454d8057079a036202dc12514ed00f60028021007a106408a83dd154e152c0208159008a2a7c02bc40f057e046c40687e90f161d1c3e682eb0e8a3bc2022c00516c101060028b9a807b00845ca8297000a056454f8005057e00fc20780051bea21d47098565178d00e60118a45002a029c4f18125143d006e06e853110d215fc4324019804200140118008802b28c4002c005015e006401080050046000c7c58015007a010400d803916e5010600a80210032008c00180050bd6038c02b8b4a807b00540108023000605da01ccf5107ca080200ac021000a001c00a8bce805f008400190311699006601080191c32289a00fccfb0e66317439d8d03055605ec138800b05de07ec0544019800a008420d8d1b0ab23e2c1ed80230006001c01c81650dba) (ReplayFast.packedGroup 5 0x6c20e85b11a7231ec5b2892704021474393400d801a002c2078009002607bc2ed80eb0401004e0048021002e008402a80150012000414282b1007229dc00a8021050a000431083dd019e0904042400d8016103c006801909f20804006800900262a1a00cc00d0042002400b8013898a000420180150012188404e8013156d003600080091f722aba005c0310066002c01b8021006231b4001804f081e0054000800d005e00f4286842b0f8e1f143ed87bf147a28fc1ee8d4500ee088c76489f7148e0b5c2ab88150c3e00642c480fc807b00bc01b8021006231b4001800d0016013c207801508561f1c3e687db0fd228f41ee8ec90a96003c06189f71ade063c2508a0307d636f4210400f802a008420e800f086500de010803100021e6401b8021006231b4001840f002a000401480ad08561f143df841d086611a451f8c7b2002121c5014037804200c46368003002a0454507403180122a4a00bc00314ed00560008007002e307400b8037002a00c40008007004231b41e78e89175900c600b8030806f005c00a80358002001c0198a44802b005c00481cd0001002e0108001002a1e64005403380021e64010400b8012002a013c0050c4900960648000804700040038d22801300240f58000803f000400387e08013008c0048411004e0094019802d1126007c5d24033804a009c011800908220014015801f11262e72012c027004600240198025082207bc023842b0f8a2e940368ba68067000451384070012008c0138033006e2b242d8803502be3d9c59240358002008401a8ea702fe16c4203841118160f7402a84191ece0f1c76080b3166e161c23a861f036a1d9c0408c11026e404a01bca1f0002101c2d88f67174a057c58d4033804e008c0048033004a10440028b9d017e2e7a019c009004e000400285b114622fb4203815f1ece2cb200fc85f19f60a9c39d87331a06317400f4027801200a42ed8025804e2f4200cc02107ba015401b88151d7a075a004c01900120004003803300462ddc010872f07ba029404680d5005a015401e8b4b1e1e1adc13287330e6e01fc0418c5d0ea22dbc01b813718e6114c0128ada807b1cbc0008b4b054e217c15f86b70b623ee4278873316e231740268e9916f22c5430f86b1090e081201cc239008100ce00c8044806300140298000802f010c0384009801200640178017008e01145b88021006a10440008ea702fe10ac3e2888f162a3d3c2298fc516dd005e0048019002e00bc0188b710002008401a85b105663a9c050814702fe2c543358b7880631cbc022402f8032283a00bc019004200047748a0e8013005c5ab84190042)) (q (ReplayFast.packedGroup 4 0x1c40058f970e6a1f1c001891f182d000e018800f001201c401f8003000a008c0008007001603dc581400b800600140124003807e0014014801f002a00841ee80311d92154c16a841d0002001c2ed82e30006100c2d88c7b025e249c0a185e70a3a397c65881330a2207d42c2803b18490026002803500610016005840f002e08040058005005a00242078893002a00841ee800d1d92155c16a8011000213c427f8cd3182211c423680890c3e0a1c19386750b3a331c35386cc8013002c002801500420f740068ec90aae0b540088c6d0006103c0008b4b0d6e072c39a80470f8e003c238808916de3d4c56d8287064e2de46f386750c3e0fb2002c0110016103c004802704020014010801d001900260088021001a31b4001800b081e00240028b630036017c10040118016004c0088019123a1f1c39a8643054a003403b8015000216c40a38bd880332f440008d390019004e00b80130022002c010800d18da000c20781cb09ee005420e80010b6231ec493851d16f1005e006802118da2e52009c021001a31b400180011a722dc2008c01300220014006800b002a00042d8802b08fa107403b8c7b090e249c28e8b348023004c00680011a7200840068c6d0016103c0028b9f00220802009c021001a31b4001800b081e00540048001000a) (ReplayFast.packedGroup 0 0x1200140008007007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27469 : (runProg 6 (evenMask 217) (s27469,get4 s27469 0) p27469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h56 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,Z6922,Z793,Z793⟩,⟨(R u101 Z1938 101),Z7761,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2845⟩,⟨⟨Z191,(R (R Z4890 u8 8) u56 56),Z191,Z191⟩,⟨Z1032,Z7081,Z1032,Z1032⟩,(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z481,(R Z5413 u56 56),Z481,Z481⟩,⟨Z1249,(R (R Z7275 u44 44) u108 108),Z1249,Z1249⟩,(R Z2458 u44 44),Z3297⟩,⟨⟨Z672,Z6754,Z672,Z672⟩,⟨Z1626,Z7477,Z1626,Z1626⟩,Z2675,Z3542⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z820,Z6977,Z820,Z820⟩,⟨(R u101 Z1999 101),(R (R Z7830 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2898⟩,⟨⟨(R Z297 u69 69),(R Z5038 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z7131,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2351 u38 38),Z3175⟩,⟨⟨(R u27 Z531 27),(R Z5634 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z7339,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2529 121),Z3326⟩,⟨⟨Z708,Z6823,Z708,Z708⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7648,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2703 37),Z3596⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4657 u56 56),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u18 Z890 18),(R (R Z7018 u44 44) u108 108),(R u18 Z890 18),(R u18 Z890 18)⟩,Z2117,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z382,Z5175,Z382,Z382⟩,⟨(R Z1170 u21 21),Z7163,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2380,Z3211⟩,⟨⟨(R Z589 u44 44),(R Z5813 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1426 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2589 u82 82),Z3384⟩,⟨⟨Z739,(R (R Z6863 u44 44) u108 108),Z739,Z739⟩,⟨(R u99 Z1811 99),(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2762,Z3665⟩⟩,⟨⟨⟨Z141,(R Z4801 u8 8),Z141,Z141⟩,⟨(R u91 Z982 91),Z7041,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2165 u108 108),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z434 65),Z5345,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,Z7233,Z1199,Z1199⟩,Z2421,(R Z3263 u123 123)⟩,⟨⟨Z621,Z6714,Z621,Z621⟩,⟨(R u27 Z1566 27),(R (R Z7446 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2649,Z3441⟩,⟨⟨Z770,Z6891,Z770,Z770⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7721 u30 30) u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2801,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z801 u8 8),Z6934,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1957 u104 104),(R (R Z7818 u44 44) u108 108),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2854⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4900 u8 8) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1036 u82 82),Z7112,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨⟨Z501,Z5475,Z501,Z501⟩,⟨Z1253,Z7281,Z1253,Z1253⟩,Z2477,Z3303⟩,⟨⟨Z678,Z6760,Z678,Z678⟩,⟨Z1641,Z7481,Z1641,Z1641⟩,Z2682,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z824,(R (R Z6986 u30 30) u94 94),Z824,Z824⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z7834,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z322 u8 8),(R Z5084 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u18 Z1108 18),Z7135,(R u18 Z1108 18),(R u18 Z1108 18)⟩,Z2358,Z3187⟩,⟨⟨(R u91 Z548 91),(R Z5721 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R (R Z7349 u30 30) u94 94),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2553,Z3341⟩,⟨⟨(R Z718 u94 94),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1733 u38 38),(R (R Z7669 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u37 Z2714 37),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4745 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z904 18),Z7022,(R u18 Z904 18),(R u18 Z904 18)⟩,Z2137,(R u57 Z2949 57)⟩,⟨⟨Z390,Z5209,Z390,Z390⟩,⟨(R u85 Z1177 85),Z7168,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2388,(R Z3234 u59 59)⟩,⟨⟨Z593,(R Z5847 u56 56),Z593,Z593⟩,⟨(R u91 Z1430 91),Z7424,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2593 u82 82),Z3401⟩,⟨⟨Z751,(R (R Z6867 u44 44) u108 108),Z751,Z751⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z7694 u30 30) u94 94),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R Z2778 u38 38),Z3691⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4809 u8 8) u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u18 Z992 18),Z7050,(R u18 Z992 18),(R u18 Z992 18)⟩,Z2170,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z447 65),Z5366,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7238 u30 30) u94 94),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2430,Z3268⟩,⟨⟨Z643,(R (R Z6724 u44 44) u108 108),Z643,Z643⟩,⟨(R u91 Z1580 91),Z7450,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2656,Z3451⟩,⟨⟨Z774,Z6897,Z774,Z774⟩,⟨(R u37 Z1883 37),(R (R Z7727 u30 30) u94 94),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2805,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z807,Z6940,Z807,Z807⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7822 u44 44) u108 108),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2858⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4933 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1040,(R (R Z7118 u30 30) u94 94),Z1040,Z1040⟩,(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨⟨Z509,Z5496,Z509,Z509⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),Z7292,(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,(R (R Z2486 u104 104) u108 108),Z3312⟩,⟨⟨Z686,(R (R Z6772 u44 44) u108 108),Z686,Z686⟩,⟨Z1651,Z7486,Z1651,Z1651⟩,Z2688,Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z828,(R (R Z6994 u44 44) u108 108),Z828,Z828⟩,⟨(R u57 Z2070 57),Z7840,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2924 57)⟩,⟨⟨Z335,Z5101,Z335,Z335⟩,⟨(R u85 Z1125 85),(R (R Z7154 u44 44) u108 108),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2367,Z3198⟩,⟨⟨(R u91 Z557 91),Z5737,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z7357,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u18 Z2560 18),Z3359⟩,⟨⟨(R Z723 u94 94),(R (R Z6836 u30 30) u94 94),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1752,Z7673,Z1752,Z1752⟩,(R u101 (R u85 Z2736 85) 101),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4780 u8 8) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z7027,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2148,(R u57 Z2953 57)⟩,⟨⟨(R Z401 u104 104),Z5219,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1184,Z7178,Z1184,Z1184⟩,Z2401,Z3245⟩,⟨⟨Z605,Z5851,Z605,Z605⟩,⟨(R (R (R Z1472 u21 21) u25 25) u30 30),Z7430,(R (R (R Z1472 u21 21) u25 25) u30 30),(R (R (R Z1472 u21 21) u25 25) u30 30)⟩,Z2621,Z3415⟩,⟨⟨Z755,Z6873,Z755,Z755⟩,⟨(R u40 Z1831 40),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2784,Z3708⟩⟩,⟨⟨⟨Z182,(R (R Z4834 u8 8) u56 56),Z182,Z182⟩,⟨(R u18 Z1002 18),Z7064,(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R u99 Z2214 99),(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z460,Z5381,Z460,Z460⟩,⟨Z1233,(R (R Z7250 u44 44) u108 108),Z1233,Z1233⟩,Z2435,Z3276⟩,⟨⟨Z654,(R (R Z6737 u30 30) u94 94),Z654,Z654⟩,⟨(R u91 Z1590 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2663,Z3470⟩,⟨⟨Z778,Z6905,Z778,Z778⟩,⟨(R u101 Z1891 101),(R (R Z7750 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2829 u56 56),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z814,Z6944,Z814,Z814⟩,⟨(R u101 (R u99 Z1995 99) 101),(R (R Z7826 u44 44) u108 108),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z2890⟩,⟨⟨Z287,(R Z4962 u56 56),Z287,Z287⟩,⟨(R u85 Z1073 85),(R (R Z7124 u30 30) u94 94),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2341,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z515 27),(R Z5555 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7333,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2511,Z3316⟩,⟨⟨Z699,(R (R Z6786 u44 44) u108 108),Z699,Z699⟩,⟨(R Z1655 u94 94),(R (R Z7640 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2696,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4033 u8 8) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6999,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z2100 121),Z7845,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z350 u69 69),(R Z5153 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1148,Z7159,Z1148,Z1148⟩,Z2376,(R Z3207 u94 94)⟩,⟨⟨Z576,(R Z5757 u56 56),Z576,Z576⟩,⟨(R u91 Z1422 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2578,Z3376⟩,⟨⟨Z728,Z6843,Z728,Z728⟩,⟨(R Z1761 u97 97),Z7678,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u101 (R u85 Z2745 85) 101),Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4792 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z7032,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2161,(R u121 Z2974 121)⟩,⟨⟨(R Z405 u104 104),(R Z5294 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1189 85),(R (R Z7191 u30 30) u94 94),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2407,(R Z3258 u123 123)⟩,⟨⟨(R Z615 u108 108),(R Z5863 u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1558 27),(R (R Z7438 u30 30) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u99 Z2632 99),Z3433⟩,⟨⟨Z760,Z6879,Z760,Z760⟩,⟨(R u99 Z1847 99),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2795,Z3742⟩⟩,⟨⟨⟨Z187,(R (R Z4864 u8 8) u56 56),Z187,Z187⟩,⟨Z1008,Z7076,Z1008,Z1008⟩,(R u37 Z2285 37),(R Z3100 u123 123)⟩,⟨⟨Z472,Z5401,Z472,Z472⟩,⟨Z1239,Z7256,Z1239,Z1239⟩,(R u40 Z2444 40),Z3292⟩,⟨⟨(R Z668 u69 69),Z6744,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1597 91),(R (R Z7473 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2671,Z3491⟩,⟨⟨Z784,Z6913,Z784,Z784⟩,⟨(R u101 Z1901 101),Z7755,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2837,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R (R Z6925 u44 44) u108 108),Z796,Z796⟩,⟨(R u101 Z1939 101),Z7764,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2847⟩,⟨⟨Z192,(R Z4891 u8 8),Z192,Z192⟩,⟨Z1033,(R (R Z7107 u30 30) u94 94),Z1033,Z1033⟩,(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨Z484,(R Z5414 u56 56),Z484,Z484⟩,⟨Z1250,(R (R Z7276 u44 44) u108 108),Z1250,Z1250⟩,Z2464,Z3298⟩,⟨⟨Z673,(R (R Z6757 u44 44) u108 108),Z673,Z673⟩,⟨(R Z1628 u30 30),Z7478,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2677,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,Z6978,Z821,Z821⟩,⟨(R u101 Z2000 101),(R (R Z7831 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2900⟩,⟨⟨(R Z298 u69 69),(R Z5043 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7132,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2353 u38 38),(R Z3181 u30 30)⟩,⟨⟨(R u91 Z541 91),(R Z5639 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R (R Z7343 u30 30) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2537 u97 97),Z3327⟩,⟨⟨Z710,Z6824,Z710,Z710⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7650,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2706 37),Z3613⟩⟩,⟨⟨⟨Z88,(R Z4659 u56 56),Z88,Z88⟩,⟨(R u18 Z894 18),(R (R Z7019 u44 44) u108 108),(R u18 Z894 18),(R u18 Z894 18)⟩,Z2122,Z2946⟩,⟨⟨Z384,(R Z5179 u56 56),Z384,Z384⟩,⟨Z1173,Z7165,Z1173,Z1173⟩,Z2381,Z3219⟩,⟨⟨(R Z590 u44 44),(R Z5819 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1427 91),Z7385,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2590 u82 82),Z3385⟩,⟨⟨Z742,(R (R Z6864 u44 44) u108 108),Z742,Z742⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z7691 u30 30) u94 94),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R (R Z2774 u38 38) u56 56),Z3668⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4804 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z985,(R (R Z7042 u30 30) u94 94),Z985,Z985⟩,(R Z2166 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),(R Z5348 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z7234,Z1201,Z1201⟩,Z2424,Z3264⟩,⟨⟨Z639,Z6719,Z639,Z639⟩,⟨(R u27 Z1570 27),Z7447,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2650,Z3443⟩,⟨⟨Z771,(R (R Z6894 u44 44) u108 108),Z771,Z771⟩,⟨(R u37 Z1879 37),(R (R Z7723 u30 30) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2802,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z802 u8 8),(R (R Z6935 u30 30) u94 94),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1958,(R (R Z7819 u44 44) u108 108),Z1958,Z1958⟩,Z2855⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4906,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1037 u82 82),Z7114,(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨⟨Z506,(R Z5484 u56 56),Z506,Z506⟩,⟨Z1307,Z7283,Z1307,Z1307⟩,(R (R Z2482 u104 104) u108 108),Z3304⟩,⟨⟨Z680,Z6767,Z680,Z680⟩,⟨Z1642,Z7482,Z1642,Z1642⟩,Z2684,Z3551⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3875,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z825,(R (R Z6987 u30 30) u94 94),Z825,Z825⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z7835,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R Z2910 u104 104)⟩,⟨⟨(R Z323 u8 8),Z5088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1111,Z7136,Z1111,Z1111⟩,Z2361,Z3192⟩,⟨⟨(R u91 Z550 91),(R Z5734 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z7350 u30 30) u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u18 Z2554 18),Z3351⟩,⟨⟨(R Z720 u94 94),(R (R Z6833 u30 30) u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1734 u38 38),(R (R Z7670 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u101 Z2729 101),Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4747 u8 8) u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z906 18),Z7023,(R u18 Z906 18),(R u18 Z906 18)⟩,(R Z2139 u44 44),(R u57 Z2950 57)⟩,⟨⟨Z391,Z5213,Z391,Z391⟩,⟨(R u85 Z1178 85),Z7172,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2389,(R Z3236 u59 59)⟩,⟨⟨Z596,(R Z5848 u56 56),Z596,Z596⟩,⟨Z1446,(R (R Z7427 u44 44) u108 108),Z1446,Z1446⟩,Z2594,Z3403⟩,⟨⟨Z752,(R (R Z6868 u44 44) u108 108),Z752,Z752⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z7695 u30 30) u94 94),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R (R Z2779 u38 38) u56 56),Z3692⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4810 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z995,(R (R Z7057 u30 30) u94 94),Z995,Z995⟩,(R (R (R Z2194 u35 35) u44 44) u59 59),Z2998⟩,⟨⟨(R u65 Z450 65),(R Z5369 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2431,Z3270⟩,⟨⟨Z644,Z6725,Z644,Z644⟩,⟨(R u91 Z1584 91),Z7451,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2657,Z3463⟩,⟨⟨Z775,Z6898,Z775,Z775⟩,⟨(R u37 Z1885 37),(R (R Z7728 u30 30) u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2806,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z6941,Z808,Z808⟩,⟨(R u37 Z1972 37),(R (R Z7823 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2886⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4937,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1041 u82 82),(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2325,(R u121 Z3143 121)⟩,⟨⟨Z510,(R Z5499 u56 56),Z510,Z510⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7296 u30 30) u94 94),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R (R Z2487 u104 104) u108 108),Z3313⟩,⟨⟨Z689,Z6774,Z689,Z689⟩,⟨Z1652,(R (R Z7633 u30 30) u94 94),Z1652,Z1652⟩,Z2692,Z3572⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3882,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z829,Z6995,Z829,Z829⟩,⟨(R u57 Z2074 57),Z7841,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z347 u69 69),Z5120,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1131 85),(R (R Z7155 u44 44) u108 108),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2369,Z3201⟩,⟨⟨(R u91 Z558 91),(R Z5747 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z7358,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2568,Z3372⟩,⟨⟨Z724,(R (R Z6837 u30 30) u94 94),Z724,Z724⟩,⟨Z1758,Z7674,Z1758,Z1758⟩,(R u101 Z2738 101),Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4784 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),Z7028,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2150,(R u57 Z2954 57)⟩,⟨⟨(R Z402 u104 104),(R Z5243 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1186 85),Z7184,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2403,Z3246⟩,⟨⟨Z608,Z5852,Z608,Z608⟩,⟨(R u85 Z1487 85),Z7431,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u99 Z2623 99),Z3417⟩,⟨⟨Z757,Z6874,Z757,Z757⟩,⟨Z1834,(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),Z1834,Z1834⟩,Z2788,Z3713⟩⟩,⟨⟨⟨Z183,(R Z4852 u8 8),Z183,Z183⟩,⟨(R u18 Z1003 18),(R (R Z7071 u30 30) u94 94),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R (R Z2219 u108 108) u123 123),Z3089⟩,⟨⟨Z463,(R Z5386 u56 56),Z463,Z463⟩,⟨Z1235,Z7251,Z1235,Z1235⟩,(R u40 Z2437 40),Z3277⟩,⟨⟨Z660,Z6738,Z660,Z660⟩,⟨(R u91 Z1591 91),(R (R Z7470 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2667,Z3472⟩,⟨⟨Z780,(R (R Z6906 u30 30) u94 94),Z780,Z780⟩,⟨(R u101 Z1892 101),(R (R Z7751 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2830 u56 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z815,(R (R Z6971 u30 30) u94 94),Z815,Z815⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z7827 u44 44) u108 108),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2892⟩,⟨⟨(R Z294 u69 69),(R Z4998 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1079 85),(R (R Z7125 u30 30) u94 94),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2342,Z3158⟩,⟨⟨(R u27 Z518 27),(R Z5568 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3317⟩,⟨⟨Z701,Z6789,Z701,Z701⟩,⟨(R Z1656 u94 94),(R (R Z7645 u44 44) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2698,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4035 u8 8) u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z7000,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z2102 121),Z7846,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),(R Z5161 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1156,Z7160,Z1156,Z1156⟩,Z2377,(R Z3208 u94 94)⟩,⟨⟨Z586,(R Z5775 u56 56),Z586,Z586⟩,⟨(R u91 Z1423 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2579,Z3378⟩,⟨⟨Z733,Z6844,Z733,Z733⟩,⟨(R Z1762 u97 97),Z7679,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u101 (R u85 Z2746 85) 101),Z3660⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4793 u8 8),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z971 91),Z7033,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2162,(R u121 Z2975 121)⟩,⟨⟨Z406,(R Z5299 u56 56),Z406,Z406⟩,⟨(R u85 Z1190 85),(R (R Z7195 u44 44) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2412,(R Z3259 u123 123)⟩,⟨⟨(R Z617 u108 108),(R Z5869 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1559 27),(R (R Z7440 u30 30) u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u99 Z2639 99),Z3434⟩,⟨⟨Z765,Z6886,Z765,Z765⟩,⟨(R u99 Z1848 99),(R (R Z7718 u30 30) u94 94),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2796,Z3743⟩⟩,⟨⟨⟨Z188,(R (R Z4872 u8 8) u56 56),Z188,Z188⟩,⟨Z1021,Z7077,Z1021,Z1021⟩,(R u37 Z2291 37),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z475,(R Z5404 u56 56),Z475,Z475⟩,⟨Z1241,(R (R Z7272 u44 44) u108 108),Z1241,Z1241⟩,(R u40 Z2449 40),Z3293⟩,⟨⟨(R Z669 u69 69),Z6746,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1598 91),Z7474,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2672 u56 56),Z3495⟩,⟨⟨Z787,Z6915,Z787,Z787⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7756,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2839,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z798 u8 8),Z6928,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1940 101),Z7765,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2850⟩,⟨⟨Z193,(R (R Z4898 u8 8) u56 56),Z193,Z193⟩,⟨Z1034,Z7108,Z1034,Z1034⟩,(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨⟨Z485,(R Z5439 u56 56),Z485,Z485⟩,⟨Z1251,Z7279,Z1251,Z1251⟩,Z2465,Z3299⟩,⟨⟨Z675,Z6758,Z675,Z675⟩,⟨(R Z1629 u30 30),Z7479,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2678,Z3546⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3868,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z822,(R (R Z6982 u30 30) u94 94),Z822,Z822⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R Z7832 u44 44) u108 108),(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,Z2903⟩,⟨⟨Z300,(R Z5053 u56 56),Z300,Z300⟩,⟨Z1095,Z7133,Z1095,Z1095⟩,(R Z2354 u38 38),(R Z3183 u30 30)⟩,⟨⟨(R u91 Z544 91),(R Z5649 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2541,Z3337⟩,⟨⟨Z712,Z6825,Z712,Z712⟩,⟨Z1712,(R (R Z7667 u44 44) u108 108),Z1712,Z1712⟩,(R u37 Z2708 37),Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4733 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z896 18),(R (R Z7020 u44 44) u108 108),(R u18 Z896 18),(R u18 Z896 18)⟩,Z2134,(R u57 Z2947 57)⟩,⟨⟨Z385,(R Z5189 u56 56),Z385,Z385⟩,⟨(R u85 Z1175 85),Z7166,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2382,Z3221⟩,⟨⟨(R Z591 u44 44),(R Z5839 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1428 91),Z7387,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2591 u82 82),Z3388⟩,⟨⟨Z744,(R (R Z6865 u44 44) u108 108),Z744,Z744⟩,⟨(R u99 (R Z1813 u97 97) 99),(R (R Z7692 u30 30) u94 94),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R (R Z2776 u38 38) u56 56),Z3689⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4807 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z989,Z7048,Z989,Z989⟩,(R Z2167 u108 108),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z441 65),(R Z5359 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,Z7235,Z1206,Z1206⟩,Z2427,Z3265⟩,⟨⟨Z640,(R (R Z6720 u30 30) u94 94),Z640,Z640⟩,⟨(R u27 Z1571 27),Z7448,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2651,Z3446⟩,⟨⟨Z772,Z6895,Z772,Z772⟩,⟨(R u37 Z1880 37),(R (R Z7724 u30 30) u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2803,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,Z6936,Z805,Z805⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7820 u44 44) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2856⟩,⟨⟨Z247,(R Z4917 u56 56),Z247,Z247⟩,⟨(R Z1038 u82 82),Z7115,(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨Z507,(R Z5490 u56 56),Z507,Z507⟩,⟨(R (R Z1330 u25 25) u30 30),Z7284,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R (R Z2483 u104 104) u108 108),Z3305⟩,⟨⟨Z682,(R (R Z6768 u30 30) u94 94),Z682,Z682⟩,⟨Z1649,Z7483,Z1649,Z1649⟩,Z2686,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z826,(R (R Z6988 u30 30) u94 94),Z826,Z826⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z7836,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z324 u8 8),Z5091,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u18 Z1114 18),(R (R Z7152 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2362,Z3195⟩,⟨⟨(R u91 Z554 91),Z5735,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z7355 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u18 Z2557 18),Z3352⟩,⟨⟨(R Z721 u94 94),(R (R Z6834 u30 30) u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1735 u38 38),(R (R Z7671 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2732 101),Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4764 u8 8) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z907 18),Z7024,(R u18 Z907 18),(R u18 Z907 18)⟩,(R Z2140 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z393,Z5216,Z393,Z393⟩,⟨Z1182,Z7176,Z1182,Z1182⟩,Z2392,Z3240⟩,⟨⟨Z602,(R Z5849 u56 56),Z602,Z602⟩,⟨Z1447,Z7428,Z1447,Z1447⟩,(R (R Z2618 u35 35) u59 59),Z3412⟩,⟨⟨Z753,Z6869,Z753,Z753⟩,⟨Z1818,(R (R Z7696 u30 30) u94 94),Z1818,Z1818⟩,Z2781,Z3694⟩⟩,⟨⟨⟨Z176,(R Z4828 u8 8),Z176,Z176⟩,⟨(R u18 Z1000 18),Z7058,(R u18 Z1000 18),(R u18 Z1000 18)⟩,(R u99 Z2207 99),Z3052⟩,⟨⟨(R Z455 u89 89),Z5375,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7242 u30 30) u94 94),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2432,Z3271⟩,⟨⟨Z647,Z6729,Z647,Z647⟩,⟨(R u91 Z1585 91),Z7452,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2661,Z3465⟩,⟨⟨Z776,Z6899,Z776,Z776⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7748 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2821,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z6942,Z811,Z811⟩,⟨(R u37 Z1973 37),(R (R Z7824 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2887⟩,⟨⟨(R Z272 u38 38),(R Z4948 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1069 85),(R (R Z7122 u30 30) u94 94),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2329,(R u121 Z3144 121)⟩,⟨⟨Z511,(R Z5503 u56 56),Z511,Z511⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R Z7300 u44 44) u108 108),(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,(R u57 Z2490 57),Z3314⟩,⟨⟨(R Z694 u30 30),Z6776,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1653 u94 94),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2693,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z830,Z6996,Z830,Z830⟩,⟨(R u121 Z2093 121),Z7842,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z348 u69 69),(R Z5123 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1137,(R (R Z7156 u44 44) u108 108),Z1137,Z1137⟩,Z2371,Z3205⟩,⟨⟨Z560,(R Z5748 u56 56),Z560,Z560⟩,⟨(R u27 Z1404 27),Z7361,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2570,Z3373⟩,⟨⟨Z726,(R (R Z6841 u44 44) u108 108),Z726,Z726⟩,⟨(R Z1759 u97 97),Z7675,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u101 Z2740 101),Z3639⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4789 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u27 Z954 27),Z7029,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2152,(R u57 Z2955 57)⟩,⟨⟨(R Z403 u104 104),Z5261,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1187 85),Z7185,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2404,Z3247⟩,⟨⟨(R Z613 u108 108),(R Z5853 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u85 Z1493 85),(R (R Z7434 u30 30) u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u99 Z2626 99),Z3420⟩,⟨⟨Z758,Z6876,Z758,Z758⟩,⟨(R u40 Z1837 40),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2792,Z3716⟩⟩,⟨⟨⟨Z184,(R Z4853 u8 8),Z184,Z184⟩,⟨(R u18 Z1005 18),Z7072,(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2276,Z3096⟩,⟨⟨Z466,(R Z5399 u56 56),Z466,Z466⟩,⟨Z1237,Z7252,Z1237,Z1237⟩,Z2439,Z3283⟩,⟨⟨(R Z665 u69 69),(R (R Z6741 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1592 91),(R (R Z7471 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2669 u56 56),Z3475⟩,⟨⟨Z781,Z6907,Z781,Z781⟩,⟨(R u101 Z1895 101),(R (R Z7752 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2831 u56 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z817,Z6972,Z817,Z817⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z7828 u44 44) u108 108),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,Z2894⟩,⟨⟨(R Z295 u69 69),(R Z5008 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7126 u30 30) u94 94),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2348,Z3166⟩,⟨⟨(R u27 Z522 27),(R Z5594 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z7337,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2523 121),Z3319⟩,⟨⟨Z702,Z6819,Z702,Z702⟩,⟨(R Z1658 u94 94),Z7646,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2699,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z884 18),(R (R Z7016 u44 44) u108 108),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u121 Z2106 121),Z7848,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z380,Z5172,Z380,Z380⟩,⟨Z1157,Z7161,Z1157,Z1157⟩,Z2378,(R Z3209 u94 94)⟩,⟨⟨(R Z587 u44 44),(R Z5779 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2581,Z3380⟩,⟨⟨Z735,Z6846,Z735,Z735⟩,⟨(R Z1763 u97 97),Z7680,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2753,Z3661⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4795 u8 8) u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z977 91),Z7034,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2163,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z411 1),(R Z5309 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,Z7228,Z1193,Z1193⟩,Z2415,(R Z3260 u123 123)⟩,⟨⟨Z618,(R Z5870 u56 56),Z618,Z618⟩,⟨(R u27 Z1560 27),(R (R Z7441 u30 30) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2642 u123 123),Z3437⟩,⟨⟨Z766,Z6889,Z766,Z766⟩,⟨(R u99 Z1854 99),(R (R Z7719 u30 30) u94 94),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2797,Z3745⟩⟩,⟨⟨⟨Z189,(R Z4883 u8 8),Z189,Z189⟩,⟨Z1022,Z7078,Z1022,Z1022⟩,(R u37 Z2294 37),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z478,(R Z5408 u56 56),Z478,Z478⟩,⟨Z1244,(R (R Z7273 u44 44) u108 108),Z1244,Z1244⟩,(R u40 Z2450 40),Z3294⟩,⟨⟨(R Z670 u69 69),Z6752,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1606,Z7475,Z1606,Z1606⟩,(R Z2673 u56 56),Z3536⟩,⟨⟨Z789,Z6920,Z789,Z789⟩,⟨(R u101 Z1936 101),Z7758,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2840,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3820,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z799 u8 8),Z6931,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1941 101),Z7768,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2853⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4899 u8 8) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1035,(R (R Z7111 u44 44) u108 108),Z1035,Z1035⟩,(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨⟨Z498,(R Z5469 u56 56),Z498,Z498⟩,⟨Z1252,Z7280,Z1252,Z1252⟩,Z2471,Z3300⟩,⟨⟨Z676,Z6759,Z676,Z676⟩,⟨Z1640,Z7480,Z1640,Z1640⟩,Z2680,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),Z823,Z823⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),Z7833,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R Z2908 u104 104)⟩,⟨⟨Z317,Z5081,Z317,Z317⟩,⟨(R u18 Z1107 18),Z7134,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R Z2355 u38 38),Z3186⟩,⟨⟨(R u91 Z546 91),(R Z5668 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7347 u30 30) u94 94),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2547,Z3339⟩,⟨⟨Z715,(R (R Z6829 u30 30) u94 94),Z715,Z715⟩,⟨Z1726,(R (R Z7668 u44 44) u108 108),Z1726,Z1726⟩,(R u37 Z2712 37),Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4736 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z898 18),(R (R Z7021 u44 44) u108 108),(R u18 Z898 18),(R u18 Z898 18)⟩,Z2135,(R u57 Z2948 57)⟩,⟨⟨Z387,(R Z5204 u56 56),Z387,Z387⟩,⟨(R u85 Z1176 85),Z7167,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2386,(R Z3233 u59 59)⟩,⟨⟨Z592,(R Z5843 u56 56),Z592,Z592⟩,⟨(R u91 Z1429 91),Z7388,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2592 u82 82),Z3390⟩,⟨⟨Z747,(R (R Z6866 u44 44) u108 108),Z747,Z747⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R Z7693 u30 30) u94 94),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2777 u38 38) u56 56),Z3690⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4808 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u18 Z990 18),Z7049,(R u18 Z990 18),(R u18 Z990 18)⟩,(R Z2169 u108 108),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z443 65),Z5363,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),Z7236,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2429,Z3267⟩,⟨⟨Z642,Z6721,Z642,Z642⟩,⟨(R u27 Z1572 27),Z7449,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2655,Z3449⟩,⟨⟨Z773,Z6896,Z773,Z773⟩,⟨(R u37 Z1881 37),(R (R Z7725 u30 30) u94 94),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2804,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z806,(R (R Z6939 u44 44) u108 108),Z806,Z806⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7821 u44 44) u108 108),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2857⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4922,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1039 u82 82),Z7116,(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨⟨Z508,(R Z5495 u56 56),Z508,Z508⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),Z7286,(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,(R Z2485 u104 104),Z3311⟩,⟨⟨Z684,Z6769,Z684,Z684⟩,⟨Z1650,Z7485,Z1650,Z1650⟩,Z2687,Z3569⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3880,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z827,(R (R Z6989 u30 30) u94 94),Z827,Z827⟩,⟨(R u57 Z2067 57),Z7838,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2917 57)⟩,⟨⟨Z334,(R Z5098 u56 56),Z334,Z334⟩,⟨(R u85 Z1124 85),(R (R Z7153 u44 44) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2365,Z3196⟩,⟨⟨(R u91 Z555 91),Z5736,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z7356,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2558,Z3353⟩,⟨⟨(R Z722 u94 94),(R (R Z6835 u30 30) u94 94),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1737 u38 38),(R (R Z7672 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2734 101),Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4769 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z908 18),Z7025,(R u18 Z908 18),(R u18 Z908 18)⟩,(R Z2143 u44 44),(R u57 Z2952 57)⟩,⟨⟨Z396,(R Z5218 u56 56),Z396,Z396⟩,⟨Z1183,(R (R Z7177 u30 30) u94 94),Z1183,Z1183⟩,Z2398,Z3241⟩,⟨⟨Z603,Z5850,Z603,Z603⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z7429,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,(R (R Z2619 u35 35) u59 59),Z3413⟩,⟨⟨Z754,Z6870,Z754,Z754⟩,⟨(R u40 Z1830 40),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2783,Z3696⟩⟩,⟨⟨⟨Z180,(R Z4831 u8 8),Z180,Z180⟩,⟨(R u18 Z1001 18),(R (R Z7061 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2209,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z459,(R Z5378 u56 56),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7244 u30 30) u94 94),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2433,Z3274⟩,⟨⟨Z648,Z6736,Z648,Z648⟩,⟨(R u91 Z1586 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2662,Z3469⟩,⟨⟨Z777,Z6900,Z777,Z777⟩,⟨(R u101 Z1889 101),(R (R Z7749 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2827 u56 56),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z6943,Z812,Z812⟩,⟨(R u37 Z1974 37),(R (R Z7825 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2889⟩,⟨⟨Z285,Z4960,Z285,Z285⟩,⟨(R u85 Z1072 85),(R (R Z7123 u30 30) u94 94),(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2332,(R u121 Z3149 121)⟩,⟨⟨Z512,(R Z5505 u56 56),Z512,Z512⟩,⟨(R u27 Z1365 27),(R (R Z7332 u30 30) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u57 Z2499 57),Z3315⟩,⟨⟨Z698,(R (R Z6782 u30 30) u94 94),Z698,Z698⟩,⟨(R Z1654 u94 94),(R (R Z7639 u30 30) u94 94),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2695,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z6997,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u121 Z2096 121),Z7844,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z349 u69 69),Z5141,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z7157 u44 44) u108 108),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,Z2374,(R Z3206 u94 94)⟩,⟨⟨Z565,(R Z5749 u56 56),Z565,Z565⟩,⟨(R u91 Z1421 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2573,Z3375⟩,⟨⟨Z727,Z6842,Z727,Z727⟩,⟨(R Z1760 u97 97),Z7676,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u101 (R u85 Z2742 85) 101),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4790 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z964 91),Z7031,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2160,(R u121 Z2973 121)⟩,⟨⟨(R Z404 u104 104),(R Z5273 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1188 85),Z7186,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2406,Z3257⟩,⟨⟨(R Z614 u108 108),(R Z5857 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u99 Z2630 99),Z3432⟩,⟨⟨Z759,Z6877,Z759,Z759⟩,⟨(R (R Z1842 u35 35) u44 44),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,Z2793,Z3722⟩⟩,⟨⟨⟨Z186,(R (R Z4855 u8 8) u56 56),Z186,Z186⟩,⟨Z1006,(R (R Z7075 u44 44) u108 108),Z1006,Z1006⟩,(R u37 Z2278 37),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z471,Z5400,Z471,Z471⟩,⟨Z1238,Z7253,Z1238,Z1238⟩,(R u40 Z2443 40),Z3291⟩,⟨⟨(R Z666 u69 69),Z6743,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1596 91),(R (R Z7472 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2670 u56 56),Z3489⟩,⟨⟨Z783,(R (R Z6910 u44 44) u108 108),Z783,Z783⟩,⟨(R u101 Z1896 101),(R (R Z7753 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2834,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3863,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z818,(R (R Z6975 u44 44) u108 108),Z818,Z818⟩,⟨(R u101 Z1998 101),(R (R Z7829 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2896⟩,⟨⟨(R Z296 u69 69),(R Z5017 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7130 u44 44) u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2350 u38 38),Z3172⟩,⟨⟨(R u27 Z524 27),(R Z5613 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z7338,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2525 121),Z3322⟩,⟨⟨Z706,(R (R Z6822 u44 44) u108 108),Z706,Z706⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7647,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2700,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4299 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z887 18),(R (R Z7017 u44 44) u108 108),(R u18 Z887 18),(R u18 Z887 18)⟩,(R Z2112 u97 97),(R u121 Z2942 121)⟩,⟨⟨Z381,(R Z5174 u56 56),Z381,Z381⟩,⟨Z1158,Z7162,Z1158,Z1158⟩,Z2379,(R Z3210 u94 94)⟩,⟨⟨(R Z588 u44 44),(R Z5783 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2584,Z3382⟩,⟨⟨Z738,Z6847,Z738,Z738⟩,⟨(R u99 Z1799 99),Z7683,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2758,Z3663⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4800 u8 8),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z980 91),Z7037,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2164 u108 108),(R u121 Z2977 121)⟩,⟨⟨(R Z429 u25 25),Z5333,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1194,(R (R Z7231 u44 44) u108 108),Z1194,Z1194⟩,Z2420,(R Z3262 u123 123)⟩,⟨⟨Z619,(R Z5871 u56 56),Z619,Z619⟩,⟨(R u27 Z1565 27),(R (R Z7442 u30 30) u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2647,Z3439⟩,⟨⟨Z768,(R (R Z6890 u30 30) u94 94),Z768,Z768⟩,⟨Z1860,(R (R Z7720 u30 30) u94 94),Z1860,Z1860⟩,Z2800,Z3746⟩⟩,⟨⟨⟨Z190,(R (R Z4885 u8 8) u56 56),Z190,Z190⟩,⟨Z1025,Z7079,Z1025,Z1025⟩,(R u37 Z2296 37),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z480,(R Z5412 u56 56),Z480,Z480⟩,⟨Z1246,(R (R Z7274 u44 44) u108 108),Z1246,Z1246⟩,(R u40 Z2455 40),Z3296⟩,⟨⟨Z671,(R (R Z6753 u30 30) u94 94),Z671,Z671⟩,⟨Z1615,Z7476,Z1615,Z1615⟩,Z2674,Z3539⟩,⟨⟨Z790,(R (R Z6921 u30 30) u94 94),Z790,Z790⟩,⟨(R u101 Z1937 101),Z7759,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2841,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27469 ok27469)
