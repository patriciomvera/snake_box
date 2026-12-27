import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s20494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135012668542779456) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 140754065293392) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 8781541995173441486908) (lf 14430134419) (lf 14430134419)) (lf 70926083956785)) (node (node (lf 11610988677) (lf 9297969746852769595420) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 999902477677985800) (lf 134702322458773) (lf 134702322458773)) (lf 14698569883) (lf 68727732019293)) (node (node (lf 102815008792731) (lf 9150611973642008690728) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899516968988) (lf 1071933684510752780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 140752589668572) (lf 141304224751809)) (node (node (lf 999903581552427150) (lf 9298185950421209350228) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172895966150788) (lf 8781541976481743814682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613) (lf 3293515))) (node (node (node (lf 1204359) (lf 1144050654123114616) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 9529573384) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804037) (lf 999920069864292432) (lf 14832804037) (lf 14832804037)) (lf 2023651)) (node (node (lf 1204243) (lf 9371909845535072895004) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 140746078945288) (lf 2023591) (lf 2023591)) (lf 139103322218709) (lf 141304224522429)) (node (node (lf 51129237069845) (lf 9371783753541599313964) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808193998979228) (lf 7231817312605183361044) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 134706081079493) (lf 3244301)) (node (node (lf 15235063971) (lf 9150666050922397696102) (lf 15235063971) (lf 15235063971)) (node (lf 663561) (lf 990882084149657636) (lf 663561) (lf 663561)) (lf 9298240007368016167116) (lf 3195229))) (node (node (node (lf 4630618117) (lf 9371954879332323426328) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 1071938082556772360) (lf 26941189365801) (lf 26941189365801)) (lf 14967038151) (lf 16712114357)) (node (node (lf 99516071190675) (lf 9298275991627431346204) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 7305604284502109274124) (lf 12416524441) (lf 12416524441)) (lf 69825364418591) (lf 140204578824415)) (node (node (lf 121506572230805) (lf 9372080991117006307372) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575921) (lf 8781496937186935144468) (lf 4362575921) (lf 4362575921)) (lf 1108012517094375590) (lf 3277083)) (node (node (lf 125906229436549) (lf 1153057303689166860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794243) (lf 140750105870396) (lf 1794243) (lf 1794243)) (lf 110621361578709332567638062) (lf 3211631))) (node (node (node (lf 13355901063) (lf 9297915703657241051164) (lf 13355901063) (lf 13355901063)) (node (lf 16174817457) (lf 11811553288) (lf 16174817457) (lf 16174817457)) (lf 1117015867253227672) (lf 17249018041)) (node (node (lf 10268893319) (lf 8264916056523206393896) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 7305703363693911605260) (lf 68723839311931) (lf 68723839311931)) (lf 9371954918370892693662) (lf 70927023743041)) (node (node (lf 2080563215) (lf 9371900858127027437632) (lf 2080563215) (lf 2080563215)) (node (lf 1153027620096901296) (lf 103364428267546) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 991333) (lf 3522869)) (node (node (lf 15503515783) (lf 1112497972765573188) (lf 15503515783) (lf 15503515783)) (node (lf 7449862223) (lf 122060555403356) (lf 7449862223) (lf 7449862223)) (lf 62129856946257) (lf 3441023)))) (node (node (node (node (lf 286727) (lf 1008923973604081750) (lf 286727) (lf 286727)) (node (lf 59927477723173) (lf 846753699786227720) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 990899676335702084) (lf 51132995510293) (lf 51132995510293)) (lf 141303419347121)) (node (node (lf 9961593097067773902854) (lf 9150422815860589019164) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857884217955877012) (lf 990899676335603720) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 9298239969427482083368) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472891) (lf 5682263785514463297550) (lf 139101174472891) (lf 139101174472891)) (lf 15369789603) (lf 141303956119745)) (node (node (lf 4362330137) (lf 9372026971011221946454) (lf 4362330137) (lf 4362330137)) (node (lf 1035941177349128326) (lf 8191345245313766752282) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727060930605) (lf 3260753))) (node (node (node (lf 1335435) (lf 8264843990133075312664) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 1062927584632881160) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295802005) (lf 1062971565098647632) (lf 14295802005) (lf 14295802005)) (lf 2056371)) (node (node (lf 14161191059) (lf 9150593952646429409308) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1062971565098647560) (lf 3825639449) (lf 3825639449)) (lf 139103053717661) (lf 139104127525053)) (node (node (lf 1946329101) (lf 9371810775139363586092) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 8781343814799604269076) (lf 12953575599) (lf 12953575599)) (lf 1099008066820260036) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 9372081032898448162936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876611) (lf 103365904662576) (lf 876611) (lf 876611)) (lf 9298226494919463764140) (lf 3342685))) (node (node (node (lf 13221601413) (lf 8264852999531353325596) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 882790193923571720) (lf 11879702701) (lf 11879702701)) (lf 15101255893) (lf 16443547861)) (node (node (lf 117110136316053) (lf 8264916051025648255006) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 7231862344203410636812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 105785658228184424664121374) (lf 9445881521099734106302)) (node (node (lf 103914386137229) (lf 8855274923874838855732) (lf 103914386137229) (lf 103914386137229)) (node (lf 8657575985) (lf 8781532965983954173972) (lf 8657575985) (lf 8657575985)) (lf 8121016421) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 135799618797588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634058124478226382986) (lf 122058944790596) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 106507) (lf 7822194192156302082076) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 655368) (lf 1482931) (lf 1482931)) (lf 1794139) (lf 8389615675)) (node (node (lf 10671546503) (lf 7084387486198430908456) (lf 10671546503) (lf 10671546503)) (node (lf 33539064438813) (lf 8117414146134136815628) (lf 33539064438813) (lf 33539064438813)) (lf 70925010329693) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 9150593972437638709312) (lf 52228882915343) (lf 52228882915343)) (node (lf 811075) (lf 122056126218266) (lf 811075) (lf 811075)) (lf 8121098281) (lf 3309885)) (node (node (lf 2751766537) (lf 1112519962998456388) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 130856782774366) (lf 16040714439) (lf 16040714439)) (lf 70926084202577) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 1080987063388209219) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 990868890009567240) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 8191345268403510935620) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140753663525040)) (node (node (lf 13892968591) (lf 9298023790048298139676) (lf 13892968591) (lf 13892968591)) (node (lf 1515687) (lf 108857020432392) (lf 1515687) (lf 1515687)) (lf 12839492374438441861204) (lf 141304224768221)) (node (node (lf 8043618172539877081226) (lf 6862999537914772619308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 8781442890692871716878) (lf 139101174472885) (lf 139101174472885)) (lf 8634112179769926238370) (lf 9482770506747171569856)) (node (node (lf 6509797401) (lf 9372026976508780085344) (lf 6509797401) (lf 6509797401)) (node (lf 581701) (lf 120957285662756) (lf 581701) (lf 581701)) (lf 13429788191944845590572) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 8855193843688383250456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 9932275720) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704470204565) (lf 1153051255569743952) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 9150611967044938924060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 1153051255569743880) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (node (lf 6241361933) (lf 9371909854331165917228) (lf 6241361933) (lf 6241361933)) (node (lf 12819325087) (lf 120956211920916) (lf 12819325087) (lf 12819325087)) (lf 9003074083391570215076) (lf 3178773)) (node (node (lf 99517413499043) (lf 103358119960584) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679555) (lf 120958090969136) (lf 1679555) (lf 1679555)) (lf 62129856929839) (lf 3342687))) (node (node (node (lf 1105927) (lf 6641584557038233780252) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 999883785980035080) (lf 132504104607919) (lf 132504104607919)) (lf 15101255833) (lf 1040503)) (node (node (lf 7822230220957885309074) (lf 9371783745845017919518) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004373065261234) (lf 107761535320076) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 140202833862815) (lf 2105473)) (node (node (lf 990878240020267148) (lf 9371810779537410097204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 999880487445594132) (lf 141300197744817) (lf 141300197744817)) (lf 925799) (lf 3309861)) (node (node (lf 11342766243) (lf 13154803780) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 122059079008326) (lf 15906611405) (lf 15906611405)) (lf 9372026984762366017710) (lf 3187075))) (node (node (node (lf 1171595) (lf 9297933718055750565916) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 15972810760) (lf 1482805) (lf 1482805)) (lf 6376087579) (lf 16980598971)) (node (node (lf 1253401) (lf 9298113868637915480104) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 8191237151226128269324) (lf 68723839311925) (lf 68723839311925)) (lf 8657838175) (lf 70926621089889)) (node (node (lf 122606218076303) (lf 9298239982621621616704) (lf 122606218076303) (lf 122606218076303)) (node (lf 1859779) (lf 8191147086930162090010) (lf 1859779) (lf 1859779)) (lf 7449976939) (lf 3547567)) (node (node (lf 828759099802173604) (lf 1112511167039520838) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714383) (lf 8781532981377116962864) (lf 16040714383) (lf 16040714383)) (lf 7584194641) (lf 1134992877333479452)))) (node (node (node (node (lf 1204357) (lf 1144037459983581280) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1152998479010824200) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 999907975236288582) (lf 14295916693) (lf 14295916693)) (lf 2056437)) (node (node (lf 11812323468) (lf 8855392004271011168284) (lf 11812323468) (lf 11812323468)) (node (lf 1564839) (lf 120952453726216) (lf 1564839) (lf 1564839)) (lf 12839492374438441811996) (lf 141304224719085)) (node (node (lf 4093878299) (lf 9371756731943835041836) (lf 4093878299) (lf 4093878299)) (node (lf 7084401006900703232156) (lf 8781532962685419290638) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6778560549) (lf 3383707)) (node (node (lf 1297089471254331416) (lf 8855473108646722584676) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 581641) (lf 7305757420083579682852) (lf 581641) (lf 581641)) (lf 139104396091597) (lf 3359063))) (node (node (node (lf 2483101701) (lf 8855301930079440338968) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969049742) (lf 81369229328392) (lf 855780697969049742) (lf 855780697969049742)) (lf 12618104422856248672278) (lf 8389566517)) (node (node (lf 83417800140907063963435012) (lf 9298194926834138529820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 666609716033650700) (lf 16711622837) (lf 16711622837)) (lf 69825498701911) (lf 115457138711704186634747966)) (node (node (lf 51131384569877) (lf 9150666019036560490540) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 8191147083631627206676) (lf 17114325151) (lf 17114325151)) (lf 127008828350631) (lf 3375385)) (node (node (lf 125905692598437) (lf 1112492471449255948) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 12617121852) (lf 1695939) (lf 1695939)) (lf 69826438324271) (lf 3260781))) (node (node (node (lf 4764852231) (lf 8412471988117571960860) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607917) (lf 846766893925957640) (lf 132504104607917) (lf 132504104607917)) (lf 16711852185) (lf 2023655)) (node (node (lf 5838675991) (lf 9371954882630858309662) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 122055186694156) (lf 1548349) (lf 1548349)) (lf 9371954918371161194702) (lf 70927023808625)) (node (node (lf 990895282651824268) (lf 9298023806540972556346) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 8191345242015231868948) (lf 869299194305118384) (lf 869299194305118384)) (lf 843817) (lf 3244337)) (node (node (lf 11745419427) (lf 1112496871911751728) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 14898937936) (lf 7449747535) (lf 7449747535)) (lf 9372022478413690945710) (lf 3506557))) (node (node (node (lf 1206988890263601156) (lf 6862999529118679597084) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716973625493) (lf 1071953475719790600) (lf 101716973625493) (lf 101716973625493)) (lf 14832853147) (lf 16846250171)) (node (node (lf 12416393365) (lf 9298167911833444024360) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 8781541968785162420236) (lf 68723570810925) (lf 68723570810925)) (lf 8657838161) (lf 141304359002361)) (node (node (lf 855771350710796430) (lf 9372081002112122585152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839618) (lf 8191237158922709663770) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16846266603) (lf 3342661)) (node (node (lf 101166882300068) (lf 135804584968272) (lf 101166882300068) (lf 101166882300068)) (node (lf 14430150867) (lf 8191345257408394657840) (lf 14430150867) (lf 14430150867)) (lf 62129722499121) (lf 864785690951942188))))) (node (node (node (node (node (lf 155653) (lf 1144019867797536832) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 666609712007053320) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 8781641074365243818044) (lf 14698569875) (lf 14698569875)) (lf 141303419363565)) (node (node (lf 11611119757) (lf 7084387479601361141788) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 1071960072789655560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16846119067) (lf 70926889492573)) (node (node (lf 120407194837147) (lf 8855473075661373751336) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187765) (lf 1152998479011381260) (lf 106115557187765) (lf 106115557187765)) (lf 1859683) (lf 141304224686273)) (node (node (lf 2080612377) (lf 9372026969911710318676) (lf 2080612377) (lf 2080612377)) (node (lf 6912925767) (lf 990876586591518746) (lf 6912925767) (lf 6912925767)) (lf 68727060930667) (lf 3342667))) (node (node (node (lf 1335431) (lf 5829873772398985314328) (lf 1335431) (lf 1335431)) (node (lf 846773498580074636) (lf 846754799297871880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 1062970465587003472) (lf 16443482325) (lf 16443482325)) (lf 2023603)) (node (node (lf 1812111379) (lf 8412724189696705167388) (lf 1812111379) (lf 1812111379)) (node (lf 2023575) (lf 999920069864292360) (lf 2023575) (lf 2023575)) (lf 123709890928797) (lf 139104664527069)) (node (node (lf 33537051025421) (lf 8265006130714777223212) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 693635711844433940) (lf 8523341871) (lf 8523341871)) (lf 134706081079461) (lf 3260685)) (node (node (lf 15235080355) (lf 9298276037806919712880) (lf 15235080355) (lf 15235080355)) (node (lf 745551) (lf 999889283538616356) (lf 745551) (lf 745551)) (lf 9298240007368016167084) (lf 3244381))) (node (node (node (lf 4630683653) (lf 9372026936926361485336) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 1153002877057400840) (lf 62125695688749) (lf 62125695688749)) (lf 14430036119) (lf 16980549861)) (node (node (lf 99516339626131) (lf 9372062967922403770396) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622825) (lf 693631313797922828) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424664186958) (lf 140204578824383)) (node (node (lf 103914386186381) (lf 8855446057362144362542) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567473) (lf 7305793440084505690132) (lf 70922862567473) (lf 70922862567473)) (lf 1108016365720617126) (lf 3326235)) (node (node (lf 6641602578041397330052) (lf 81369229582356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925339) (lf 108864805060676) (lf 1925339) (lf 1925339)) (lf 110621361578709332299202606) (lf 3285391))) (node (node (node (lf 13356032135) (lf 6641602571436743295004) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497320616) (lf 12616957960) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 136353804877976) (lf 1153058410315284664)) (node (node (lf 14429659287) (lf 8264925063722461151272) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504365) (lf 792710505600253964) (lf 33539064504365) (lf 33539064504365)) (lf 9371950412022486253726) (lf 70927023611969)) (node (node (lf 6375596055) (lf 8265105220901695832128) (lf 6375596055) (lf 6375596055)) (node (lf 565315) (lf 108861986488346) (lf 565315) (lf 565315)) (lf 8120999977) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 107764152664132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989263) (lf 129757136912476) (lf 6375989263) (lf 6375989263)) (lf 62129856946225) (lf 3539327)))) (node (node (node (node (lf 548871) (lf 1144031962425442390) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 882782497342062600) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 999906875724660804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140753663541484)) (node (node (lf 9961593105864873598986) (lf 9297996768450533867548) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123072213014) (lf 999906875724562440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332555767837) (lf 114852675792889672658288700)) (node (node (lf 8043492070650799079562) (lf 9372026945722454507560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399665325) (lf 8781316789903305113614) (lf 103916399665325) (lf 103916399665325)) (lf 15772475619) (lf 141303419248833)) (node (node (lf 6509813785) (lf 9298185957018279116896) (lf 6509813785) (lf 6509813785)) (node (lf 1035945575395639430) (lf 8781641055673546145818) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429788193594314408036) (lf 3293521))) (node (node (node (lf 1597579) (lf 7084261376612771282968) (lf 1597579) (lf 1597579)) (node (lf 11142112670088899641358) (lf 1071934784021839880) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206597) (lf 1071978764487606352) (lf 134705007206597) (lf 134705007206597)) (lf 1859795)) (node (node (lf 10403111059) (lf 9298167905236374257692) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1071978764487606280) (lf 8120639541) (lf 8120639541)) (lf 9298167940976811344076) (lf 9445872513900345131196)) (node (node (lf 4093878293) (lf 8265096202707324796972) (lf 4093878293) (lf 4093878293)) (node (lf 12953575583) (lf 738671708118220820) (lf 12953575583) (lf 12953575583)) (lf 1099008066820260004) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 135799215603720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 107763951239216) (lf 876635) (lf 876635)) (lf 9298240007367613317292) (lf 3162463))) (node (node (node (lf 11074183301) (lf 8855148809891132719132) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783081) (lf 891797393312530440) (lf 106114751783081) (lf 106114751783081)) (lf 16711868629) (lf 16443547829)) (node (node (lf 117110136348821) (lf 8855211861385427648542) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559963) (lf 738667310071709708) (lf 105016045559963) (lf 105016045559963)) (lf 105785658228184424395685918) (lf 9445881521099733975230)) (node (node (lf 121506572181645) (lf 9297996781644673400884) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 891794095449096212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 843877) (lf 3326241)) (node (node (lf 8412526040113556504708) (lf 98416626106394) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832738501) (lf 129755526299716) (lf 14832738501) (lf 14832738501)) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 122891) (lf 8264916049926136627228) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 14764703752) (lf 1532083) (lf 1532083)) (lf 6376104027) (lf 17114833147)) (node (node (lf 14429708439) (lf 8265006128515753967656) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860077) (lf 8781496932788888633356) (lf 68723570860077) (lf 68723570860077)) (lf 6510338141) (lf 70926889525345)) (node (node (lf 87421577519247) (lf 9298167925027583557696) (lf 87421577519247) (lf 87421577519247)) (node (lf 1614019) (lf 130852219371546) (lf 1614019) (lf 1614019)) (lf 925737) (lf 3326269)) (node (node (lf 3288670217) (lf 108859637760070) (lf 3288670217) (lf 3288670217)) (node (lf 13893165199) (lf 7305793455477668479024) (lf 13893165199) (lf 13893165199)) (lf 70926084202545) (lf 864776899690758172)))) (node (node (node (node (lf 548899) (lf 1117015862219309152) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 999876089398525960) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509764628) (lf 8781641078763290329156) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 958547)) (node (node (lf 7600842271574514024582) (lf 9371810766343270563868) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 990900775847247880) (lf 1515671) (lf 1515671)) (lf 12839366271999406669852) (lf 139105067180253)) (node (node (lf 1286173) (lf 7084360466799689891884) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 7231970431693979353102) (lf 139101174472861) (lf 139101174472861)) (lf 1876069) (lf 9482770504547611443392)) (node (node (lf 6510092317) (lf 9298276029010826690656) (lf 6510092317) (lf 6510092317)) (node (lf 4765294601) (lf 130852890460196) (lf 4765294601) (lf 4765294601)) (lf 13429788193594314358828) (lf 3424597))) (node (node (node (lf 1089541) (lf 8264916047727113371672) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 846758097832804360) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002017000365523092) (lf 1153052355081388112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389599349)) (node (node (lf 1220629) (lf 9298185919634883772444) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1153052355081388040) (lf 12953526453) (lf 12953526453)) (lf 9298154428528259072156) (lf 9445872510601273245884)) (node (node (lf 6241624093) (lf 8855446056262632734764) (lf 6241624093) (lf 6241624093)) (node (lf 17114325179) (lf 122055723565076) (lf 17114325179) (lf 17114325179)) (lf 1099008066820014244) (lf 3195157)) (node (node (lf 125905692565667) (lf 135802974158856) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794253) (lf 122057602613296) (lf 1794253) (lf 1794253)) (lf 62129856897071) (lf 3514795))) (node (node (node (lf 1006706695) (lf 7084306414808068325404) (lf 1006706695) (lf 1006706695)) (node (lf 16174686383) (lf 1062934181702746120) (lf 16174686383) (lf 16174686383)) (lf 16711868569) (lf 974935)) (node (node (lf 7822230218758660702340) (lf 8265006123018195828766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 108861046964236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140202699612375) (lf 70927023841401)) (node (node (lf 990895282651873428) (lf 8855446060660679245876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557171377) (lf 1062930883168305172) (lf 106115557171377) (lf 106115557171377)) (lf 7584145449) (lf 3326245)) (node (node (lf 11745435815) (lf 655411) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 129755660517446) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462) (lf 3219847))) (node (node (node (lf 1269899) (lf 9371720694350722990108) (lf 1269899) (lf 1269899)) (node (lf 33538661720085) (lf 17180917768) (lf 33538661720085) (lf 33538661720085)) (lf 14967087323) (lf 17114816747)) (node (node (lf 1677893641) (lf 8855401018067335692328) (lf 1677893641) (lf 1677893641)) (node (lf 35738221912093) (lf 8781532961585907662860) (lf 35738221912093) (lf 35738221912093)) (lf 70925010313297) (lf 70926621089857)) (node (node (lf 122608365592731) (lf 9372026958916594040896) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 8117414153830718210074) (lf 1613893) (lf 1613893)) (lf 8255283307) (lf 3195205)) (node (node (lf 828759099802173604) (lf 1112519963132674118) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7584096337) (lf 891809488611885104) (lf 7584096337) (lf 7584096337)) (lf 7584194609) (lf 963857191004717086)))) (node (node (node (node (lf 1335429) (lf 1117024658312331376) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 666610811518697480) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 1062958370958999622) (lf 121510330785989) (lf 121510330785989)) (lf 2007267)) (node (node (lf 11812323468) (lf 9150539909450900865052) (lf 11812323468) (lf 11812323468)) (node (lf 1564823) (lf 122052099571720) (lf 1564823) (lf 1564823)) (lf 139103322218715) (lf 141304224719069)) (node (node (lf 6241361947) (lf 7084387488397454164012) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697964) (lf 999877188910710798) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 130307497681093) (lf 3227913)) (node (node (lf 1297089473536049180) (lf 9150621013826612281444) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 663621) (lf 8781496945983028166692) (lf 663621) (lf 663621)) (lf 139104396091565) (lf 3424599))) (node (node (node (lf 4630585349) (lf 9371810764144247308312) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731410598) (lf 990873288056143880) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12618104419007622332438) (lf 7852433461)) (node (node (lf 83418980732527781374738436) (lf 9150666010240467468316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526441) (lf 8117234002149041668108) (lf 12953526441) (lf 12953526441)) (lf 53332690001951) (lf 141304358985967)) (node (node (lf 51131384569869) (lf 9298239971626505338924) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 8781442893991406600212) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3408153)) (node (node (lf 125906229469349) (lf 98415686582284) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 122058407919676) (lf 1794255) (lf 1794255)) (lf 69826438291503) (lf 3309933))) (node (node (node (lf 10134610055) (lf 8486258964412544385052) (lf 10134610055) (lf 10134610055)) (node (lf 16174686381) (lf 882795691481792520) (lf 16174686381) (lf 16174686381)) (lf 16711950489) (lf 2023639)) (node (node (lf 5838725143) (lf 9372026940224896368670) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026805) (lf 130851279847436) (lf 35738222026805) (lf 35738222026805)) (lf 8265145767599913156766) (lf 70927023808609)) (node (node (lf 1302559) (lf 8855446063959214129210) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 8781650059574266019860) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8121098341) (lf 3309873)) (node (node (lf 15503515811) (lf 1112497971423395888) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 15838576720) (lf 5436465167) (lf 5436465167)) (lf 1974385) (lf 3539325))) (node (node (node (lf 1206988891270258698) (lf 7084360458003596869660) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915996881045) (lf 882808885621522440) (lf 103915996881045) (lf 103915996881045)) (lf 14967070931) (lf 16846119099)) (node (node (lf 101165338640532) (lf 9371954888128416448552) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570810909) (lf 990868890010124300) (lf 68723570810909) (lf 68723570810909)) (lf 15101321437) (lf 141304359002305)) (node (node (lf 999886538786652302) (lf 8412724220483030745172) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 954875284410613892) (lf 8781532969282489057306) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040943843) (lf 3162443)) (node (node (lf 1417261) (lf 135805524607056) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8781713125362212110384) (lf 14698586323) (lf 14698586323)) (lf 8657969233) (lf 1008911878976176192))))) (node (node (node (node (node (lf 548869) (lf 1008922874092453972) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 738667307118723080) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 891820483728162884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192107185)) (node (node (lf 7527046286980775231620) (lf 8264979100320919928860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 891820483057057800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224371956933029675162) (lf 70926889492541)) (node (node (lf 102815008776339) (lf 9150620980841263448104) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187757) (lf 8191345237617185357836) (lf 106115557187757) (lf 106115557187757)) (lf 15504023779) (lf 141304224555201)) (node (node (lf 4362330141) (lf 9298276022413756923988) (lf 4362330141) (lf 4362330141)) (node (lf 1035945575865442498) (lf 999883785980477466) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 68726792478765) (lf 3178833))) (node (node (node (lf 1597575) (lf 6198808653873847435288) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 882783596853706760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832803989) (lf 1071977664975962192) (lf 14832803989) (lf 14832803989)) (lf 2056419)) (node (node (lf 10134659219) (lf 8486511165991677591580) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361316282518) (lf 1071977664975962120) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 139103322218701) (lf 139104664527037)) (node (node (lf 51129237069837) (lf 8855301941074556616748) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 8117261028144852451348) (lf 8523341855) (lf 8523341855)) (lf 130307497435301) (lf 3293453)) (node (node (lf 1017911383462019235) (lf 9372063014101892137072) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 1071946878650286116) (lf 876623) (lf 876623)) (lf 8855504637150434525356) (lf 3277149))) (node (node (node (lf 10000375941) (lf 7084261378811794538524) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333661736) (lf 10334978056) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 122609976631495) (lf 16980549845)) (node (node (lf 99516339658901) (lf 9372080982320913285148) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 8117261023746805940236) (lf 16711622809) (lf 16711622809)) (lf 105784551419033653416149022) (lf 140203773386943)) (node (node (lf 121506572230797) (lf 9371954891426951331886) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575997) (lf 882786896194338836) (lf 8657575997) (lf 8657575997)) (lf 9076870067985174806694) (lf 3178785)) (node (node (lf 8412526040113757855906) (lf 98416223453204) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794187) (lf 13153992772) (lf 1794187) (lf 1794187)) (lf 132507192090855) (lf 3309935))) (node (node (node (lf 2751668233) (lf 6862963500321660567580) (lf 2751668233) (lf 2751668233)) (node (lf 434227) (lf 13153894408) (lf 434227) (lf 434227)) (lf 136354475983000) (lf 2056315)) (node (node (lf 10671546515) (lf 7084360464600666636328) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504349) (lf 8781442889593360089100) (lf 33539064504349) (lf 33539064504349)) (lf 1843297) (lf 70926889590897)) (node (node (lf 6375596047) (lf 8855401031261475225664) (lf 6375596047) (lf 6375596047)) (node (lf 581699) (lf 10335420442) (lf 581699) (lf 581699)) (lf 827433) (lf 3522871)) (node (node (lf 26940786647049) (lf 135802840023108) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731087) (lf 130856648556636) (lf 7449731087) (lf 7449731087)) (lf 8657969263) (lf 756690508633669660)))) (node (node (node (node (lf 286731) (lf 1080987063388209163) (lf 286731) (lf 286731)) (node (lf 59927477723149) (lf 891789696731021320) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544200348022960848916) (lf 1071964470836330564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 132507124990128)) (node (node (lf 11745353871) (lf 8265006121918684200988) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 1071964470836232200) (lf 1515699) (lf 1515699)) (lf 68725987057693) (lf 114852565098911132447113276)) (node (node (lf 8043618172539944263818) (lf 9298275998224501112872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138605) (lf 7231817309306648477710) (lf 106115557138605) (lf 106115557138605)) (lf 15504007331) (lf 9482770506747171700960)) (node (node (lf 6510092319) (lf 9150666047623862812768) (lf 6510092319) (lf 6510092319)) (node (lf 8486466157489704943750) (lf 103365099356196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13429734148749317144620) (lf 3342673))) (node (node (node (lf 1335443) (lf 8264852997332330070040) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 1152999578522468360) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330671253) (lf 1153043558988234832) (lf 121510330671253) (lf 121510330671253)) (lf 1859763)) (node (node (lf 14161207443) (lf 9371954881531346681884) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 1153043558988234760) (lf 3825541145) (lf 3825541145)) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (node (lf 6241361941) (lf 9298113870836938735660) (lf 6241361941) (lf 6241361941)) (node (lf 17114341567) (lf 8781388850795878055956) (lf 17114341567) (lf 17114341567)) (lf 1062975421309026468) (lf 3260687)) (node (node (lf 99517145063587) (lf 1466376) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175328519692063621130) (lf 108863462883376) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1957999) (lf 3211615))) (node (node (node (lf 13221666949) (lf 9371657643955939688476) (lf 13221666949) (lf 13221666949)) (node (lf 11879702697) (lf 84667764260872) (lf 11879702697) (lf 11879702697)) (lf 14430150809) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 9297933719155262193694) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393243) (lf 8707601870102859120652) (lf 138001394393243) (lf 138001394393243)) (lf 123710025195735) (lf 9445881518900173848766)) (node (node (lf 121508719730837) (lf 8855301945472603127860) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115691421873) (lf 8781541973183208931348) (lf 106115691421873) (lf 106115691421873)) (lf 6913040425) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 135800021450778) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906480325) (lf 13288210502) (lf 15906480325) (lf 15906480325)) (lf 140203773452495) (lf 3408249))) (node (node (node (lf 221195) (lf 8855211860285916020764) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 14898937864) (lf 1466531) (lf 1466531)) (lf 6241869851) (lf 16980599019)) (node (node (lf 14429642887) (lf 8265096200508301541416) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 7305793435686459179020) (lf 35738221977645) (lf 35738221977645)) (lf 70925010329681) (lf 70926889525313)) (node (node (lf 122606218076311) (lf 9371954901322555981888) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630403) (lf 7231916395095520575514) (lf 1630403) (lf 1630403)) (lf 991273) (lf 3350935)) (node (node (lf 97318121824421) (lf 135802974240838) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 882802289357127728) (lf 16040845519) (lf 16040845519)) (lf 62129856716849) (lf 954848892238331932)))) (node (node (node (node (lf 1106053) (lf 1135030260728823904) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 1062926485121237000) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804051) (lf 8781650085962545086532) (lf 14832804051) (lf 14832804051)) (lf 1007699)) (node (node (lf 11879440525) (lf 8265096193911231774748) (lf 11879440525) (lf 11879440525)) (node (lf 2023609) (lf 999907975236206600) (lf 2023609) (lf 2023609)) (lf 12839492374438441861148) (lf 139105067180221)) (node (node (lf 1946378261) (lf 8855247897879028072492) (lf 1946378261) (lf 1946378261)) (node (lf 139100905971869) (lf 8781496933888400261134) (lf 139100905971869) (lf 139100905971869)) (lf 7315693637) (lf 9482761497348356702400)) (node (node (lf 6510092313) (lf 9372063005305799114848) (lf 6510092313) (lf 6510092313)) (node (lf 663623) (lf 792723699739787300) (lf 663623) (lf 663623)) (lf 139104127639781) (lf 3490133))) (node (node (node (lf 872488965) (lf 8855211858086892765208) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 882786895388639240) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 9445732885811436437596) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 46732801155093) (lf 8855473069064303984668) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 5682263784414951669772) (lf 12416622761) (lf 12416622761)) (lf 9298167940976408625308) (lf 2089087)) (node (node (lf 33537050976269) (lf 9298167914032467279916) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819226783) (lf 7305703368091958116372) (lf 12819226783) (lf 12819226783)) (lf 1892455) (lf 3227925)) (node (node (lf 125906229436579) (lf 12013142024) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925325) (lf 140749300564016) (lf 1925325) (lf 1925325)) (lf 69826572574799) (lf 3195245))) (node (node (node (lf 1543626759) (lf 7822176177757792567324) (lf 1543626759) (lf 1543626759)) (node (lf 11879686313) (lf 1071941381091704840) (lf 11879686313) (lf 11879686313)) (lf 16711950549) (lf 2040055)) (node (node (lf 7822230220957683957892) (lf 8855301933377975222302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126003273486450842) (lf 9395896332) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 122610245099679) (lf 70927023841393)) (node (node (lf 990895282651873420) (lf 9372026952319524274228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728433) (lf 1071938082557263892) (lf 141300197728433) (lf 141300197728433)) (lf 991335) (lf 3440943)) (node (node (lf 11342766215) (lf 1466448) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 130855172161606) (lf 15906480269) (lf 15906480269)) (lf 9372026984762365821102) (lf 3416479))) (node (node (node (lf 1155085) (lf 8264925057125391384604) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 882802288551657480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853203) (lf 17114816731)) (node (node (lf 10330428896601853558792) (lf 8855446054063609479208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 891789697402585100) (lf 68723839311917) (lf 68723839311917)) (lf 6510321745) (lf 70926620958785)) (node (node (lf 122606218043535) (lf 9298276011418640646208) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910645915652) (lf 8781496940485470027802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040960235) (lf 3227973)) (node (node (lf 96768366002340) (lf 120958292295760) (lf 96768366002340) (lf 96768366002340)) (node (lf 1513271053890756686) (lf 990888681219424304) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186193) (lf 1008893187278503966)))) (node (node (node (node (lf 1597573) (lf 1144046255204073483) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 693632409685573640) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 1071965570347958342) (lf 121510330785941) (lf 121510330785941)) (lf 2007251)) (node (node (lf 1441934) (lf 8265105201110486532124) (lf 1441934) (lf 1441934)) (node (lf 2023615) (lf 129749620490248) (lf 2023615) (lf 2023615)) (lf 139103053766869) (lf 141304224653533)) (node (node (lf 15944730714125) (lf 8855274919476792344620) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401632412) (lf 1071934784022380558) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 130307497681061) (lf 3178765)) (node (node (lf 1297089473536032792) (lf 9150666049822886068324) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 5436383241) (lf 882795692287361060) (lf 5436383241) (lf 5436383241)) (lf 139104127590605) (lf 3539287))) (node (node (node (lf 1409392645) (lf 8412724187497681911832) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 999880487445102600) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967038163) (lf 16980582645)) (node (node (lf 83418980840616371656237074) (lf 9298239962830412316700) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953526425) (lf 84671790792716) (lf 12953526425) (lf 12953526425)) (lf 69825498701855) (lf 141304358887647)) (node (node (lf 86322065875085) (lf 9372026947921477763116) (lf 86322065875085) (lf 86322065875085)) (node (lf 8657575999) (lf 7231970434992514236436) (lf 8657575999) (lf 8657575999)) (lf 1108016365720846534) (lf 3162395)) (node (node (lf 125905424130181) (lf 135799081926668) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925327) (lf 129754989428796) (lf 1925327) (lf 1925327)) (lf 110621361578709332567834702) (lf 3342701))) (node (node (node (lf 11208351879) (lf 8855193845887406506012) (lf 11208351879) (lf 11208351879)) (node (lf 12953460905) (lf 990882084149297160) (lf 12953460905) (lf 12953460905)) (lf 136354475983060) (lf 13872528070710259515448)) (node (node (lf 10268893331) (lf 9372080983420424912926) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026797) (lf 140746884644876) (lf 35738222026797) (lf 35738222026797)) (lf 9371954918371161194654) (lf 70927023808577)) (node (node (lf 2080595983) (lf 9372026955618059157562) (lf 2080595983) (lf 2080595983)) (node (lf 1153027620231151792) (lf 9445795896623801139220) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 925797) (lf 3424565)) (node (node (lf 11745419399) (lf 1112519961656279088) (lf 11745419399) (lf 11745419399)) (node (lf 7449731143) (lf 15972810832) (lf 7449731143) (lf 7449731143)) (lf 7584211053) (lf 3359103))) (node (node (node (lf 9887652997285959254020) (lf 8264952078723155656732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460773) (lf 891816085010481160) (lf 134702859460773) (lf 134702859460773)) (lf 16846151899) (lf 9372081034554964132026)) (node (node (lf 85232590831888008332066826) (lf 8486529186987256873000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 999876089399083020) (lf 68723570745373) (lf 68723570745373)) (lf 17248821471) (lf 141304358969537)) (node (node (lf 999903581552459926) (lf 8855446078252865290324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 891797393983979546) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16846282987) (lf 3195211)) (node (node (lf 33538393350181) (lf 130853897093200) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 7305793462074738245692) (lf 14295916691) (lf 14295916691)) (lf 8657969201) (lf 1080969473014235200))))) (node (node (node (node (node (lf 155655) (lf 1135023663659057236) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 9395339272) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 8781541999571487998020) (lf 1744981) (lf 1744981)) (lf 141303419363505)) (node (node (lf 1171471) (lf 8855274910680699322396) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 107757508788232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810525) (lf 70926889361469)) (node (node (lf 120409073901723) (lf 9150666016837537234984) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187741) (lf 8781650055176219508748) (lf 106115557187741) (lf 106115557187741)) (lf 15772459235) (lf 141303956250817)) (node (node (lf 6509813789) (lf 8855446079352376918102) (lf 6509813789) (lf 6509813789)) (node (lf 963883583311200390) (lf 1071941381092147226) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129722662957) (lf 3211601))) (node (node (node (lf 1204363) (lf 7084252369413516525592) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 999877188910170120) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 1153042459476590672) (lf 16443416773) (lf 16443416773)) (lf 2056403)) (node (node (lf 10403094675) (lf 8855446047466539712540) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1153042459476590600) (lf 1515577) (lf 1515577)) (lf 139103322218653) (lf 139104664395965)) (node (node (lf 51131384569883) (lf 9298023798844391161900) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 8191048004439824875540) (lf 12953575611) (lf 12953575611)) (lf 134705543946405) (lf 3326221)) (node (node (lf 29140078370853) (lf 9372081028500401651824) (lf 29140078370853) (lf 29140078370853)) (node (lf 647179) (lf 8781641061171104284708) (lf 647179) (lf 647179)) (lf 9298240007368015970476) (lf 3293533))) (node (node (node (lf 11074117765) (lf 7895918118056491204636) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 846761396367736840) (lf 106114751783085) (lf 106114751783085)) (lf 9076798001593970114710) (lf 16980549813)) (node (node (lf 99516071190661) (lf 7895981169550786134046) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 8191048000041778364428) (lf 1531963) (lf 1531963)) (lf 105785658228184424664186910) (lf 9445881521099734106334)) (node (node (lf 121508719730843) (lf 7084387492795500675124) (lf 121508719730843) (lf 121508719730843)) (node (lf 8657575993) (lf 8191237155624174780436) (lf 8657575993) (lf 8657575993)) (lf 7584145509) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 81371847065620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925259) (lf 120959433146436) (lf 1925259) (lf 1925259)) (lf 140203907735783) (lf 3359091))) (node (node (node (lf 9740061028098481635332) (lf 7084324429206577840156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 13288128520) (lf 483379) (lf 483379)) (lf 136354475966616) (lf 8523849851)) (node (node (lf 14429642899) (lf 8855247895680004816936) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 7305757406889440149516) (lf 68723570860085) (lf 68723570860085)) (lf 53332690051153) (lf 70926889590881)) (node (node (lf 6375858207) (lf 8855446067257749012544) (lf 6375858207) (lf 6375858207)) (node (lf 680003) (lf 120956614574106) (lf 680003) (lf 680003)) (lf 991345) (lf 3440955)) (node (node (lf 3288670245) (lf 1112511166905303108) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 140752253354076) (lf 14966972615) (lf 14966972615)) (lf 7584211025) (lf 774704907143184412)))) (node (node (node (node (lf 286739) (lf 1080987065200279648) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 76971182751752) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262509879316) (lf 1153029265336959044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140753663541424)) (node (node (lf 13892837519) (lf 8855301932278463594524) (lf 13892837519) (lf 13892837519)) (node (lf 1564857) (lf 1153029265336860680) (lf 1564857) (lf 1564857)) (lf 68725718556701) (lf 141304224768237)) (node (node (lf 8043618171440365453450) (lf 9372080988917983051816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 9530114062) (lf 106115557138589) (lf 106115557138589)) (lf 15772442787) (lf 9482770506747171700928)) (node (node (lf 4362313753) (lf 9298240000213807661152) (lf 4362313753) (lf 4362313753)) (node (lf 5436399685) (lf 11006509092) (lf 5436399685) (lf 5436399685)) (lf 13429788193594314407980) (lf 3375445))) (node (node (node (lf 1597603) (lf 8855148807692109463576) (lf 1597603) (lf 1597603)) (node (lf 131403519221927) (lf 693635708220506120) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 1071986461069115472) (lf 134705007206549) (lf 134705007206549)) (lf 1728691)) (node (node (lf 14161240211) (lf 8855464061865049227292) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1071986461069115400) (lf 8120639529) (lf 8120639529)) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (node (lf 4093878285) (lf 8265105209906579554348) (lf 4093878285) (lf 4093878285)) (node (lf 12819325103) (lf 9932767252) (lf 12819325103) (lf 12819325103)) (lf 1099004218327990436) (lf 3326223)) (node (node (lf 125905424130211) (lf 2023432) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695949) (lf 11811815472) (lf 1695949) (lf 1695949)) (lf 69826572574827) (lf 3318163))) (node (node (node (lf 13221798021) (lf 6346436651858344083484) (lf 13221798021) (lf 13221798021)) (node (lf 12953460911) (lf 990876586591076360) (lf 12953460911) (lf 12953460911)) (lf 16711950551) (lf 991351)) (node (node (lf 7822122132367603810436) (lf 9371720695450234617886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855787295844221082) (lf 103363488743436) (lf 855787295844221082) (lf 855787295844221082)) (lf 123710025097375) (lf 9408965512754617893054)) (node (node (lf 121508719730829) (lf 9298023803242437673012) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197744829) (lf 990873288056635412) (lf 141300197744829) (lf 141300197744829)) (lf 8121098343) (lf 3227941)) (node (node (lf 3154452519) (lf 1112510064575086618) (lf 3154452519) (lf 3154452519)) (node (lf 13758931085) (lf 120959567364166) (lf 13758931085) (lf 13758931085)) (lf 9372026984762366017742) (lf 3449251))) (node (node (node (lf 1155211) (lf 9150359765465805717532) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 15838576648) (lf 1466515) (lf 1466515)) (lf 6376087635) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 8855392010868080934952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977629) (lf 882782498147827724) (lf 35738221977629) (lf 35738221977629)) (lf 6510338129) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 9150666030031676768320) (lf 105014032031887) (lf 105014032031887)) (node (lf 1728707) (lf 792718202181648410) (lf 1728707) (lf 1728707)) (lf 1925227) (lf 3522881)) (node (node (lf 101716705222821) (lf 1112510067527876678) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 8191237171017337569328) (lf 14966972559) (lf 14966972559)) (lf 8657969261) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 1144037459110920203) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 1071933684510195720) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916741) (lf 990900775847329862) (lf 14295916741) (lf 14295916741)) (lf 111830139851395718072385586)) (node (node (lf 1163404) (lf 8412670146501176623132) (lf 1163404) (lf 1163404)) (node (lf 1466535) (lf 1153030364848504840) (lf 1466535) (lf 1466535)) (lf 12839492372788973043740) (lf 139105067049149)) (node (node (lf 1946378253) (lf 9297969755648862617644) (lf 1946378253) (lf 1946378253)) (node (lf 139100905906333) (lf 8191237152325639897102) (lf 139100905906333) (lf 139100905906333)) (lf 7315693605) (lf 3547567)) (node (node (lf 1297071879068287000) (lf 9372081019704308629600) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 5436399625) (lf 8117360116132747804708) (lf 5436399625) (lf 5436399625)) (lf 139104396091621) (lf 3539285))) (node (node (node (lf 1409359877) (lf 8265006119719660945432) (lf 1409359877) (lf 1409359877)) (node (lf 131404458745999) (lf 891794094777597960) (lf 131404458745999) (lf 131404458745999)) (lf 12618104422856248672326) (lf 8389566549)) (node (node (lf 46732801187861) (lf 9150620974244193681436) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 6936642381429482881036) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 70927023726687)) (node (node (lf 51129237020685) (lf 9371954890327439704108) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 792714903646765076) (lf 17114325167) (lf 17114325167)) (lf 131407143526599) (lf 3326229)) (node (node (lf 99517413531813) (lf 16576544776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679499) (lf 107764756545596) (lf 1679499) (lf 1679499)) (lf 69826572574767) (lf 3244397))) (node (node (node (lf 2617368583) (lf 8264898035527627112476) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 11006148616) (lf 12953460909) (lf 12953460909)) (lf 15101239449) (lf 2089207)) (node (node (lf 7822230220957885309060) (lf 8855446048566051340318) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078618) (lf 120955675049996) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140202699579551) (lf 70927023841345)) (node (node (lf 8117414155484147122316) (lf 8855301948771138011194) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197695665) (lf 1153002877057892372) (lf 141300197695665) (lf 141300197695665)) (lf 8121016361) (lf 3211569)) (node (node (lf 15503532199) (lf 2023504) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 14764703824) (lf 6376005711) (lf 6376005711)) (lf 9372026984762097385646) (lf 3441021))) (node (node (node (lf 1206980094170578948) (lf 9297942725255005323292) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447589) (lf 990888681219162120) (lf 103916265447589) (lf 103916265447589)) (lf 16846135515) (lf 17114816699)) (node (node (lf 10268893333) (lf 9150593959243499175976) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 8117459182130410602508) (lf 33538661785629) (lf 33538661785629)) (lf 8657838173) (lf 70926084087873)) (node (node (lf 122608365592719) (lf 9372062987713613070400) (lf 122608365592719) (lf 122608365592719)) (node (lf 125908377247941) (lf 882790194729222170) (lf 125908377247941) (lf 125908377247941)) (lf 15906726115) (lf 3260741)) (node (node (lf 101166882300070) (lf 122057803939920) (lf 101166882300070) (lf 101166882300070)) (node (lf 5839167571) (lf 1071953475720052784) (lf 5839167571) (lf 5839167571)) (lf 70926084186161) (lf 1144001176099864606)))) (node (node (node (node (lf 1138823) (lf 1135043454868357240) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 738668406630367240) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1153030364848586822) (lf 117112149942421) (lf 117112149942421)) (lf 2056439)) (node (node (lf 1441932) (lf 8855401011470265925660) (lf 1441932) (lf 1441932)) (node (lf 1368215) (lf 130849266335752) (lf 1368215) (lf 1368215)) (lf 121510733455517) (lf 141304224653501)) (node (node (lf 33537051025429) (lf 9297996777246626889772) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298010295745849426076) (lf 6936669407425293664276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 125909316706469) (lf 3195149)) (node (node (lf 11208532131) (lf 9372026978707803340900) (lf 11208532131) (lf 11208532131)) (node (lf 565257) (lf 891802891542118436) (lf 565257) (lf 565257)) (lf 139104127590573) (lf 3178845))) (node (node (node (lf 2483134469) (lf 8855446045267516456984) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 1062930883167813640) (lf 1450033) (lf 1450033)) (lf 14430134471) (lf 16712114405)) (node (node (lf 83418980840616371656237060) (lf 9372026939125384740892) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711688377) (lf 6936669403027247153164) (lf 16711688377) (lf 16711688377)) (lf 52232909938719) (lf 141304358887615)) (node (node (lf 103914386186389) (lf 9298276000423524368428) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575929) (lf 8117414150532183326740) (lf 4362575929) (lf 4362575929)) (lf 1108016365720846502) (lf 3195163)) (node (node (lf 125906229502117) (lf 1112510063635562508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695883) (lf 130854501072956) (lf 1695883) (lf 1695883)) (lf 110620845065368920025317422) (lf 3162479))) (node (node (node (lf 13355835527) (lf 9150341751067296202780) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607913) (lf 1071946878649925640) (lf 132504104607913) (lf 132504104607913)) (lf 123159665344664) (lf 16712114361)) (node (node (lf 10671562903) (lf 6641602578033813061672) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026781) (lf 7231916387398939181068) (lf 35738222026781) (lf 35738222026781)) (lf 9371954918371161129118) (lf 70927023743073)) (node (node (lf 6375596059) (lf 8265096213702441074752) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 738675006653104154) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7584129065) (lf 3506485)) (node (node (lf 15503581351) (lf 1112510066856788028) (lf 15503581351) (lf 15503581351)) (node (lf 5302181903) (lf 17180917840) (lf 5302181903) (lf 5302181903)) (lf 70926084202605) (lf 3383707))) (node (node (node (lf 10537246853) (lf 8855247889082935050268) (lf 10537246853) (lf 10537246853)) (node (lf 134702859460757) (lf 990895278289027080) (lf 134702859460757) (lf 134702859460757)) (lf 14967070875) (lf 2072701)) (node (node (lf 85232590957989897477251082) (lf 8855464068462118993960) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919622172) (lf 1062926485121794060) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 17248821469) (lf 141304224751841)) (node (node (lf 999903581552459918) (lf 9150593983432754987092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 8117459189826991996954) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1126030764565946594) (lf 3260747)) (node (node (lf 59926672416805) (lf 135805658841168) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 8781532987974186729532) (lf 14698602707) (lf 14698602707)) (lf 7583965233) (lf 1116998270033264704))))))
set_option maxRecDepth 524288 in
private def p20494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4460398110871b0db41c6438586da0e12367c0711875024e03880928d8f195c36342d784d60b5a16ac26b05a91b2632b86ce880b195c364410b80e6042a1b7c36f08090216037808486f70dac1bd46cd8cae1b32058c26f01610a1613482848a8319642a045458cb2151229ec6590a7918b632c8c388a7f196429f438b86da0e2a1c3c36d070d14461b8851086f30dac1bc438186d60e021bfc36b06fd0df61b5837c834b09b40d244478cb6111a311c6230c59204e1b588128a9b0dac2a64d0f8a76078a686c3e90791339623b8ce49a170db44094ccb8796332a684c22d18d91f163d787c49a0f0dac21083808b831adc2e04d0587e208d42e94d038096071a680c6430d5533fe1b583cb0842013c1bd41cd8d1212520e2c1cd0036071267ec16b0549339623a86308ee304bc672476585161dc43b2473f8fa61cfa67dc02d01a5320615d83588f4332043d04cf999f22afc08d8ae899f3045c0988b728e3f1f4c38f41b9837207d267bc36f079132ee1b5804f06f91f0e0398cba8f4b1e943e1877699eb33d45828127158d33d6091813b1711243e33a8282921b243447c86db121d33ce35f82370ba9337615e8cdd01f50b4e135833105a52b16097811902662b12678c4f7092908ee148823a99df0fe43184c9989f63262676c045027a029c06a4ceb81be0cd40bc4ce9823204cc5c14ce787322a62672c1191585338e08c812b164533862498cdf99921e1a3dac7b50fa61e1a3e4c3cb0f911cce3e9873299bb0a6c1ac47c986d61f242554cdb86720a0a66cc7230e9206723e4c42b0836335a39ac7c90e691e6e3e7879a85a309ac168473d8e7a1f443a24cc58d7a33123a5c76d0e95335e1e48cd58afa15ec3184cd38682066a3c8c27905491c6638c879099a31af42ea4ccf8ce20b42666c4e90929327e13c80d2874f0e9c1d18c9e8e4f1db43934ccb884212b23a4c7c30e9133263e987a0998f314c24a4b4d82562d32662c4fd09bd330e23984de998304cc24a4cbf80e6029c4744cbd847e027a65dc0a708fe042a271c65b0cae138a65cc65b0cae1362316c2970c5a14fa61ac4f91869327608b87ff014632723a0c7c30e8132de30385d4996b110426c4cb384721762658c429019d163e344820d0276163c61f807a995f09bc1368030995b30fc2c7475b8f5e1d6a63ac02700320f540424813809a0f2c216837a8fff01a401e812900ed1eee01e807d187e1632365c7af0f7513861e7808489bb013c1bf430b89c20eec26e42cf8cae0ccc63a42838cae1b2a0d8c26b06160a1414182cf009606c405380308ddf09a406282b7050905fe3ff817f0dde204a655c3c5076e109425947838f060eb2654c7270eda1e3238dc7c90e35329e3e987b4994b01cc038832b01d605e2015c3c5077e00ac19684d88fbf114427142c984ce0b223eec7df0fb91ffe0bf87fe994711c40b480fc99430a6c1af4c9f814603f264bcc9700f11dce3e98772993b03f464dcc430e39326621284ac992f1c9c3b687788ebb1f3c3ae4c95816a09920e9c32903a5322614d80fa8497036c1fb843a83a7074c125823898e719546394c7183e60a641af42c1858203ea40dc4150c61203e31386ac858719541618c728ffb0cdc2e947fb8ff6203c40d86f50ff91fee6388c890de21fea644c6f30dea203a3b0c299051e07da2a1c7610a85198e32a82c30cc5200e32a86628ec33224401471782722b1213ac7170ec1099613282749927195c33586c68fab1f543c84c9184c20d72647c26906220acc323828498ef196463b4c8d95ae046c55e480390061bd440c4c8b8c861ab2144c2690511322636d86dd0ff531e6039826b18f1200613482b3050905fe0bf88150dd21fea0bfc6e70dea20020bdc17b053605fa643c391073e299a642c19919071c7c640c7d30e8d2c7e58f8125167d31fe32386ac98fb191c33586ac8edf1c5c3b74c7b8a0a14a263cc327059d1f1e32a863f18ee0a44331473b8caa190415c86628e331f5439d46178e321f1c30b47398f321ce263bc5050a8131d633b86ca98e718f433146298c520a9262ec07100de025a015c3c5077e01cc038802b0052007c00b84db18ba05e2143c64b050d31c63ff86f71025207e1348282850f09a414346ef8dde207a637c071107b01bc04d47998fbe1e62419c66b0d91161e419883f0b0e20f2636c19f03c523a623c810a8d6709ac168861f05491abe35986190d5d239642988e505ca23a2635c6430d6231a6312852a98cf09ac16745338c8a1ac2296c65903b6143429f43618a5a186c299435d86c20a3c1ae4c6592da26443798994934725bc4d186d71349318e324852898c30b040fb4c5f86ae0d44152482188820e1a3bac7c90ee91536024854c8eab0a2c3aa87cf0ec50e261b683888a87208440986e30ffd07e60eb854283eb07d414881f898bb037c06e84db078a00c262dc1df0a0a14fa62cc5150b19315e159835a98ab1c8c629c7c30f49314628b81e90351313e2ba83c88ea31ebc3a84c4d88f618c2625c47f079101e603480789893178c2c64c4781e60662622c71d0e531f443944c438fa21cf2620c73f0fa61caa61fc7bb0f5e1c923a7c7c90e9d10e61fb8438987b19640eb82a498770fc404941af835e06f4018454d879e0df22a3c5471342157c48245478a8e15344834c3983ae14fa61bc08302b1) (ReplayFast.packedGroup 6 0x84c70042ef90ca2444177891a81c30384493891705b6247a070c0e112360b9c48940e185c20bc448840dd81c203740184e45808201e2721ce39180a2a1a350c6a1095d1efe621872907c61efa720c6031c0138fe07380309c7b14dc1c645d98cb2195c2ec4e3b87b6022a602c39f0732301271cc39b1c6f0e541d08a8490fb21f444282e7115538d62a885670ad62412719c3c3077638c632c86570b9d38be03083889b93012c06646b998821ae2067c04b01a2033c1348dc89c5b38b4717856b0aba2402717ce2d120e15944ce4e2d8ace15b42b088fe9c570dec2984e298ae20f643b14e278bf20fd265bc6bd196d38960ad84350995388e3dd80fc9c43049423680fc9c3f04dc70b8c550925387623583d70ef912d62258386895f12bc1d984b4998f01046f043ad998e0eb2656ccad00f934ae2368d2a9c371e9424b4e1999520fd270bc03d026e01da70ac04100ed0e9e0798115014602ec398872918860e9a2d5c73b0385168e2d183b50b55384e2e48e1183be14fa707c47f021907660188caf03b20a92706c66d0cde0f22705c3230ca1382600a80230395381e1b583cb079130fe01f8517187d3816187835a8ccf199c3284e038b8e1b32700c5750b4d37fe3358282999b11ac6664dfd88e637ee1f683c89bf3339434984aa9bef00fc10580789beb08440424df386de359a6ecc4ff1bb137c62b7867f0b4d37be1b78d689b7736ec64e4ded878616926f5c479095937a6022814b0109379e20a84231ad1107e218841e9bcb04f464e4de3806a378609880769bbf11e40874d2d87da34b26b3c5ab0b4a19b46b3441b8af215dc215841b0c613776397878c9bb7057404447538ea61ef26ecc69d0955363e2928d8e9baf1e4c0884dd5995201da61fc58d187e01e26e9c46d0ef9374601e807899af0db466b4dcf88fe06026e6c5750ba91f0e0b887c29b970eec0478c9c99db012467641bf8c9606fa6e4c0a50549371e07880d29b8b14143184dc388fa11ec6d9477b8d961dea1efc05907be02226e0c443070d347e2728466993311cc0a58c9899db029c6768d1f09c106fe0df881e99af0fa466b4d75821e35d40854dbf8efe1e7a6dec0a31b250cce33b8333080936ee198810e9b73018c29f83849b6f05942758d829b6b120c2408db38a3614843184db18e5e1ea21d3c053074d36be0ae88209b5b10841bd450d83b614340d24dab89f612aa6d4c6a3084612ca624c5711891369e321852a9b4b0f843b14da3856e0a1239bc7370f51368620e8d689b3f05d40bb82a49a6713ac6994d9d8282366e053810e9b330f24087867905a1365e0da80309b2b057c23887b29b27057c23880fc993f13fc25540f981f2327a02dc05b00ba0a926b8c3cd1ae1364602783b309061204688838099fb05bc67e4d8f842607126c6cd690791362e02683cd1b1310a41bd4d878e7a06626c2c46d02ba349c07e40f781f203dc1524d6d86da35b26c1cd7b1b0306646bfc7490e5935f603182a49af70f8c6bd43a782ba0e9c0444d7b82ca02226bcc43d06dd31160448c4500ed10be1e886a3085e12ca625c073189535de259810f1aeb0cc43c94d739a0618c26b8c5251a7935be1ea821f008e02126b6c5751a1935ae066864d019d35a62bc8d678aee18c26b2c0cd019e193440f4d638c960a226b0cce50c6215e41e44d5f8ac2217a6aec77d0f59356e1b583cd0791356621f836e996301346584cbb879a32ea6a9c3e31aa5340e054836e9977149465d40d79a060a12068c0d7003203426abc4810c6135561e885a119ef1a8c3498ce519ee18c269ec575042634f26a9c169011135461be837b0792146c29083fb08fa18c26a7c4090175353634e85a09a97013c29283809a9334d41bc47138e2a1c4c33586c89a8f0ccc33b86c89a8b141429f4d438df21ab26a0c429070134fe2ba8d3d8c0a169269dc741075934e628985a49a6f15e42bb8d35882e109c3184d3388d6124a3bcc7791a631c9c03b4d2f888603ba322c6450d5934b635e84d89a57028c09080fc85a719ec1694d2981ca03a40184d278e821cb40444d0780920f4c6834d258c9210ca625c3ed1895348e324852a9a4311041c24d1f819e192c0df82b7103d347623587829a370fac02f8227012534660cf80309a2f11b407f441f883e18c268ac04d0701344e1d584949a23147c293863099e710241ba4ccf8c7e328e282852a8fc3003c0d4428b85161f8264ec0a70215316e01a807698770f2c026842d0701208602980888fa70fa41c347d187d6017c04947cf8cee0ccc16847bf82d21ae43ddc00701111ece0368c9c8f5f01a43dd47ab87e233ca125c65304951ae60368ca28cbb0f9c410437586c60dd221bc653086d10e632984388c9f193c32e443b8ca610ea328c6510d7103fe03680fe81fb01b407e408b80d6022a044c06b011101de034807680f701a403d407d80d201f23c9c26b199d0a2e3e7828a8edb1f3c3c9476b8eda1daa3a9c76d0ea51d0e3b687428e6f1db439b472f8eda1cba3bec7d30ef91d363e9874c8f2b1ecc3ca47698f5e1da23b1c7d10ec51e063e887be8eff1f443d543ad8efe0eb23bec77d07591dee3c083ac8ec71dec1d6428b8ec60a2a270c06f09c120ce32b883289bb0dac26e48e980e623a261cc65918b507e632c81f8821b01cc086410980e60422087c073021d)) (q (ReplayFast.packedGroup 6 0xf762b883dd0ef93d26385835c9e8f0cb43664f3d88323cf27a2c04b0f213d0e33c82d49e8314ec1c64f3f814e05f279ec0a91af13cee0d08510887b10f46964f3982320672797c06d1e5d3cde02f844107193cd6360867c9e67035401681ca9b3704f46cd4dc7833202846e34f3180da11c46ae8d3a9e5f11b47144f2d84d209b40e44f2b89ea2fe2794c13f021d1c3e35a870e9e2b039478a4cd382be334a68dc15b1a353bfe01681c299a70464669417782ee26ce11b87d08f2301c40a08cbf014e03540b5816f0f210e3e1ce838f1365353e1f58efe87230e6c1c889ec8077046c01d80f30146353a3dec46d1e511e860ce87a109311dae3b587bc80131c6c0044f298236124a6bbc4251aed3a0e1e98e829e4f0d24278819a9e4b051c27f86a09e4713ec1e98473029e12b2790c3d3028a11e42594f1f8256067269dc15f08e213123a7c06d08e234ec6de400d8e9e00340d44f1d825a10246994f1b828a11e40864f19889212ca773c06d1dcd3c5e0a3810c9e2b0cc4082817c9d830f4c7604f13873e283a788c39f073629a2787c12f033539f623c8e7c9b3b11e46ce4f0d89ee3c2e1a2819a9b2f07046cb4f0984d209b40e54f0783de09e40e24f059dbe043c0578d689e07081c5c7411182b204440aa4f0187660f0c2d34eff8cb2196c02f838c945f048c09a8a2e977f2efc5c94efd88da11ac5284efb89ce13cc5564ef989da2f825dfc207177d3bde10b86a90b453bd626884d708c13bce32c838c9de3085c3f84d6187a23582777caa30cba2a4a776c1311a653bae1e885a1078612aa761c3af1d85334630483ef046a15d46684ee9947229346de8a9a9dcf11c43b14ee5873e2a6a768c1ef1da13b8e236846b170903fe238815f01fd3b86134826b063d3b7e137826b021d372607280df1b9130d62778c349db7029c09f8eda9dbb029c76dc04b04f6035276cc4831aad39b62778e6c9daf01d404f4ed587660f0c2d44ed38f0e39ba73ec071197e050473e4e199c3201da768c2770389044605381109d9f192c40f4ecd8c3218942974ecb81ca0dba764c41509653b1e32d80eb05493b1634f8dfe8b830f842e04e9384f60712730cca91cfd361608d8d8490c7324c74942df90c60b7a61fc20b187d33b667683808b1f01a42c747ed82261fb2702c0351cc10e9e01b83a6980b0e846024cf385663812021c04319e538f61f48e3c9af311ec6bc4c9987a632626c4c04d1b1137a61e98de89d0b0f4c7424e9186223a4272dc0491cb50e061e783809d870ef42d347f187a21fc206bc0d703893b0623c8d0c9d7f1aa47574ebd8bc616fa75dc46b09893ae63bf84c89d6f16dc26449d38736274a3fec7fd0b9d18b6282862c9ceb012c73a4eb589e60fd2759c4f50925138602484e0997f050465f4eb188ee36ca6d5c4731b553abe23c814709653ab62358e1e9d5739fc6548e869d530f9c1e44ea7818200c2752c49b07911e4668c87909d47014c6bd4de588d612526bbc3d30296029c23c8d771bc936f608a8dbc9bd7087c2d4400980ce00240d44d41809a350224bc46b092d352e1e68d4a9b5b0f2c6d642d387a637aa083c10705a53a8602484211cb539de0b283e309d611ac73b4e9f821a044405381589d3b01140424e9b828a31d44744da588d636926c1c1651b05175e1f383ed0a7917462eb83bd0ba13a661ea80849d2f029c0844d1986da018c68c4e958a5e0f34295437786ee14a41e884329d271b34167832d063933e6039806f158b2b1467c40db8976036a6d1c64d0192368a748c2b31d1f191c40f4ceb80e601c46754ca584162e3a197c073065d0cde19b86cc877f01cc038817b078a0efc65287050df61362746c513080e0dd2432c60510c92056195835a85730ae414248058572190440f43c7878e0edc10985a68fdb1fb440a848f1009201e304869f0b4d0cbe1978c668fe31aa42d347ed8fda122c24688068fdb1fb424487f08fe712e425e87f29d1718fc3314e779cee1312744c72f0f613a1e098807a9d0b053c6904e83828a0212353c6a70c613a0602f80309c8f0f8c7234d21808e348273fc4f507e939f60b780a71b31348610d808499bf04b462345c380be1e2c2e187c5075616f20b0c3e71a41022666f849480ab01540b080889cf7008c29683889cf3141429e4e778f621cbc0444e7584f6070a3e1c13f0f85315662a807a9ce7148c28e86309ce3386470b45c387d61e2c3c287c50efe1324261815b086a024c1c682270a6a170a737c4e71cdb0f5c1fa4e6b87b20f5c60a4ded876637b2734c3f100be14dc1c44e6787b217841fa427d838e07140d0827d0c613996236811b01f9398e09984eb08d60732730c12f00f9397e33f858a9cbb30e41bc4dd9826234c624a8d310f51326e64d80768cbb017c309c36d0cb910e634f85a288270f446ec440d8826184c20640db81b610e26bec0611af9396e1e7837a9bd705146f54e59853e07da72bc1230f7d0e060248380803700b400d80d299f7012c67d81ca9cab0fdc2074e53865605f4149835a9a1b0db46864e5184c238b2727c1171c29393602f83eb070d392e15e835a99130af4644835a9c93095c1ae4e4782d2208248fc3cb06f1246e31a864e9227134419c86cc92230f4c0a7808490c70bcc17b82e9128d0bbe17782df10c60b6c43342df85de0b7c172891290cb) (ReplayFast.packedGroup 6 0x310c1b3826b1b4a2e0a135cc4306ce3b9a0ccc0350ae217740cc8113025e045c5dc826b084a3b7465280790e4a1b2c2c68515187e2e720ccc5dd006a15c403b871d1886066413883671dce09ae1cf8b76833310946a785710b0216b40a08d9d033209ac6a384ff1e8a09c43058361117e22bc35b8515181d0d9e1b180111b262dda138cee5181506666a781411b3a12bc135867f1e8a329465640b98ae23d947da80b907b217840cc8367146e28343ff8e710e4a1c7c54986cb0f0e39b41388a948b2739846f14271879610841388daa8333017c30981988b0f0014797419986ce02e47da8f65033114ae0028076833317842958a03147a13bc736859308d628ec6d68033033114ae2f08587142613bc2958a1108d6399c2c9c05f07d60e2429a8f59086a17841ec878b0f0a1f143bf85bf1a361312295c3eb1eb2110c02f83890b0216b41e5842119fe247c50285130a0a351461c852b05220a643e8863f0c8603ec0be84671d5e13fc50485931431161e2f083d90ffe00f4738871f0f0e39b40cc8eee86d3094c3e8419987d63d64221805f071216042d683cb084233fc0cc891f01e2351461c85050a560a643e8863f0c8605f4233847909ca12cc73381131ba90d9e1d080b88333017c1f583890a6a3d6422185810b5a0f2c2108cff123e351461c85050a560a4414c87d10c7e190c07d817d08ce11e427284b302260662138ce5f123d06662f08e670f161e343a587c50332346c2df40b99f6a3d9405c8b4b1572017c30980691386271c51c83730ae22d441f08271169e3e6c6f1846b0e3a1c8c3b18c5306d20d9c7768de50c6e1a0430b878f082109c62ee8571187e33fc59540b994d23d945e680f300be20c405c861315f604b457e89bb00be0fac6a785ad1eb20e2422185350b7a2c0c138815b02be1f447b88ac3045a094c61c8fad0cc238b2138c3eb1eb210d427583e1107102e6418805f1f6a184c094805f07d6353c07985710b5a3d641c48e7b088610fc31185dd0d4e02e43e88f7104a6093c1248c391c5a114c227882f0b0d02e63ff87230e921c8439a8129006e03cc1b5807102b6066468f804f0062028405880bb017205bc20382711cca13740e1851303f61eba68fcba109d62e8a418c0f31f6a16042d68d1f0bba20c278ccf19096120c602f83eb1b5a1084027891f1eb20e24565862d088614146a281e90a560a4431f80fb08ce20c427f860a9a3f03cc7da85810b5a04a43ff87230e92347a285c50b0a7d347e02f83eb1b5a1084027891f1eb20e2461c85050a56110c6a287d10c7e0a440ad80fb1a3e066241cc1991d761dfc3a245bd88d60f842b885df0d6e33c42de87810f3d20be41c818d105d3ede19c87d09f6b3d947d885e11f660e6c5058a35150a1ffc02f871f0f0e39b43098a8a9f670e847d8ca691f5f0e7c5e24415887e10527d6ccfd054a08c4049401b81ee006a7cccf9900ed07e60fc8e790a5a071a7d5c0a702a93ea61dd84b29a8314941e68d409f4f15e416b4fa5880e396a20ac0af08293d4615b8f509f4705c40494f638742281a775c0af1af139c627a8e709d630f447b14e5f8a26397a209c42109fe182434e84131dd611d47584f71849a024a5b9c15f1b7a11c45b94593825609cc10486850b253d961cc839514d13d8627c85e907e91dae0538f2885ff1a1417f45939ee21dac2c9433f8d121262145c33f05151ec639387b08ea71d4c2c6457f8bce3d8473645078a0e15fc30c852a8d4f145c35347b58f6a3d925b9c73f0f5a132208ec11d16e5359606f8d64901f18744074b258cb6118258fcb1f024604ec5924b67822e04c45b34fa1822e04c45c14f9f8efe3aea7b1c6a91ec51a9e10585710bba1eba34bc6970d4d30d627a8c349f3b13dc6104f9b825204c45a746298c3e18a27ccc13114d5293e0988117149d28be5178a47023a28ca17fc34505fd373e6e7810e882b10541b74f9780ea025a732c1ef03da0a923ddc15d0f763992781cf0317713e560ec81dd05493e4e531820714ad08f6148828f04793bee77d8aa309da2a9a7c8c4f9178135ce1e8842f09661a4c6b94f8f842e168c3528d669f1b1a1c6664f8b82da0a927c4cef705a21e4c2bc85a08873085c21c4f87878612ca7c2c687093137ce6f68df29f0705747324f818f26168a7bfc6a907a216a27bec16507bd3de619685d4845f08bc7bc4f7b827e32727bcc23305493dde1068a629e67012c107827b029a3cca7abc2691ead3a4e6cf8d0980be07b429d8d089a5b13f46964c63809609ec7498e75005a068463180d49eeb029c07c4f7386aa098a7b8c685068a0c027b7c0df01f53db624283c89da3083c7684f6b873e2a827b4c20f04c52a062358a809d27083c7494f679afa184a7b2c5710bc21632765c0eb1d95336e1b68d0d0baa37f423b8cda9037108c40d4f5980be0e1a793c11702be3c9a678c68319e1371e7ac815f1b8d3d8e23c814709613d8608b8dd49bcb13ac6f246a1829a1a8262cc5710bba316279fc0a51e7d0c2619383090f2503e602580f89ebf33f43e84c9b822e326c7ac4f5d869206727adc371034200c27acc1171b2516fe1ec85be9eaf0acc1524bfb8bce2fea773c3e11dcd16fe2b885be9eab10d40ad8eba81a309e40684f5384061a242c94f519b460a1432384ae9e9f056c65f4f4d8e7a334a7a5c12b0175))) (q (q (ReplayFast.packedGroup 6 0xc402580fa8d67067c3594d8d9b2e3b3a0eac0c71d4d07460ea81d099b33a541bd4ccd8afa0f22634c16508d60f6c27a872b0f0e1eb40458eb71cfd31663418ccc989f0e141c3850503c218c46a284830afa34325cbc1710fa124c61d98930959b014c73b4a779bc604c466c4a5d97720e541cd8bfc856b06dc15a41d183a200c24a5c6730d8d251e1f3861318b2018c2858160926f102470f475587b2179c73f422b8eaa08aa47fc07107e2313a315c5f11779158e2b18b9703d629722b1c1e703d229da2abc61918d1154e31586250909143e30c86250a6100be01781a50c5618942878f6c8a9f154c48045498a9e155c47f85491205155e2b185571331153e2b4854f0ab623f2405c149101524c663382d1014e120c6cc492f85320a3c0f848c986d6370c6c647e18aea0fb46ad47279c521c9a05dc7e101751ed63da8e669033108c6d54237846e1b3a405c3d504423a7215ac2b51d1d202613482b505490bf637c8c9285f30bf417182f905ee222a17ec80910f20bf44a5480985d60ba444047f785f20bac4a347f581e63d2a3f9c7f31032202426087f48fe71fcc40584bb0fed231e463892f1192130449b48c79262231c25c88ce926312ec25e893085db0b7417a82ed1295268e4ba89a3159a25ca754c36b0a3635826eecd7b1bba39b252cc1eb03ce296259fc13102522cfa6c3c15f1b0d25d635a897495931b7456441c9809e0722740c0731d8133b609e8cec9b4b14746d24883857e220a6ddc0a71b75291e1ea8a46882b120420a44398c1210e26ccc0731b31170e1f085c284fb3cb413e4e618ce60f2272fcc831c2926ee23f8171137537d61f1806b0e521d8c0058d7a9b0f36f4277811501e6361a6dbc57107c23af265bc3ed196d1eee3c387bb0f0936960d08a0d8a6e28323bdc5710ef631223fec5cf0ffa243a6cec4491c99364e1a48bc09aa3147c69a4d2b80c202ac1c380eb11d12f2e56689a313532b344d4497592ea268c5668bca92eb1b6437086d512e926a637689a8959b1bcc36e8acc97971b643698970959b1ba44d34ac98da61b6c4b5477980821de41ba45179796145c56445158a2a14645664c41825a36da1efc1691a5631041ef4d1f88f2050425645bf890616fa689c513070133161a2819c995f0e04270859f096532b66d9854c98c7141469a4c5986d6005400f8d50980b04447074bc388fe01cc1b68ea8973b08844884b7f9d9a16823ddc73f0e521eea55fc2910a152a0620d8e0694ff184c00a8dac89bf05c426f4a5b88f611f41e183ed0d7a180c72085a50b9e1a646e24a47844228ee34f8e408bdb17b41ec83f49433050c690459180f61c9439186cb18a6344c2c848838e0e200a177c8bf11761b6c45342df85de0b7c441887905ba21ea441c2ed05c6220a37bca190dee25a437089948def1b7c37b897694331bcc37886d912d92846025827b039504865748ab702422afa506c5770a2128161e8869d1c81280e092807693a3048c100807c93770fb466249ad89ee3d72073c40101ce02c248fc0471be9224602f83eb071103f639f80fc84db0a5c14681f704da09a4023821f038509be038826d04de0db474047218aea0f446fe41c9852e0a3439081c9042607da0e4c26d04d214940e44827852e0a341368826906f139c75648319e222742413c26903ee070a0c5cfa50925061e0c3818b030622320c3c837030e209a417c049043e1c823e1c06f06d6012465747af8852396a3c8c3a113591c9e3c28e668d4f0534353472184da09a429281ca8d4f1aa477046a187a235b2340c23507e215d430285d28b7b22441738882884b051c212458784423a62295c0a31b09109623c8ede84d7053c35482211dc106661e88d670d46168a05ccf6501720664135842515a617841ec85710a560e844098a930262163c73f8a7d0f0e1e143e1871f1496161c03b4593822e2dfa295cc050b251096135819901723d9456985e10ae201a42128a951cda1e1c38f85bd10262a4c098852b1c3916f6212859387362a12212c5e107b2164c2128813179d10961ce8bc284d719740cc80b90b5a109413583a10736282a212c5ad04d610922c6ca8114fd109603485ad07421a043c387850e3e37dc35085bd06da01c402f804b195e0fac6a78581084a1e442c6814d1e66083c631862d07111a861cd8a5a8d031784736839b151516362c6812f022e291a2decf99000a01047148a8b08d62a222c6ce1500f6083453d41999eca2f3405c805f0332283c30985ad0b1a09ae026805f07d60db4038826a8b1b2a6c1f0858d07d615c42c08a8706c63d6421a8681153214542ee84250b7a293479884e509e21a8455045bd884a2a6c2d68d9d1db63c946a383610b7a2a82340c36300d2369438e8cc68b1b017c5dc8613153616343408d0b15311a06106812f00d215c4731879f0f523694393800500f91636106812f150e010403e87250d9631620f6c05f07d6353c0f681ef0b1916fe05382cd1e5106660cc8ad4867f04cc19f45bd8c161adc4cf458d9b3e3dc21b3c2490fa1066602f861300be0fac1b680b90b5a01c40cc804d04d710a41bf83891cf6351461c803105323cfc3e84199806a01a405c857103320d9c7d080770e3a09ac138436783320d9c6f18bd686cf17740cc85710e46314c138839f187e30245ce858f1dda2ee42038eda84d7) (ReplayFast.packedGroup 6 0x12e61e2848d9ca23b5a093ce2d0e16049a1e2c0251dae0ee61aa873a86b32e441058be2820b211c082425f90d20d6412f893486b3123c246892a84ff0d6413f848d091221521acc8f111f2122c43043518ed616fc6ab427f8fca215a12fc48b125907ce1e283c10061049e1af8611053207cc71640d7804a0ff415782b704d203ec13d845b09fe049c1ac802506220c3c1fe845710e20adc07d830308b613ec13480c104f6114427f8cab024e0d3413f854b04be0a841dc8e2d01ae380c1d883c106a1097e7ab86590771049e638834d04be30f409343fd804a0c3c18882b7095e032407d43598c2238b2185c0e701620ff422e42af804a0c4418685a3056e098415742b58fbe1402157c09f101603ea0e8cb05022e2e22082c8b3112e12244514025856e0414012829906b106de1db83b103a100960128105013d047e44488c105d621ba012c11f004a04146d1835d055e06dc38084bc855f1c0c7a484ae836f00940db810506ba1fbc6f482af1b4613fc25782b506150abe0128487036e368c15b84e51ea212bc0598de9037e0ad472486d10e021c0c157885910be156c42e42af897214b415788bb0abe22c2157c2af123514b63e687d51e22103225cc89b0ad22262185c8a9114e15a442b4025820a00941ae4247910a155445540258fde031c15b8da3004a1bbc40f8551036e0cac2a4810518c2091c320880508b6114c3838d6f061612e42a7855d037e31ec04283af070a14b22aec8590ad622ba2a7c55d0aca2172123c2b71b46154445082811ade091c63d889c848f153c12348a1856e3b3c44ec89d0aca357a44ec8b10ada216240fc0c502a5009608f80248dcf11e4255425989d613bc5eb4025804a1bbc19582b71d2e03ea0dbc6ef06561b9c2a48105004a0adc08981b706ba1c2c384881f1d2e0424086828508a200841dd83c30c36192c2ea83870a8a049e093825890b70f542d0481f820a06dc1ae885b09fe0adc6d18113103d21c61d78fa8836f044c377832b004a1fbc74b81b710b7216c08c812f1579216e567811716c1211e423848b091a2602423c97b091e262a40fc8470aa30e040df84e0836f044c6d181b7095e1fbc06382b70aa20f3c4234551822612bc04281bf0702211a0dbc0250dde0cac08987ef1d2e04143738da3056e06dc6f483d3037e345404e87d11e222edc71b811916ed06de08982b71d1e00943f780c11b4609a440f81b70aa1207e3f7802502260adc74780c11b4609a440f85518aa2211e7888bb702662f1a40fc10506ba1c0c38082b7037e38b23f7c2b701f51f96476848f11f11c5e67a8bba8ddf0adc08283588dcf041415b832906b11ace195817c83bb0ca40ee8f568aab0bac43544ad80c60fa47a041358dce22f2090c6e50959047e15b8134823b047c0908b1f026e0472090c11f0241152e1da8f868a531dc45dc44bd8e1212ba177c2ef095a1bac36a88ac895b230437888aa86a30f241b8854a820b317425e82b7020a190414280c70caa09a439d8c5f033e0d447328257038e0094229845b0dde1c0437e8da3095e030425685050d66035c1b58528895b093c12b8e6518da35f402e8559020e0c2c04b84e114ba12b425c852d990e38e460544ad9c7233a2082c2b701f60414130824f04ba12f414084ad0a5915462708551158914b606280c71b4638b438b85470a0a14a41b5837b01ae0ebc1da85490baa14fa256c4bd05020414130825d095a38b44098c7a895b09842a3410584c209742a384bd04ba095c13082b70fca031c2aa83d1020a147406282811b4609a432c8ce5095a11446b94105820a071c69f852c8fcb0a14647864b0b451556130825d018a38b438b86b30a8f151c71a85550ada240a38bccf90fc91ace25e851d018a095c0638e990182098412780250e2e31dc35980d70782043a38bc7171a3214fa3f2c7ef0ada1f9238bc53b0aea0fa42a485d48d67093c12b81f918ee15d414c81e11c9632dc0be86cf012d18a62d38f011bdd156619581788aa3211c6c8810e8a9f15542b6885a8a970dbc33e86308a93195c1968f568a8f38d44d08559120d05e60838178848f217c2ac88b6826b031407d41278a96091a08fc135023e2ad40938aba823f047c38b4135826a2c7a29ec6d311f512f615b88051d9e097472843b98772152c2b2856112090ee61dc85550ab224021dcc8fd0ada266a12cc2591332159c4cd42598aaa15444ce42478aba15844d041079b9e042206bc1db01ad009615b8327004a21c440f41058a92151c4ce854f1335035e0f081d4804b0c9c63c82b71c960d6444e84bd020e1e4c3e782d10c52035c012805d1c3e098427e870d08a613641d7891f012d035e1238c79056e0c9c168862906b2227425e8c67020a186414280c71a3209a430f8e650cf218943e78e4b0d6607540f183b901ae175429e40d784b2181c73c80d684a313f43864247856e0c9c16886290c320a1413483590c3e399433c86250f261acc63c824703ba094406b81d506d60ec42d38528913b21c43774591841a1a242c84847908e26fc09989b8908f04c409789de897b38a419384bd193a319a25ec3bb078224c225dc32705a112e625c84bb113a130445644bb897a12ec45044b99092211c25c884c9cef01740ea4e29856e0c9c14288718c320b42434c86b10e212244344e1f864e1acc0c08f1500ba)) (q (ReplayFast.packedGroup 6 0x263c37489668917171c3884121880e0482244c65b0cb20e1222bc995132e1ba44b644378c0a3802217c293051e060220ec5950b3a0f22207c6a904cd0ff66e187e087e7052469043c58756162a1e0c34109ea22321dcc92f19010a1632382848763050c10a84e0875f084c3048262874f10241b184930f3e1e8c3b187750ade34e4021437f99921df46f8849486eb086474c436188fe042a15cc571057103f6723816908e2028c07e872a81ab02a4025814d04f6107406a435987fe39ca1a8c3c3085e3682195c54d1aa2396a186c0630a760e2217dc3f10946127c25487c885df15d43028ef08573177461f425f85f602dc12f42b7894a3a9215ac2bf100504361ad8815064e043207ac4a30a0103b632082b881bb03b471f402581ba009206cc0d901e909fe06c83f7016a10ec39c80f484bf18dc132875f04ea1e543ed840f0c2a1a2a0f8c94b1926169a0eac3d90bd23ad209ac4071a2504862898358820f15c41f2878281b71ca46d740d788d6139c69840c989fa32d2063cfa5074d03064ba8bcb12f102ce2758eba80bb1e444ea402b8a422322012c2b7004a0c3c18680d701f609ec01582b5013d00ae015802506aa0dd45f38025005601741aa833b01e202cc27a8bde816729dc539402b80ba0984012834d056e03ec060837501b600ac187830306223174059813516ce0d3a059c65705de04c408b89cf020e353c195405d84c200941aa82b701f609ec064837501b600ac06b864b061a0c3c188805d0c42195c05989bf138213dc0ea812080bb009415b80fb04f6031c06b830d061e0d8402e41d5875e122c247897e80bb00941a6826906220c3c18680d70c9600ac06d82b701f6031c064827b06fe0ee462e8135049e0984090825f1eae0dd413f8f011d86025c02e80930d663cf46b48d5b0b4e0ec40ea85090a5d04d67ab82b701f6030406b864b004a0c3c18182690ed60d4408383c10a1239da090c13503e2048445443b986aa0d8456e437f804a0dd415b80fb018e09ec06b830f061a0dfa1d7c3af132e1b644c743af8da61b944c8437f95ae0d862708e9906c10dd606d83fc86e30dc442f856b11750dc62b6856710b90d660208c9706e90d3e09a88a90242229a09ac13511821bac45d41358de204d206dc0d701b606ec25e432b9eca27ba157c13102522cc213fc34f0262323206dc45701ae192c012827f0a0a1fbc063827b01b509fe13f80d7004a0c3418787ef04f60ad4130809e84ff00ac2a342678a961fc20f1c08701390776194824f06bd068e4368569109d036e66c852e8057116c012802b04cd02ce40584e10a6100ae0f180d708a63934012831101661fbc064802b0fda0c34134864b0caa220c060827b055e0c0c1a68f5700ba02540ea81a306a204c408d8f65158100ae0598269004a0c4418680d70c96195444187ef0192030413d8453055e0c3c2578303056e00ac19585591eae01c4726805d011e07540d183510d663cf4318847d09b209fc04a8f650b262bda015c025061a035c3f780c904f6114c18780c700563a6406d402b804a0c3c18680d70fde031c13d8311019212bc22980c100560d641d783b309b60ed45f0864b1106328c2e981dd069e231c37e886283bb035c01287ef04f60c3c18681dc86b30c4432588830caa0c34134862906f60d821a7c35915ad07661968282805702cc134802506220c3406b864b0caa220c3f780c9018209ec22982af061e12bc06382b7065207640378073076e00ac3f68ceb03a218a41bd87f30a1e1bf414140b3804a035c3f780c908a6031c059830f04f60c3406d82b590160776270836081b7025c04f8e4d01b5076619481dd03b10abe1b58371076218a42984267877202720f1c4531c9a0094186830f04cd036e32588830caa0c341888355069a093c12e87c71eae017404981e3075e3b0c0d18e2a816709a4012831106060c3c06b864b0fde032413d80b308a6030432a830d065615647ab8e4d00ba023404780db04ce0d5412e87c703c6068c1a886b31e7a18c423e84d90d823d9415783f309ee307a157c875114a16cc5ea4267813e138428a40db804a0c3c3f78311019212bc18180c10ab2114c7268bcf19ce0094181830f0fde03042ac8311019212bc2298e4d179e0e5c53540b388a602cc441865505b207c444c88a7117a221c44f863704ce19a432983f71caa1e3c3ca87990c2e1f6406d85030d1a212c1a885810d66328c25b88b5070610da13fc32d0dfa0d7a0f8c899114e122445e41b78cea3132093c7290e61035e06b80c90fdd041608d812d1641035e01280d706aa0974130873b1c59035e0828025061a0c3c3f780c7024e021425c827b01820c4415b80d7036e159413f41b7836e07c206bc0250fde0c3418780c7024e02141d983af04f6035c15782b7056a12341af870903ea38b2082c127004a0c3418787ef018e02141d784b906fe0c4415b8269020a11441e28514856b0cac196834f056914566438e42878b0e1472683870cb202741a68d7c824f12e43f7802504f60abc1878311056e12f41e2810508b6394409343c58fde031c012827b06fe0f141578517055e0f1401287ef04f6145225cc4b901ae14b41cf8a988a5b0e6c25cc7ef018e0dfc06b8c0907422a22246c70b0c21122e4c9848b13090f161e284b90582123225cc02504f612e425ec25d03e9) (q (ReplayFast.packedGroup 6 0x1c261f78fa288fb0ce46e643c588fe34b219fc47d0afa0f2209ac3c5026a0cfa1e2c689078a1c2239cc5751a991cc639f8dbc8e071c0c5da834517511c866f384aa8e331a8c40c4715825a34ca05fc0bf09c10ec61d8809c8e233df46d88e628e1708fc04e47098d123302383c13d014e36ec337470586823ce2381c3411b251c061f68e31189a0f2237fc06d1ba51be630286f88dfb083c7b946f9842e1a5470045f58bea13cc70c43718d3a12121b5c36b06e110761b5841c86a30dac1a846ef86d634a2374c36b1f2900961b5802481bb0dac06e46e186d63632364c36b11fd1b161b587208d870dac6cb46b986d639f2358c36b1ac11a761b58e0c8d170dac6fe466f86d63662335c36b189506be1b581ae87930dac1e4403186d600c21d4c0ad1ce506a635c8d528027004c1d487530351191e204849283ab075434384f3011119066938d1685ab19ec16a44cf842a2442232c6fb1bfd075e6cf805a839b0d0c122418d827607320c3c467034a1192026c36b014e0134018416983ae31da092c16907c604946224185830e06340c48185105106c6039848319ad06963248cee81d311b43d940df9c7a069205fc36b014e01146cd810b1b76060421780df01d235ac0d880cc817b02fc00180bc89630dac0a08479014e35d46dd8cbf07a601146cc84b11b96133c2178d65030107866ea853083b70dac0ed81e1006118be14c830d0d910ee612e83b88c53151c61c8e2c8c430dac4878e610505185e0f38a5e8917122c38a461582a60544041831a880b196c20245dd865a0afc37e835a8baf04ac08c8b268b9b3d9457a4317894e0c5c61b45c78f2227122decce9177116ce0a185868b570a5414e835e83a7074c2ea45958caa2c922c9c66b0c7a350a2c5cbbf15b515ae1498e5886971dbc1a54569806e1fd22b3c217100d15961548c948abf0f546f542f585ea1fda2a5c6e10a95143e31e850e861b0fa4186455d822e371a2adc3e919b5156627588388aab11d476445518766296a2a7c0871f2d152e2ed89a88a830f2c657453187b23d8228bc3d11f110f761b283dc89d30f0c78244df82663c321bbc64906ed13361888c56895f0ca47bc4111827a04fc0a0835b102a0c9c088436d8c7e0ad206cc2a9016a03621b5c36b06da145215dc2bb18e1128e3268288893b196414e82a10cae32ca1d7c4f509450dc61f7807108fa3332015c3cd00550d661498ca085e316f416d82f111150bf61e5842106f10a5e03984790d410a362798f84837b3a2c2d5415786fe1e1a09bc6c31b9904762fd8bb4803b055c02581bd008e007400b80150a3a16542ce8597023a04dc1b882fd051a0a5c63985470bae31dc1e484cd070d0bf61d786950b2e06f408e813705fa006473983590a8e11546bc43af8b2e011c0de804b02ae047409b8371003a005c292859d0c861ab470683e70a290dc634f86ff04e305641b881df895e04bc099812b157504de1d781df023a13940ab804b008e00cc292867f0a2609c426f8137073e127454c44df941e0e7c57743af83be0eba09bcc09168a04dc60543f9897a31dc2e741df823a055c28085970b3e06f408e80470f221c1437f854703be098c04f41df8a3a38440ef83f918ed04de23581371a61127609b840908d6090a17ec65905f90fe600b85950b3a165c6868e3307f1047608e83a1093a0474025804700660054292867f0a2a0e6c3098a0b146a2a2c09b80d6893b04740ab85250742125e1cd8a8887f3005c2ca859d0a6234343378e72823b04740ab8bd6823b04741d7c04b165d090e70d8042823b167402586430a4a055c24b84330c5e189c1fc811d037a011c00a851d0b3e165c24e83590a2a14c47268e111a8a0a4413884eb075e15ac2b388e111ee23ec12188e2875f137c2878c73075e0262121c50f18e616dc12183af17ed12761c58514892f011c00a85250cfe144c24e80430eee314c2048515073e184c5078a9b026e125a24ec0470066005429289e313ca2bbc09b85150c26302c1dd8e730d1e12721ddc015003210fc1b783bb070d12762358aef0cfe303c2748d3086b3196400e80170a3a16542ce85d70792383415bc47b1ce506de40d8d7882af055c00e80170b2a16740db83c9056e017424e851d0c860d6467284058caa117217ec6550a8d06de1f585250a29055e0238096823b01742ce81570cd6195c0de851d0b2a190c2cb811d1ce5055e335851d0b2a167432181570d8a1af402e840482af16542ce81bd0a3a190c2cb81570a8e1be4639828f1065055e32b801d002e188c2eb81b707910476335811d05fa324c36485170a8d04760258047003a005c29885410d3e1a7437c85470b9a0f242408157023a0dc22a0c66b080a0a64147854118e6151a298c017002a0fa41c383ff1ad910166ff801d002e195c20281b71bf50d6632d866f06b114b61fe83cd06f90ebe7b483af0d61145e14c86bf0a7d137e47a856d131912be59f84af15d1104623f83ef09bd03661fb80d90e321042187c30f1001143e38082b4891f3574264425f891e097a281ce8b0b45136e31f888280b7016c04944d98cb2077c15244bd8b9e077c2ea44b9879a14942d244af825a04cc55b44a9879a0dea252ce890991128e1ed87bb07e9127e06f86b284cf1aa413340d598760354688435188ee383425942678fe20d44133448d931a) (ReplayFast.packedGroup 6 0x94602f80490b6601bc1ea8d6d10161872111c06f07aa35b41f48a47044215d430286f91a7e10dc71887fd0d4a14dc29782970c6102361ea857500de0fb41e4833f0c0a086471884d6805f211c111809d0cba00ba040c60304a100be111809d0246017c03783d51ada023401780491b161872017c22307420bbc0468123044607d41d0802f1df60d742808388805f01bc1ea8d6d0fb2017c3018081005d02366a783e90f22048c1ea85750916048c11181f50742023477d835d0a021c0c47585630f8e15440fe81331246020c1e0408d82461e4403783d51ada0cbc1d0822304be0234177c1e70aa1097e091806f07aa35b46a78e410d320bba046c79104be01bc1ea8d6d0106180c2ba859f0d32023212fc06f07aa35b430185750f561b443c8885b0902349404181f51a9e0c347348e4d1db2110c32582a5054e15442ff88e710ba242412f88ee8aa30e6c53a44d78aa2135a31fcd6d0c3b0fa43dd453b82ee353c1f4853b0b92075a288c35d0e06214a040c0811bd9135e2d28c8b1e010946091806f07aa0fa42ba86bd0f0614dc380869910b618fc128448b8f9a15321fec045027a3a62197c05f07d20cba1c4c70311d50cbe241847f0faa01140f9850d07110bbe7348ed8811b0fa471884830d5a3b643d585370a221e4c2e9802d011a0422111c12307421e4403783e90aea181471883d5043235b4780869d0b4a190c35685510446187403783d51ada1e441f485750c0a38c410c8f010d3a169432186ad0aa2121414bc3fb1cb5088e1ea85a50f221f34103c39b14c9073624283fb1cb61f62091c123065e2e3a091c32f1eca048c5e641259db235b2091c3fd024a048c1778099065e049426b89d507a21b2423a84771a9e1c62091c1cd024602620dbc2971396273438c4123865e049414b81cd07d2135c5b285750c0a38c402e81b71772081c01f812300fa1c743408b0e839b04940e683d10d9211d423b8d4f00ba1c620e6c32f1772081c01f8125052e1a8c54389e316ee07a42458bed13a21c943ad81cd0446303a340c7bf17b10496092809e89af0cbc3518bc4824b0cbc0928ad487fb0cbc56a4125865e29a419786a3007e0fa42ba86051c62017426b81fb040e2ee43408125178a0f3469f86f907fa36cc00f84450fa504962ba86051c6201745e283cd1a7e1f345b28bd7161e2f6402981248d0318141f482350fa2373442c83391d8a10dc1e68bc489af1a8c04b83e90aea1814718805d065e01c434082350a6e1f446e6815b06721ad4726843509ae03ac0be885518123a1c3d8862090ab21546ad46219812188460546a3873e0cbc534462188d613ac263432f865e217a2adc165025e1fb2197c3a11eca188453341b785de18142ba86c508e6156c35180270a42146c19781b68c430e84503809f0c420a5c1d0879105de122c430839b1f2600fc03c871d10c6204c5108a2f0f7e2912430c2ef0c0a1e441cd886114d9218e5128a491cae29ea430c3e90aea38c436284730ab61a8c013832f14ca148428d81b7836e1a4c79a47199b660bf2351c6c5004e0fa42ba8e3107a237342e986c10a6e1c640db455b8d8a00a401383e90aea38c41e885a10d461a4c50681b689170fa42ba86051c620f440388681046a1b2429b87d108ea1ac467b8d550ab618fc2d3825709fe122a310c62110bf0e8452b46218c421d7e1d08a6a8c43025c7b188470c42027c23584e707ae00fc3b7875f0f5918867b188470742027c6a7807107d215d430282351b9a1f440ad833910be13d4310485f846a1f441f486051b9a216626b8e4c8c4300fc3c88de102621c743918c430e920e6c0cd8a8b079a356c31084690ace34c45dd867f05c2168468b87cd14a121561e687cd090635223b7c605046a1dbc3e8484f886a130a296c613002a007c296484b9eca2f3a423cf6510730e8453340df895a037a419c7470e8a1cfc3948e228f771f4c18684430f75207e1eb84ef1a7610d43e94819885e20523d2c273025621ea017c6030aea34341f487d90b421a3c017848507fe12b2021c0430f4a191a121c4090485202625682a4823b17fc08e480789ce11ac6708e6e900b3d9456945518aea0fb42a883c88fef1a7463f47f58b4637b46eb47f387fe12123f7c605046a05c41f6847f1b9a1f3c74f47ed89e23c2a3f2c37f0e8d1f861e882890c9a1a8c25944ab84421fc2090c3d10b4204842554223844628123efc3d10d520d4409085a08e030cfc38044f7869213dc0cd476f87e2056c046876f09911e3e04380968ad715ac3b0878e8fb701d465e47d99d9a1872017c485005e100c018461d8aa6121430e852e8fab02a405384848f9b01cc6da83c8839b17f40e647c794b22ea2067c04b01a63eac06747bb805e00c420180b08f6729a40f581e917291e66364836b056d1e5679e8e728f1f20240e545459462385c535441f80e6029c02e804f041e09ec20f8f5b0a3e38220edc1db0a8916fe20b837a883f16fc20f8eda836f06dc318435187a23afa06ac42d06a203523c1c5750c06173a39cc3d10c061ce23bec5771e751dde6d983788eeb3bc45ff476f8d6a37323b5ce1d1da5124633f8cc909211d7e38f8de081d3057c07447538c023ad230bc1eb0c2d022623584e7011239ba0d4cf11175505262f88bfa80b301640d440d1842a052427040cf81a2033a19fc3ed067d))))) (q (q (q (ReplayFast.packedGroup 6 0x67c6308cfb0aea16940158d3d013a054c08187d10b922242061c0c30d850bd600c8efe85e31b4c4c8412580e60492176c59b0b321fdc0e242df92ae25341738970823f0c3408f41c9839220c2159c0411a610a1600b8029038d0a061ff83fb08c10946073803080ff0fa403f89b2846f123411b89930de625aa11bc6ed0dd61b944b442338daa1bac4b641ad835a3dac60741b78742290a0bac2f110f22204170887a8247243429e88f681fb05bc11b40cf88ae2b244c986d712d1032e32d8ef2818b0fa46a7849c80ff0ce419a85d4805f027c1f485750c0a38c402e802b04263694077802f02aa056403980a70096346403f80cb018a0a0413c8ed91afa1b842d187f5036e3b1c68186310d1e1cec2808460819b1c8c3a48f0e80ff00bc0ac8155019a01fc089809700e600ac02e83e90aea1814718804b0426029c07781370386008c68c8d71046a1fbc3e88dcd04c6056c67e86b5057a033c20387d3086a03f45778a87181218843d88de281fb144c3bc8f12819b00ac017815500e6056402580a71a3203bc1f485750c0a38c402e82131e0e1fd467e8096805f03bc066802e81df18141f48233012e11f43e840cd819a00ac109860501fa168c29181bb100203ba07ec285191e07bc077c26301d708d404b402f819a077c03f8bb900ba00ac109860507d2025c11a802f0fa237343e782df01d6048c1ad40eb85260d5c0be890f015e043a066c3e90aea1814718805d019a0a641478233012e1f4467e80fc819b00ac03f8bb907d215d43028e3100ba084c6d280a502ea033407582790ee2319c6be86c3078e1fa43f382dd0fd6133437d83bf097a03ba066c02b0096084c02e83e90aea181471880a5019a073618680f682eb00ac109805d07d215d43028e31014a012c69e8f07076e073468c8174848f1064739422f8dee31944c686dd12cd088e30282331b9a1afc63e41ed91521b6445641d7910a21ac16e888c814b012c010802d014a39940e18279054a08bc68741cd80963464077c2a51afa110c07b80ee81c3068c07082f5129e0b8c4ac41b7814e084c7838f8b0fe906b61d0839b151d03064ba80c11346152c3728976826f07bc6be81ae815f15d43028e310426006401680ab015e070c0e58e7303de3994117813682ef1814119817683470cec17680e080ff01fc04b41779b9a0cb4131417587d215d43028e31023e08cc23e411f9d8e35f43e940eb814e01cc14082791db236ec6ba8d7d0d86168a03fc60507d208d43e88dcd067201fc562815501fa03ac017c02b0c0a0fa411a8dcd0f9e1f4419c8d09042601740f686c119a205d426882631c9617742a48ef50c8a00bc08f8bc082470b7c12e86fb0bba047e17c81a3023d03ae0be80eb1c9903f611a87d10c0a0fa46e683390056342410980710aea38c402e80fd0d82075c3ca8f0681fb012c19c821302fa1bbc6e481b5035a168c232826280ff00ac30283e9046a37343e787d10672342410985751c6201746b8817119fa05ac0f7826306ae392c2a485011bfe01fc07e804b014e033406783a10226101c77d8a6d07ae125c235876f1b7e124a07ec1df02b230d4123407f9ae20e841cd8a7a805f077c0ac834e805700bc7b28bcd024600ac03783d51ada11dc2ba8e8100fe202c110814f0d523dfc04082d7011b02041478327050e0c82040c31f063a0acc143407f805e29a401585750246088c7408813005e2ee4671822300fe00bc091802b102601bc1ea8d6d08ea11dc3628081036d01fe0918049005e2ee4015807f0f6607d403783d51ada11d423b85751d02353c13788131b660b5439c83810e060d7417d842b05122392040cb0f165e03f45ec407f80ba122a015c02f14d2023404e81230102017c03f87c30056094203fc123005e275404081cd044201bc1ea8d6d07d201fc3ec8ed50d3a1fcc726407f9a9e017c0918221101601bc1ea8d6d07d215d419f817708f63cdc16b85370a1a18c435285a91e02192c29d831f052601fc058803081030204046809c852f05945874081839a02341118d8b00be048c3e1802f0f6607d414b808102a616f4288429780be048c024806f07aa18fa0e6c08d039a088c01789d50aea0fa4091849d00de0f5414b8d6c844700bc7d741cd824601bc1ea8d6d0902120c017805f1a9e3ebc3e18cac811b048c02e83d5043234fc21b86430c0a01bc6b683e90aea0234111832f0e010236091805d00de0f541f48219086e1a7469f8d6d011a0734091805d07aa086469f84370c860fa42ba86051c6201bc6b68ed90a6e174c2e78593049a151a103cf6517a100be1d0820702463a84017448b80de0f546b683e90d8a15d43028219086e38c45028cf70a6e1ff21e0c6a50b510e2633d82d0805f0e840178a56852f36d42a6402f9eca00bc41c402b82460884015865d013900ae1ea857500de0fb41e4847b0c0a34fc718802a805f048c14b802f07120274091802f052e0f542ba806f07da0f2423d833f04421e4402f8d4f1e6e14dc31886a50b4e17243e884d50fa50e261ea857500de0fb41e4847b067e08843c88605086e38c43528631065f14dc2e784d307090a5e091802f148e3d941d0829715262a5454b880b146e0e6c2fd8a851cde01243c385b30e7e36f45254297824600bc3c8822307420a5c10342ef81e6014c620429784a2027212fc0f316b1) (ReplayFast.packedGroup 6 0x21b448a82e51239041e08382f705d22522083c88705c621fa081c9390dba249207cc6f7045e03e437a86e3134903e611786f712e61b6c4b740eb823a03aa07bc943048223d2077c1ed0de21b7c46140eb8bca17f45fb40e58712319c03983c881c71b34363828f0c32200a070c4fd087903766a78f5e81331a9c04c40d38dda08ca064c3e70191031632d81a4809b01cc02640af8c761592056c51d0ef902a60398c4e814b14b44a34099829a099a03fc2a904fd018603581068097186c31286ac8057129c280401b803600aa023c34305bd00be32b86750c620ffc1fd84628037006c65d8514804f0374223401b8056009c00d826d013d006e013801b07a200ac6d283e90aea00bc0238c6f19ed011e015801b004e15d4023855f013d011e015802f07a236942918ce5015a1a82013c01b07a200ac1f485750c0a34f47188026805f0a741f485750542353c71885d90c0a08e2013c02b0a460f446d283e90aea219402e869319ee3394739881b004e3562011c06109f213c47ce401f803e2c5c0ae8b78803f05940af8b0c803b2634178898e803700ac00d821d1b4a15d400e801f0046012c2d4805d0d4a1a540178047088a11ec2568d0d03ee0a12017c575005608742d486950d4a01746d282950c6211ec0704023803e0074015804b005e0724011404b87aa007c04f4047818a18c2011c023013100be015826d013a008e6a78798803f007400d802b1b4a0fa42ba860500ba38c401186f91a7a39cc29184450e02007c1c340238056007402e802f07d215d43028e310036008c76880ef1ecd008e1db802b003a017401783e90aea1814718801b0b3a008c07783e90aea1814718805d00560874023807f0376029419080af02a100be1f485750c0a38c403783d51ada0cfc15b8d3c80470d4c02e824f012e3a4c3e8401d8056006c10e80231476140400e402987d20c34244802c803b008c0178029003a00ac00d821d0aea012c0378d6f101602746b683130abe3804292852309b6224472685c907fe1f44219849f08cd012e04f802f803a00ac00d821d004628ec1f485750c0a1be4054401d8056006c10e802314761404011802f005200ac00d821d147615d400e85a90d4a1a54069804b01c10076017802b003608740118a3b0052007429281ac81c315d468680ad8d9220f2014c02b003608746d2857500e635b406284810906072476c8e7307810076017802b003608740118a3b0aea00742d486a50d2a034c0148d6d009712141ff84ad050231840e283151ade027a014c0170052150c0e387611bfd0076015802f003608740118a3b07d212240258695003a209c7398c5d1ada0ffc1fd80ad08b9012e017801b0096202c04f404b804600ac00d821d1476012c6b6802f013a017c72683ff01ce1214361867b0635012e00b8029037a05fa017c02b003608740118a3b0a0200ac011801b043a28ec6b881ad005601741f485750c0a38c40118d3d00361be4739804b00de35b41fd83ff08d221946b78113101619fc289821d147635c4056802f07d218141178dff053605dc1608280815b31cc162845e805f13e4278802e809700ac011801b043a28ec6b881ad009600ac02e83e90aea181471880231a7a006c37c8e730ff635b4201807f87d215d43028e3100ba00ac0778137008d012e0158605004634f400d821d14763a2c02340238036008c34f859907aa15d40258dff00fe03bc04c404b815a012a069c73b0cc60712056c575004616641f485d507aa03aa011c0230c0a012e1ea809e804b13cc77c402380460ecc1db802b003608746d283e90aea38c42d18523009609a413b81b50382034c18184af004a35f401880e101c602b41af40e386aa0ad428081d90c4e0ddc23340e18aea38c425e867d07520a92069c3d501a6027a056c6bb0d7e39cc6be8031015a100440440d38056006c10e85a3009606ec1ea804680970f54025809e819f13bc79540c39322263c36b8966809700ac00d821d0b460fa42ba8e3100460f541db805d009607bc07781371cca35f405780ad01ca05447398f71063e0c8433b81d28153076412785d480970c341f4802b003608740bb805d0aea38c41ea802d06a6011a016cd7d1b820a92011c3d50046181404f4023803600ac02583b3043a36941f485751c62008c35286950b3a2844784802d0c6210fc20c836e80c330d45ef4023803600ac10e83d50b46027c186802b07d215d471883d5076e0874077805d014a04dc73a8023070e011c1a9811f054a038c697404781d63da2017cb511842090c605401b8056040c291802f07aa01bc6b6821f1ade36941f4806104da027402f8d4f0f3204940a982d50036180c2cb8c910152030c28080e1008e2ee45e08f91019d02a62e58fb7121d011e25a8e8b10060bd407c401b87aa00ac6a7879900be01bc6b68047043e0fa42ba85a700fe1a743ea82471a3207cc361801a80c300ac0818523005e35bc1ea806f1b4a0fa42ba860510ca0174718869d024a18c464581530152018413c86c3044635f2030c02b00de011c29183d507d2219434e805d1b4a15d43028e310c6202a468c8d6d07f6087c0698061035e05dc07b406187d215d43028e31008e087c01180610386399412686bf1b99040e01783d500de35b40158047043e35bc1f485750abe34f42d2869d0c060bb43228c7f0396)) (q (ReplayFast.packedGroup 6 0x7c00d8217021e060c35b8c25181a06ec58083d51016055a0ddc46b0d6e13c40208131114e2a7c6f189371a621c8c5aa86d70e9204fc0cd815f170d060e368819f13220cec6498337046e140c131410f89e2007c04d810f07aa202c0ab809507c21adc278829717ae11ac26487ad19923c74597415780ba006c61289ff153e2d54235812d1e3a010c3cf83930a261ca460e8f8f1d4610fc7268b1c821f026c00f85e50036085c2788c25160211ac0208131153e378c49b8d310e462d5433f86ed0e923c040cd815b02be3dec5c3410b8082376204dcbc5003f1b4400d8791003e08fc300809b06920e5408786b702161404385815706ba25cc6a3833712261f4446a8f1b02be2d8a0abc4ab043a252c14a829d06be25ca087c01f072a0d2404d8601047e13b43c886d10036043c0ab8189043a0d74736878b0f1a1d6c3a581831802334c5c081451aee2d344474183872a06241ea806f07d6060c23c8145082a0f246d48d6883070d2430081831bd207ec10f86170489060e276818319a62daa0c1cb4103062a0a0c4cd4f13e5055e00f834901360f54300823f09da1b4400d8501101a204411c8967101608841ac893302ae39b43c38cc90312286407bc2bb02fe03da0c4c6b311ae057c5c58f1d165105fe0ee83290475055e1eb84ed18262d242358753025a055a087c70b003d032e4a586c70cea0f2204dccbd003f1e44368801b037605fc1e885fb003e032c04d809d03121adc087821d1a9e0e3a0c4c01b03e5043e5d4835d0e0625cc3668d471296324c0f8828f0b4206fc0e0409b80362b9404d83d709da0e541fa822915c1032e0658095021d060e6c38b74821f06ec2fd80cb021e0f5c27683f504521452087c01b15b5032e00f85fb02fe0f443c886d10036025c10c8de903e2043c35b80cb03a60d140c4897302be05946448843030622fc0a28b0901e628720e9c1d3073a288a0e9c223073a26c2065c21d071e12ac267821d077a0054065410f843237a41eb84ed07ea1e1c3c2878d0ee61ca43a581d303ee0d141198a2b021e2c2a119c1651d461fb40958a4083ef2c547518a8283a70864267814f006607da0e0c34505bd042e27686d103a5007e2fd817f037613b43c886d10036042c35b801f15be276404e81c1043a0d7438189731a8e244c46a8f1b02be2db210ec4ab029e08846f3840e803f006c27681bb02fe042c2fd801f1eca02541eb84ed04662bb200fc01b09da06ec0bf810b0d6e17ec1e887910da22b4410c8de903e2087412083450312056c74d801e84832c4c53d8b3d02ca03cc46d8843085e3dba10ec2190956133c77b814f081e0ef42bc8577002a03141ca881b070e27820c4c8db103225ca087c0f31e3d042e5798bf104322a346f48b49072a03cc6c38c0716f611e40a28c75012a042c0878b190662014c0c08d831a5604ac1de877482ff06ec27686d1003614042fd817f0382087411c82d903e61adc4c8819f0d9a351c7a386c71926062211cc35d0e06259a10ec4ed0da2087404a839d142d070627686d103822b7c5f883d50d6e26440cf81f104421c0a0e0c4ed0da2070410ec6b703a726440cf86cd1a8e3d1c3638c93068a062619e833912b6199411b818911ad070604a8af282ff13b436881c1043a05fa0c4c15f03120b241ca883f0ece114c22c879b130e092c4be417f82fe2c446ee805314f105fe276881115b608640e983d7073a05fa0e0c4ed0da2070410ec6b703d907ce1ce8a7883a70e741eb84ed1506285c5528a2b068a04cc1ea821908d601ac0b287e5033505fe50b8aa514560f54405806b148204b40bf41c187ae13b458c8af31826059454688210e5a1d2426f8cdf17fe202c5a441bb87ae13b400d81d31f2e17ec0dd8041038208740f0839507ea04bc094878704522ea438f89db03e62cd210ec04113ba0fd470c8787025e04a438f8ba9167607ce0f98e44838301041eb84ed003607047b281e107ea08740978229073a29f2119c3f504530fac02f86b707ae13b412041c180820f5c10e8e19025e0e7454141bb8bf63e5c0e983d709da006c0dd8bf10d6e0e541fa8beb0f0a017c1f5823883770f5c276801b04521adc7b283f50f0e1e1438f877f0ffe06ec121805f07d6070411985c284872ff4542812f18b506ee7b282170376278404c8b4284831e1411cc1c10b861dfc119c2270a6a1f44712838c845327a454680351c3204bc0948bff1692085c04c422387ae13b41fa87850efe1ca41ca86b70da237740b2805500ae236c71d84c9099610bc40a822908de194c21d89730f3a0d1c3b2421d842e01041fa8e190f0e044c3b981f79dee3a3420741f383f602620f7c55b025e397a0e9c4ed0da2006c28081d30d6e17a40f6c9911e8e324c0ecc0e3046d074e1eb84ed003617ec0e9804107ae13b470c813117c9074e6098131151a00d470c41cb874634c20e4c46d03a9071600d8be88387324c1478047037e16820e0c3eb00be17a427683e10d6e1e2c3c285c30f8a1dfc29a85c1071a0eac42741bd872a299a0ddc5c30a6a22420dac1f1127906b636880ea834b006c5ee419f93223d1c4b3417f88d60e9a0bbcbb915962ae41398afd00362c0435b8aef0da205dc28c85e5133e358c4aa417792961b1c6498b7e82a324e449e81378da624ea092cd4b097219b4322411d92b60b8c4a94107820e) (q (ReplayFast.packedGroup 6 0x1404066801b00860f642f480d3008207840988be081a72bc46088e7102622d1c09f88a6819b1b442808023003e006c0668bbb0e2e05541a288a7111a3d1c07788ad057e0d6c19488750b6e010c61540cd8036007c3688501004603346058c2b18422bf41b18ee30262010406985e50da2006c7a38217114e0c4c2d1836d0039034e00d8c2b042e034c2f2818281a701a409880d312ce1b5c69840d38daa16bc2da83ac819b010c06680d301db0e7450940d38082078409881d0819b2bc46088131008f078401a8a8a80870e6c60a401f8da2006c00f804307a20334023809b17720d7438180d308f205146b780ed09621f8407f86b701ea2e543d28b3681ff2e943d28b5481db051423c83d118ea0274474816f011e19ba069c6d10e062ee41e8801b01a62f7435b80f5175d034e1e884f10da2006c0f88de901a61adc1f089730bd62dbc5b98b3681a713c45fb8b8716aa3d346de409b8d5209ac10e8655021d011e04d80cd00860f44278801f0da2006c02386b701a603fc5dc835d0e06042407a80ed15c503d636885eb12e61b346a3894b038503b65dc812f03f61b44381835d08f20f4400d812101da1b346a3894b19260a3c2d081bf01d60702076c6d106ba224c0a084a701ea2cdc060896108b603b40cc883a8243006c090410987a21b4400d81f1021225ca07fc6a906a23ac422a80ff03f6043c56a842502ed043e3688295053a195c1af80c081ff3ac41a886d108aa109435483d1003607c40ab85ab0181034e00f8043019a026c0238ad507c21adc5d780ff16c9011e1e884f10da2006c5fb89fd13fe2c041a4810f170e11e4069816303f639140bb872317720d743a4812f1e1e06740ad8cbf16aa04840d686cd1a8e252c649828f0b4206fc0758046835b1b44449831701ea03044b080ed033302d44a8412192da252c649812082c70f4400d81f102ae2ee41ae82011251034e00d8bf7021e2e1c1a489ff13fa13c436886b502c607ec72287250e461da43a4817717720d740978f0f033a056c2608cbf16aa034c0d6888f12ca0c5c227897481a71b441ae823901a61bdc4b18301089602d44af417786a2379c3ef416386921b440ab8bb906ba04bc100892310ce249425386d5124d055e1e886a906a2051c3f885a30aaa19246b4410f9e4e320c72740ff89e23c9c238815f1d721d12066c04309e2007c368801b0136043c5dc8345019a2f7435b809507a2006c10c81f11bd22ee407f8479028a247c63a87e111d210bc40a889312520bdc4a840ff9772006c671829702f6074c0dd40cd803e010c04d810f17720d141e884f103ba3d9406680ff0426055c2e683eb0d7205da0abc1fb008204bc03e87230e923c3c0ce815b197e0d9c5a580f3152103fe021801f01360774066847900e2006c0878bb902ae01741e880ff137a17341f583c90d7215e420a81991ce605da07fc3d10da2006c0f884791eca01c435b810f17720d144e980ff02c617945e6897307d6224440a8abf07910406494887319e6129c080891912820b9c49041638bca236a07fcbb9025e0f44368801b03e23d9435b834509e2056c0b38163197e03fc2f288bf036a25cc25385a7134e15e4175819f8976257207fc15b003607c4043823f12da3224420825d049e23ec4a287d1039e0ab44f5822a819b043c5dc8f65068a13c429480ff03f6067c56a8041019a01f20cfc15b02be0d9c5be40ff821e14a400d8bb902ae0f8435b834507a213c436881f103de067c561847102be13240e987ad1ca61cfc449892901fe129c1758978833f1b441f086b7021e2ee41a2836309e2006c0348b6507a207c40af819f03a615bc72985a7094e224a0f7c01b03e225b472988d902be2d920eec01f0086026c0878bb915aa07bc58741d387a207c4467884d094e169c46e8f4305d623420ddc29702f606ec7a388d283770a5c0bd88d882af0d142788b01025e2a7c70a87230e923c3c0ce815b02be03cc5c38cbf16a9043e02e86a9042e3bc477b8579021e202c10e8e85099e053c151829d0102025400c818111d20b5a087cef71de215dc2bc856f07a21b4400d821703e20174278810f0d6e0f840ab8f650376179440e8363033e0e7c52641bb86a2031440d8e4d13d9067e238815f091d055e368801b00ba043c35b8ef10aee15e41e8821703e21aa476185e502ae0d4440d84890721055e14b817b11b5043e77885770af2085c02e801b13fe2c0404c8b5510360d446ca8b86808713c400f86d1003614040218bb9068a043c11c835d02ae1a1c4b58c9312da1adc5ee4157984a17ac5fa410f8136007c02186d10a02043c5eb82190da2006c1ea81f106c62ee41a284f108d604cc7c6879f034a1adc1f0819f102e25b43b185b1049e2512087c09b003e010c5dc83450da21404278801b021e1adc2f2819e821f13c400d8c25160211ac09986870565042e0b28ea31afe1fb2021c01f0da21404087801b02ae010c35b84f10216067c1a48bae82171b442808043021317ac5d7404389e2006c6128bf708d60d240218b010262042c49b8cc70cfe2d5439187491e4e13dc4d68b8702b603c409f80a71ef6061408483051e01010e235801b13fe0f54405822116aa04b478e80430f3e144c62185a30b4a36f43528b87028613a4184888c82af13c43688bed181a17ac1a486b7033d043e368850109e2) (ReplayFast.packedGroup 6 0xe8453e407f85fa0fac20e4043803e1b44280842119760f3400d80430d9a351c4a58f470d8e07c414c828f0b4219d410c8d451d9e12cc04b889102263d940e08ae7173200fc0f04043803e1b4465d83cd0036269c03f80c1134e0ee412b890b0b4e03142bc84bb12ba0bac53181e9171901062fd801907ae13b400f86d10036023464980430a02126c25384a1197631742a0804b0122010474883090b16041c0578aea8083007c00d80408123167c17e4041879a162c020404b879a0b0c28780cd012e167c20e809104c5010e27680430096263407c825d0ada23d2025c48706e61b4439d8c730a1e254c15382c512ce108441f897d0c7602d4206879704ea0d14132404389da19fc3c886d1008603e412b825d1266049447a8e9112a6069c5cd8ba705ee0222021c04b101e19fc32a873b0c7a31cc287863112a60b144b38671107e256c16d80431805023600d801f072a17ec00c83d709da0f34368808d0a0232ec04d86cd129607c414c85a103f608646a280af012e224457c409b8da213b41eb808d0136030465d83cd04ae0314750858a818b1b4406240d992761b4c49c409b88421e441e68655019a113c28d85211cb60dec6728803002a00cc2598291072a044c6a28e1907162be2046c6d101a601b435a801d057e026c046407f86e61cec22d8455089e01fc4aa8843130626241cb863901b1034e36881ec80ff038c39d845b08aa033422789551086260c74589891216019403f40cd88aa0de2036c6d100d9031649c8137036902be1fa87870e3e01e46e8803f1b162cb204dc6d104ae01b60ec80c2803313b42c08791003e0f341b986d100360b6410b81f10bf601b435b81830a02121c3548ef11dee108478089a70a42103c00c89830c6e0534060830f060e25544ae86690d1a1f5c3ae876d015e102c42183f708a22622036c5fb003e0f34368801b042e07c42768791072a026c3548ef11dee01b47808ec30a4210842078351029e0064060834d06a6093c04b81891ad2016c76586b2803319542278d6906de0064254409b8bf6007c1e686d10036085c0f8850109da085c49986d101020d4c12e88f5011a007418889531b1e069c5c9408d856a31cc29085a2810313b44c886d112ce030c11786d70d4a32ec161873b100623d44a982c5034e20fc5d38043831e0222020c6d1020606d201dc5210569007e00f8bd9008200ec00f86d10086026c5dd835d0e0602042f4808d028a35dc447812b1665023636880410076010c27c80810bd2026c381835d003e2eec04685ed0f1a1d2c5b481190e0a223c0a58b3301e629b2046c03b003e2eca040c01f0389010e27c804107aa00ec00f86d10036140402185e90472202c1108933010228640a188a7011a0d2407b8966811b2fe40968b388103010c2f484f907aa1b4411c822103e22644405880d07b202041a489670a621e1c408817f128616e45f086ff16d102065b88bef17f2046c59c846d074d010604f803b803e1b4402e803b07a2010410c8de9010227e45a8821d17760d14095808d08f2051448f8c7511d21f845d18095085e09cc086887a811b2eec0958a9b01e6006c6158b85018a065c0ae808c818b1d143948047011b025458d4081808200ec10c8de907a2017400f86d1003603140408479028a247c63a88e9012a377c21783310a2e060414382a3043a2eec086834501ea17a4447892505ee2532040c2191bd202045dd83450bae03d427c85310f1a1d2c0cd839d14a2057404a8a26810308646f486a91de23bdc742814f010202347d340c5803e02661d08a8a808f0f946d74041803e2f6401d801f0036011c04c8bbb018a010409780ec8083007c00d803b008e02645dd80c509f20d140668bbb160e010409780770e461d24787819d02b632fc5ad80f3155503161a284f915e23054097853103c21e3401e874b168e3d3c787409980ba1aa410b8ef11dee0d4404c8ec30af215dc0628659070a0e544f8409980ba085c0ab4047803e006c04c8bbb008e2fa4066812f02322b1a066cad900820782023caf1182a04bc02340998036007c01d821707360262036c6a9003a1954036409995e2279c60a8b790132045c5a3803d03c101b61e886a9042e3bc478087208077007c368801b0046140406683d5043207c40368c0b18422a6c01d83fd16a204b420480f301a6050c5dd83450d0e1e82069c8a701de225422c882880772a6c00d8c2b1dc62e1408d803b16a2202c5dd8687012a125458d879f07ca036a01dc11b0c8e1cdc01d406d84321b4403683fd01a603d42f480ff17760d144b38c89107e04144c7868704be2a8a082c933191e0474193867119163e0207fc2190bd20ff40a188a7020a04b407f4105873a28f2069ce6b182a30445458b470bd204b407983f5114e1e340a1874b198a2eea036c06d101601145dd83750226034c07a80ff03aa11b45b440d3982a30440e48b7880db08641ea806d01ea17a440680ff01a6046c0968b2681ff0e7455140d387b20d8c069839d1df903d61ce8aaa80db39ac60a8c1116f217a4082806d08da2044069c37f0f0e14c2066c01f17b2033436885010046007c00d804307b217a40698bbb01ea2c1409988a702b217a409988a7068a259c368853103aa1e1c2348cc902220a3415f82bd080e119a07ac12f1c3201045e440d3803e2b6400f86d10046)))) (q (q (ReplayFast.packedGroup 6 0x14dc02b41118f5a207a086c01b14dd041e68885270361025e028810d012e281c0888a6f1442041c1ed848702321e1c73f41198e3e37dc2a28a57135e107a086c097021a04462f88a6e821b04345048a23177a0f6c7bb8eaa821b281c537858f041a0e9475540a58be2285201dca17155e2aac106803a812f006c5384051812e0f6402e810d042a0ec406884e10226029408881190bc228a45298a3f00a214aa08cc4f507b20fd43c38cc91cb6101c249846d1489044608885e11452294c51f8aa90e6231a2088cefd09ea0442052c0a50bce0ec477e84f5042a1384089811187b20fd43c38cc9031503160888a63018a0fd2088ca29075e294a086c09700ba043408885ad00c504463d78118821f13d424383f50f0e3324088810e823313d41ec84870bce0fd43c38cc9021e396c2038111822216340968eb2822304e440384990d122aa2087ca33147a398c51f410d814a179c0248375022629b47d28806821308f43744107875e2912082c567087214846b4403f820a00fc52b40b5945202d450f410587ea1e1c38f8a03148901460288612820739c451f400580d217841ec8727000a386207ac48901ad03967268443112219741f58071042e03d444883690fa208b407240ff879a085c06b80ff06f2176c2038d3707ea356c2d4878708d2124207fc3cd01ae3e3a07bc3cd1cb903d60be82990a7e142c2a98d5a81af0f3429080d681cb0f346a2850b0b49036e168867901c902961e680a481af35a43e6402d9c9a10d43918c530e3a1dfc09880db09ea01a41f58d4f00ba0f5c235800101da035c0758e63098616241168231049e09242c181670cce00b43b187e3054e0d2c3fc40ef81e6156204cc0990f0903b627383d70e3a02663bf809881d70f5c2738eba81c731ac1c040a587ce12240524019978200645dd4013841a004a06dc4f30d06072c2fa40638c2615340b080631a89033672d854d079e01bc0b0833f18c503163c38cc9194e04d2061c47f0e0d02fe2358df4815f11fc60240918c22006c307408d870e39ec128405780de0232006c09d013e015c0068bb5015e02ec1e780910095022e39e8cde80af00340d4405587c613ac2358e6300aa1e7c2b88df480ab05942358e6302661e7c3d487290efe37d43a58d7b00aa022c26485730336015c7058323051502ee1ca8bac816f17c4000c13109de0f5c7558e190112161400040b59cce32a46fb40af801a2eba040c659071500ee23584e700250036788803b001a01b61d08a6480773ec4006c03b00da00341ca8bd28077027c0248dad001a17fc01d800d00da020404f8e5b0a9a19243d78049079e01bc04e8e4d004e010c55880f316b9026e20388068103139c5f1406d801a01b44234001800200143b5406d813e01246d6809f0102003401d81f50bf2153472d8d230a0a1d7c04d84e711ea01b42a3409b83d6079c52b4081813a027c750800d013e0f3c04d803b07ae389c3c283cf01360fac024826f1a9e01bc2fc83d701223624280854d1cb62244726851f089634d429a8435008606dc4c686650d3a0ac44c786330c9e1f2c3ee808101e62a9a040c77f08d63aec04084c3064a194204dc091004502667268f550fa10246038804f06fa0dec2938026811b04f476c80be801b00345ed40279a9e09bc013402b974209cc5a74013827631540c6400d813e00342f98012804f0fac02f8e4d112212d4224844d0a0a00ac0c340139cb615341e7804900de02742138d891b5a353c1f5805f04de393444884b5089a141469a802b1542008c5ab80f3008500362f9809f1d42027404f80490076153472d87af0c92105c006801307e227544eb8bdf19aa344435d83f88027101c289806f03ea1ecc5348d230a121414013890311e60e0c60b8b4b173e07fc009400d9cb6101c2a685130f5e0f3c73c800d012213ac04684e1022634cc3d3879f0d96310c7a98bb914323ba41cc8bcc811b06e42a38455011902466738c16801b396c203854d0a2629a400683991839023610d8083177204cc4534013807204b40798d330f4e1e8c3a88735017500361f0857117ae00340fd81ff040613845cf8b2b1772050c1b2874f16bd003623583e118921ee4629800d0e2a2caa006c5e303ca00e4009800c81030f843bf8781098a346c6db400d98921dec00687b680ff00d46ec403b80762f647888098807702745ec809f0f2201fc1e7806f00760fac02f8d4f0a9a396c72684b50a3e149c2268d3500560e84556407f872a2f44025c54d1cb622442828d2280871124226883e80830bf461c889080770e545e8402b8d3a11243868673005e0f2200fc019034a1adc278801b0bca034a00cc03b003e1b4400c80430a9a167c01584e08033006c368803b1926010400c84ed003e034c35b80430472012427686a90442161c4998313010100ee020801909da007c368801b0076012c2808ea1013d01b622a8e5a80971b441ae806c80770104276801f079a1b4400d8043009208845ce81f10b461404061803b0039010e00c809e80830064368801b01d5006600c84ed003e0dcc368801b0bf6010435b80d30a02121c65d84210086324c349849b094e31744c18541117e012c4d2863500fe3a444aa82ab016e10343cb827504ca0b940cf407f80361b44649801f08420f3403f81b50b3e0de203fc97305e6317404b839500fe) (ReplayFast.packedGroup 6 0x32920ccc0011dd1063600089b4831700046174189800226da0c3c00113f5060e0008bb88303000457f417f800227da0bbc001141d059e0008b0282c70004500416180022a720abc001183505560008bda829f0004614414d800230c20a5c00116a505260008afa828b00046114141800227d209dc001184d04e60008c20826f000457e4135800230b2094c0011535049600089c682470004597412180022d4208ec00116a9046e0008b4e8233000451c411180022ae2087c00116ad043600089c8820f00044e14103800230aa07fc001186503de00089d681db00045bb40eb80022c8a074c00116c9039e0008b8481cb00045c140e18002293206fc00114d103660008bae81ab00045eb40cf80022f32066c0011789032e0008bd8818b00045ef40c180022c3a05dc00117b902de0008c1c816b000460c40b180022d2a052c0011521026e0008b9e810b000457a40578002305a021c00117e500fe00089ec807b000460f403380022a62018c001174500be0008b94804b00045c7401d80022b8a00cc00115a9005e0a68018802b33246784001807a3c4400087db002a211a006c60d0019005600a8f63009236b4012805f0f860f3c0248071002e16043d785bf1c9a012c2a68443013202c401881af0366138400e8152804f11ec070401d879e28641f9821b00be1f0c0248d4f07d201bc00b8f11000217e411f85810cba16fc2a68e5b1cd2393444880510a4e12d42218449089a039c34e8cd7005e1b0c33d831b0d661f44709801d001900967888001002e08fc2c083eb00be18340378049079e19741bd837d1b1200340258e4d112212d42138449004e30e46a2808d01961f441488a19102a03e200ec0250039005e1ca83a114ce00541d08a6f002e1e4400d8033007b0e847888a6480670124726843f1b160f3402f83eb00e200cc1be40158e16005200bccbd002b0e6c000c001002a2eaa000c001002d00ce07a808c80330f2c06a4017802a027a000cea100022ec400ac3a114ca0e840de83a1000200540248dad14d500561d0800114d60054503801b0796362453f8a6f0be228c43ff871f0f0e39b4536401580ba00041d08a6b002a005c00c807107d6353c0424019802e281c6858a1b145626ac01e812903c2104c5164017940e0f2c21082fd14fe33fc2898017112239343168443008235142828ccf0aae1f4414882990c5e369c0be84791d5e1b9c64f835b09ca182c13180c103f62acc3da8ab0802f28ac51384ef0169005602e83a1000229ac68583db0136281c6d6842105fa29fc00a801700660eec02b8a6f082600fc290851b1b661394358869310e2044c03b8e190e3a1c8c2ed87290e92010c00c85e7155608cc559409b874200045358a0714e20ae467f8a56813301241e783e90b7e15342448106812f036436a86d9127d02262148f74810b36b417e842107761484754408181722b6a036c0b917c9015e32d808080873bc477b83bd0a42010c6d683bb091235a2021c489083500fe28d852108420f342028df91b6500162168d1e800300045308001017600140008baa800b0004243805d000a01c46a7805f07d600fc00d865d112239347348443087e015c067809f079e01242a68e5b0096344429384b50892113434e81b119ae0c2c017867b006206bc36181b309c2185435987d10b92003402180650245015e3d7809e80a3344413e4043801a17ec41f403f807e0fac02f8071013e01243d7808c807f197424380cf013e00fc0a4860d001a1b4428088911c9a153472d862d0086019447a403f813e01241e783eb1a9e01742df803b81ae1532016c3cd0af234dc3bb4005813a00061d081bd074201b4028809500da0e8400280510cba00040288235140e00fc02f86cf02b6006c5548a5301da37840018e210e7e0442000c05100be08d4367801b02e20004016803b007f02dc536403b955228fc07687fe805b13d450980a507ae0264737400180be08d4367817102b6006c6a7804d005a000420f80888003121c00083ab0b1a11ac55485f10b1d000627a8a6f002618ac0008bba805b013427a801b1426285405283d707ea1e1c3c28cc90efe398c0758a09086a107c06f400580da0e8401680510076001450b865d00a2121c0728aab016e2aba002c65d0076121c072803f090e293c77e84f5000a2aa4529815f0afe000c71087410f121d5201fc0b9142900ee32e803b007e285c52a8aab01d2290201fc4f507b202e45378cbb140e179c01f403b80ae00ea016c05d00da0e8402880850cba014402e80970136285c5558a41106e1ffc01e840701da224401680f7155d026e04b809b01720f6450a85e70205026e1ec84f507d6353c0388e4d087e03fa04bc05f1a9e107c02680898a1a2242042c08514e100ee5418d8b0075021605c8a6f09ea121c02b815903be0fac6a783cd1c9a10fc06b83790896112445485611145015e05c8d8b14dd014602e8051012e29c40868057135617c40428a63042a138408980cd1cb6026c5134085821a17c44d58689026602240668a2680af29c40868057042a0ec427081130be20f6c27a83e907ea1e1c6648e5b0912101c0668efd0925015e1ed84f514e2043400d80570be2031202bca71021a015c2f883e90036396c2448407019a043a02bc3e900920f3c09e8ced0e0e021421883c308fe096c1248e310ba6)) (q (ReplayFast.packedGroup 6 0x393421f844901ae0de2040cc5d0002018407b83cd0106017402b83eb1c9a2244221843f005a035c2d28d5b06f20d9c2418d3502de14e40404083800200c402e83ef08fe021427e8cb90cba0164082804480b3000402c80de80c3000401880df0c0e1824030865d00b3016405c8399016d018630486070062018400080b9017501860c08061028901b6036800080c300040c5814f07c2037c02c80611bc639341b4871d086a056c7cf4081854a317c330871280df00040a580b90239014e0788185031e06440c9882a808b05c420887cf015d010e000865d019d0076051801c8057353c28d8c39005614fc31187d1053206cc0be403f89d602d201dc011022900c604a8000805f0fac6a78a808023012400083d500de006c00885bf07d6353c6c4826f00760112008cd8b01be00bc041812300360004024809507aa00fc021882f0a4a352c0088417084e34dc69a8d67006216a2021c001012a020416c81b703ea069c043827311be07f4021402f8002012404a808105b235bc0db81f5034e014c079812b104a214466e827310a60d0401740878732026a029c10d00a50206000806f022a01240c1880b0b66020201fc399007d020606f801b008a0052038c12f02660522035c0b902a9018e2758dbd02be022a00ec01d03760602030c4eb029d000600080c080a7006c2e383cd00e20e64058805f07d616fc04680d706f9011e05c8102808b017c1f5808c8003000406f839f0f1e3a8406640438732010a000c00101a9009e151829501f61652008c0ad034214740fc85390ad6071a005c3331c1d000e2b8809880031e3c000800b0006048a000c1150002018c02b400b81be0bbc06540038022060c001802702aa078c0688081001603b4040800b073e0382013c011014a060a008c1330102009c00580e90022009c06f8045014e02042b880a90d12032c16c805d00de02041f28001010e0d8423f815b02e605b40bc8d7510420b443e7872d0c3e189446287490212137c43b85bb018a22e406481da804f000c0aa4011827a03a4001808102aa002e030800b07ca00440304003808a078c02e808107ca021c2c083d5101608641ba818307fa044c06f805301ee03a404e846d02ba011c6c2817b019620cc32084df0e560284007800309d62b340628cc90e9a066c21a860905ba0b8416d8027119a12640d58699080e144c6f9402781d211b42c0808107ca01ac043815d008e20cc39784df018a0094304809d1a8205ec06580cd1196009c2d781c880c311b42b883e5024e018400387431f0502a673180bf0f3d00460088d84814b1e3c04380df07623eca04ec15501020f9406f8053013a03a42958123073e362c066409d81be1e3c00a83d5178615dc22083e700020272051c1af01b102766dc83868133177c2e04085882e3baa040c001017501ce0aa820d003101667b28156806702040c040318d1e0242013c3e302ca071475140158732033a000c087013a153c08a800107da006c0138487002a006403783cf067e00c40c181a51b1200ca02bcf65019d00ce1e7806f02a6138448f8257036e070c07181748063045404380310359005601381150002021c00c83b1030604cc08a83cf018611fc00d83ed0066196c0c38189021a138c65c83c502b6139400a8162806704541e7866b0af601cc19f805d1a6a396a013c05d00ae009c06a800119320062013c115004e05240728033018e046a013c01b00020fb408a83cb09f611cc2108dab1972016403781c11e460e0419f857b1a02190c013863080b329fc402405781aa000400d8115010e29fc0e8880480ab0e64042401581e6337c0da874707460052000c54f022a00043d7878e8063034404e400183a6029405481151cb6101c00080e71d461cac664873f006213ac17787bd01d500c6051811a8003045402b8e5b084e0f3c00d80870762060c0008055026604840a7817f0d1202640d881b7006214cc104827300b1000608a8e5b080e046c0a0813901e604ac04c8ea3000202f202cc917186e220202bc11500ae039c02c82ef0245015e00d8115010e0ec40c180570196015609982ef0216052c092810700a9015e1cc80568153044409b82ef029102960e98115014a0fa40bb818d025200cc08c8049079e396c2a6812d07c605942df8407084e34cc3cf8c430efe06640598435015102960e9801b022a021c0bb8161025200cc08c80a50e22060c1d883df01c1016608d80570272016407241d3822a204c08a801b010e00640e881ad835a04520e8c4210092341c74183b105a63c8432184ff013a1aac1088556839f04bc17f41cb803605520e4c3631a39071627584a4822b3c4406640a3827236f407240598146045402c41c39e860b541e440e38a66038a0e0c06f07a61a2a0dfc6850d1204ea0dec07308f20f22078c185104603c4422419586e20f22078c0f1032a063a0ddc2050031063e41688d3031e2122073c1290242031c07341b9926a095c4b540c387da030a03dcc8500f506de6b182890c9a0e020dacd811041049e37f872b1bb502f609380bc8363189c0d8401f896e007a002c3cb000902a624480a883670f343e641b18c3e06c20d7c20502a904161e6810480fb083403e41ad8246037c06380e883530ccc057402b853e14fc7174001800200aa0d3c0010f65069600085bc833f0004781419d8002) (q (ReplayFast.packedGroup 6 0xe64021800c800b3c4406683cf00920044062800b002e037c00485f706fa144c0028024801703140018011002e003c005401781be03cc011400b801217dc00e800b0436249441a8019057a03ea005c0090bee3c44066818300161a144b8801f0d5d004600483490189000e0018f1102aa00240fd820303fe060c0128023019a3a1427080d501be050c07480630196005c00a400583ca0012000c0110001008e00e8122804307ac004401f9d42004a00ec1150f5e004a002c1ff000a0912001c00300390036001800c8003012c000401b86d6000200cc00306b1005e32e80008027000c04f400f80060242005c00306b9002600180d8800b00e43ab87590e9a0022001c00b000a006c001400582aa004c0128005022e037c01a8077002e326c00787250ea2082c06f8005006a314200bc0270195004e01380cb01be001408b803500ee1c746218dbd0246000c00080df000a00d478880cd0852013c08b80770e46314c1f8805d0026060c7318dad01a9004e62e80f7009e1c8c3a4871d188609ec00b82590ab9000e05d85ad00ae0454009800118ba22440018e4d087e19741f580f700ba0f340168d5b00560bf40ca85a104b63b52009c001000a01d4035400b800603a2002c001012a0062001c11500ae3174000800b08f200c4001800500ba342c009802f018a352c06f8123003200040c1812b01e60d1400d819f1c0a1c8c3a4819702b601043e84013800a03140008c5d07d6000c00583cb00be004c07e80db000a08d438481bd0afa0a0c02e8d4f0d9e342c23c80310306007c2ed85d11b5a0bf4726804f1a02358c6678f19044a01cc3e481a3012e044c080401f8002001402f8013046a1c2400583cb07d606f42be80fd05060174018800318ba00041e583eb037a15f402f80fd1a9e11e40c18dad05fa10540278d0119ae2244014822500e6197c2e281508027002c23c80208017000462e803302de001402e80030062002c00d80f7003e140400983cd030601c401183eb1b12393406d8159197610fc07a802d06f20f24251842709061ab443e40338002001402e80030062002c00d80f7003e140400983cd030601c401180330fa20d9c6c4824f02b2075a019c00100160f34001802307d600cc3e8402380ba001400180310016006c07b801f0026060c06f884b018a2014103868708d601fa00fcc5d00020f341f7847f010a00b41e4401380021394011841102e206a2005c001000600c4002800b09ca0114011400b800200c40018183000a037c0aa80b9001604ec07f816700260e6411a846b007a2e5c09a400b8002037c0028003030600c40aa81bf0d5e0d1400585ef003e140432e8054803f25ac130898e8017000c0c180df000a00c41a281bf00e200d4106807d0e4a1c8c3b48749039e066c163815b015e14040dc40038002025400c80570002000c11a801b000a037c02f87d10e12056c005801f004600d4089813f00ee1c8c3a48c53007e01340a2403f8046311c087812118b2046a00fc1150002007c001823500be1c24002800b004614043e8815b00ba0fc46a7803f01fa393408f843f06a6011c1078e65009e09dc18c82cd00a1011e00d80df02aa0674157804710d6019412a8856808f0abc03d401f8002000c02f80fd1a9e01740538115039a32c2005c0010006051c20a84791a9e017400588910a6e1a5c00f84b30796045200fcd9d0001002e0a3847919960452001c01f0006002c23c81150043000462e83eb1b5a0bf4703804f0a0d002e00580038002000c07b801f028e01741e886a906a215542118d69011e06f2001c001003e000c1f5800b06a2108428a400b80ea0162001c001003e051c47480210126094c7b88629000201d400f8047028e23a4010809304a6089c002800b08f23c5c167844f08aa0d447268002808f000423c8f170596051c474802101ee01740558093045a0a941278253000a002c1678eb1008e03e416280528017000400283ef02e213ec0058cc2803f035400f80279eca010a00fc075000a037c2808023003e182c023802700b6034c23586b703161a0c03f401f800a140478880bb019a3d9406583e10002001406f80c5019e007c7268d8b02620da421a812302b603ba02dc5ef0bca062a001c0cf0176055406280cb0d6e01a42ef800311b626243e084bf07b9011e000800501fe02e40a640338462036a013c001008e053a002c03309fe3c440668421000a009c0008f11019a00cc02d869b0d22017402b841505fa3714448405b806611e408a84210796327a01fc00105260a6c0b5805a8067045402b8001007e00c40368061006626ec11a80f700ba393418687d1086a110c06e8c5f02b6198400c80d50196067406f803500f21c8c629871d0efe11ac09884eb1bca131c33f870e807f00040308033046a03dc018805d007e017c726830d01fa110c06e8c5f1cca19840448f6904e100fe018801900c200cc03680d5000226ec06f8131010201bc1cc803e8103378c3918c53080e3bb41cc80b480df0004027823509ba0dec28983b50b2234140c181690df901b60e58032809b337c0a540338002020c0308031010201641f5805f1c9a39ec221804d000200c403780330ffe1c8c3a481550002224402f83eb00ba037c023806d09d6337c0ad87d11ee208c426c86610c51020607b805d0102015c00083cd07d6) (ReplayFast.packedGroup 2 0x6000400940038076004a000c1551e2203341e780df0012000c002801701ee008c02e85f30042001c0c180011d0a286406a80e900c6032c00d832a8003037c0008014800f00dc1a082450eae1d64399871b00ce001c72d84070ad1001600286d101be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20494 : (runProg 6 (evenMask 217) (s20494,get4 s20494 0) p20494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h68 h72 h80 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1109,(R Z6628 u104 104),Z1109,Z1109⟩,⟨(R u121 Z2106 121),Z7703,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2879⟩,⟨⟨(R u72 Z285 72),Z5125,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1353,(R Z6834 u68 68),Z1353,Z1353⟩,(R u101 Z2320 101),Z3166⟩,⟨⟨Z647,Z5405,Z647,Z647⟩,⟨Z1526,(R Z7014 u104 104),Z1526,Z1526⟩,(R (R Z2485 u80 80) u104 104),Z3303⟩,⟨⟨(R Z775 u80 80),Z5805,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1763,Z7368,Z1763,Z1763⟩,Z2753,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R (R Z6735 u21 21) u68 68) u85 85),Z1141,Z1141⟩,⟨(R u108 Z2154 108),(R Z7803 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2936 121)⟩,⟨⟨Z406,Z5171,Z406,Z406⟩,⟨(R u91 Z1391 91),(R (R Z6862 u68 68) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2367,Z3200⟩,⟨⟨Z678,Z5453,Z678,Z678⟩,⟨Z1552,Z7178,Z1552,Z1552⟩,Z2584,Z3375⟩,⟨⟨(R u65 Z866 65),Z5863,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7540 u104 104),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2800,Z3743⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5041,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,(R Z6762 u68 68),Z1202,Z1202⟩,(R u108 Z2201 108),(R u121 Z2976 121)⟩,⟨⟨Z488,Z5190,Z488,Z488⟩,⟨(R u91 Z1428 91),Z6923,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2401,Z3251⟩,⟨⟨Z704,Z5508,Z704,Z704⟩,⟨(R u16 Z1620 16),Z7246,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R Z2644 u116 116),Z3446⟩,⟨⟨Z929,Z6100,Z929,Z929⟩,⟨(R u101 Z1898 101),(R (R Z7587 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2830,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5086,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1247 72),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u108 Z2272 108),(R u108 Z3097 108)⟩,⟨⟨(R u91 Z546 91),Z5320,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1504,Z6973,Z1504,Z1504⟩,Z2433,Z3273⟩,⟨⟨(R u16 Z729 16),Z5724,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1658 u80 80),(R (R Z7321 u21 21) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u52 (R u36 Z2661 36) 52),Z3570⟩,⟨⟨(R u91 Z982 91),Z6536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1972 37),(R (R Z7618 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2862,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4622,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1113,(R Z6720 u68 68),Z1113,Z1113⟩,⟨Z2135,(R Z7742 u104 104),Z2135,Z2135⟩,Z2900⟩,⟨⟨(R Z322 u8 8),Z5135,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1358,(R Z6842 u68 68),Z1358,Z1358⟩,Z2341,Z3178⟩,⟨⟨Z665,Z5413,Z665,Z665⟩,⟨Z1530,Z7037,Z1530,Z1530⟩,(R u121 Z2523 121),Z3309⟩,⟨⟨(R u16 Z783 16),Z5834,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1814 u100 100),Z7383,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2768,Z3692⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4914,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R Z6745 u68 68),Z1168,Z1168⟩,⟨(R u108 Z2158 108),(R Z7809 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z5175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R Z6875 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2374,Z3204⟩,⟨⟨(R u16 Z682 16),Z5463,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1584 91),Z7186,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2588 u116 116),Z3382⟩,⟨⟨Z906,Z5872,Z906,Z906⟩,⟨(R u37 Z1883 37),(R (R Z7567 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2804,Z3749⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1230 72),(R Z6769 u68 68),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u108 Z2250 108),(R u121 Z2980 121)⟩,⟨⟨Z501,Z5215,Z501,Z501⟩,⟨Z1470,Z6949,Z1470,Z1470⟩,Z2406,Z3259⟩,⟨⟨Z714,Z5594,Z714,Z714⟩,⟨(R u16 Z1626 16),Z7255,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u52 Z2649 52),Z3472⟩,⟨⟨Z933,(R Z6204 u104 104),Z933,Z933⟩,⟨(R u101 Z1904 101),(R (R Z7592 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2839,Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5093,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2276,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z5352,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1508,Z6986,Z1508,Z1508⟩,Z2438,Z3277⟩,⟨⟨Z739,Z5735,Z739,Z739⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7327 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2665 52),Z3603⟩,⟨⟨(R u52 Z1005 52),Z6564,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1996 101),(R (R Z7625 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2867,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4659,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,(R Z6725 u68 68),Z1133,Z1133⟩,⟨(R Z2141 u44 44),Z7754,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u72 Z336 72),Z5146,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1380 91),(R (R Z6848 u68 68) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2350 u38 38),Z3187⟩,⟨⟨Z670,Z5431,Z670,Z670⟩,⟨Z1539,Z7116,Z1539,Z1539⟩,Z2537,Z3313⟩,⟨⟨(R u16 Z790 16),Z5849,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z7495 u21 21) u85 85),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R Z2778 u38 38),Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4948,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R (R Z6751 u21 21) u68 68) u85 85),Z1182,Z1182⟩,⟨Z2163,(R Z7816 u104 104),Z2163,Z2163⟩,(R u121 Z2945 121)⟩,⟨⟨Z455,Z5180,Z455,Z455⟩,⟨(R u27 Z1404 27),(R Z6882 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2379,Z3209⟩,⟨⟨(R u16 Z686 16),Z5487,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1591 91),(R (R Z7221 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2592,Z3412⟩,⟨⟨Z914,(R Z5985 u68 68),Z914,Z914⟩,⟨(R u101 Z1890 101),(R (R Z7572 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2810,Z3757⟩⟩,⟨⟨⟨Z88,Z5075,Z88,Z88⟩,⟨Z1236,(R Z6774 u68 68),Z1236,Z1236⟩,(R u108 Z2256 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z508,Z5257,Z508,Z508⟩,⟨(R Z1495 u85 85),(R (R Z6961 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2418,Z3264⟩,⟨⟨(R Z719 u80 80),Z5607,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1641,(R Z7267 u104 104),Z1641,Z1641⟩,(R u52 (R u36 Z2653 36) 52),Z3495⟩,⟨⟨(R u91 Z964 91),(R (R Z6410 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),(R (R Z7600 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2854,Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5100,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R (R (R Z6816 u21 21) u68 68) u85 85),Z1307,Z1307⟩,(R u37 Z2291 37),(R u121 Z3138 121)⟩,⟨⟨Z565,Z5388,Z565,Z565⟩,⟨Z1513,Z6996,Z1513,Z1513⟩,(R u16 Z2445 16),Z3281⟩,⟨⟨Z765,Z5748,Z765,Z765⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7338,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 Z2703 37),Z3620⟩,⟨⟨(R Z1036 u68 68),Z6584,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z2000 101),Z7650,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u52 Z2871 52),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R Z6730 u68 68),Z1137,Z1137⟩,⟨(R u108 Z2147 108),(R Z7771 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z5161,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u91 Z1387 91),(R (R Z6857 u68 68) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2355 u38 38),Z3195⟩,⟨⟨(R u16 Z674 16),Z5442,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1547,Z7135,Z1547,Z1547⟩,(R u52 Z2557 52),Z3341⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5853,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7513,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2793,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),(R (R Z6756 u68 68) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2193 u44 44),(R u57 Z2953 57)⟩,⟨⟨Z480,Z5185,Z480,Z480⟩,⟨(R u91 Z1424 91),(R Z6909 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2388,Z3233⟩,⟨⟨Z690,Z5503,Z690,Z690⟩,⟨(R u91 Z1598 91),Z7233,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2636,Z3432⟩,⟨⟨Z922,Z6060,Z922,Z922⟩,⟨(R u101 Z1894 101),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2821,Z3814⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5082,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1242,(R Z6795 u68 68),Z1242,Z1242⟩,(R u108 Z2265 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z522 27),Z5297,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R (R Z6966 u21 21) u85 85),Z1500,Z1500⟩,Z2429,Z3269⟩,⟨⟨(R Z723 u80 80),Z5661,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1653 u80 80),Z7278,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u52 (R u36 Z2657 36) 52),Z3547⟩,⟨⟨(R u91 Z973 91),Z6456,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2858,Z3878⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5115,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1347,(R Z6827 u68 68),Z1347,Z1347⟩,(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨⟨(R u108 Z607 108),Z5401,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1518,Z7007,Z1518,Z1518⟩,(R u16 Z2455 16),Z3291⟩,⟨⟨(R Z771 u80 80),Z5752,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u100 100),Z7357,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u101 Z2734 101),Z3641⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z6612 u104 104),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u121 Z2093 121),Z7673,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2875,Z4327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,(R Z6714 u68 68),Z1110,Z1110⟩,⟨(R u121 Z2109 121),Z7721,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2887⟩,⟨⟨(R u72 Z287 72),Z5127,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1355,(R Z6837 u68 68),Z1355,Z1355⟩,(R u101 Z2322 101),Z3172⟩,⟨⟨Z648,Z5408,Z648,Z648⟩,⟨Z1527,(R Z7015 u104 104),Z1527,Z1527⟩,Z2488,Z3305⟩,⟨⟨(R u16 Z778 16),Z5813,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u36 Z1773 36),(R Z7371 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2755,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4904,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u85 85),(R Z6737 u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2155 108),(R Z7805 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z411 1),Z5172,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1392 91),(R Z6869 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2368,Z3201⟩,⟨⟨Z679,Z5457,Z679,Z679⟩,⟨(R u27 Z1571 27),(R Z7180 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2585,Z3376⟩,⟨⟨(R u65 Z872 65),Z5869,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1879 37),(R Z7541 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2801,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5053,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R Z6763 u68 68),Z1205,Z1205⟩,(R u108 Z2205 108),(R u121 Z2977 121)⟩,⟨⟨Z491,Z5191,Z491,Z491⟩,⟨(R u91 Z1429 91),(R Z6924 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2403,Z3252⟩,⟨⟨Z705,Z5568,Z705,Z705⟩,⟨Z1621,Z7248,Z1621,Z1621⟩,(R Z2645 u116 116),Z3449⟩,⟨⟨Z930,(R Z6201 u104 104),Z930,Z930⟩,⟨(R u101 Z1901 101),(R (R Z7588 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2831,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5089,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1249,(R (R (R Z6807 u21 21) u68 68) u85 85),Z1249,Z1249⟩,(R u108 (R Z2273 u100 100) 108),(R Z3100 u116 116)⟩,⟨⟨(R u91 Z548 91),Z5333,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1505,(R Z6974 u104 104),Z1505,Z1505⟩,Z2434,Z3274⟩,⟨⟨(R u16 Z731 16),Z5725,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7323 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2662 52),Z3575⟩,⟨⟨Z985,(R Z6538 u104 104),Z985,Z985⟩,⟨(R u37 Z1973 37),(R (R Z7620 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2863,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4646,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,(R Z6721 u68 68),Z1114,Z1114⟩,⟨(R Z2138 u44 44),(R Z7743 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z324 u8 8),Z5136,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1377 27),(R Z6843 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2342,Z3181⟩,⟨⟨Z666,Z5414,Z666,Z666⟩,⟨Z1531,Z7051,Z1531,Z1531⟩,(R u121 Z2525 121),Z3310⟩,⟨⟨(R u16 Z784 16),Z5841,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1815 u100 100),Z7386,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2774 u38 38),Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4926,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u21 21),(R Z6746 u68 68),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2160,(R Z7810 u104 104),Z2160,Z2160⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z5176,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R Z6876 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2376,Z3206⟩,⟨⟨(R u16 Z683 16),Z5474,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1585 91),(R Z7207 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2589 u116 116),Z3384⟩,⟨⟨Z908,(R Z5960 u68 68),Z908,Z908⟩,⟨(R u37 Z1885 37),(R (R Z7568 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2805,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5069,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1232,(R Z6770 u68 68),Z1232,Z1232⟩,(R u108 Z2252 108),(R u121 Z2981 121)⟩,⟨⟨Z504,Z5218,Z504,Z504⟩,⟨Z1476,(R Z6951 u104 104),Z1476,Z1476⟩,Z2407,Z3260⟩,⟨⟨Z715,Z5596,Z715,Z715⟩,⟨Z1628,(R Z7257 u104 104),Z1628,Z1628⟩,(R u52 (R u36 Z2650 36) 52),Z3475⟩,⟨⟨Z934,(R Z6262 u104 104),Z934,Z934⟩,⟨(R u101 Z1936 101),(R (R Z7594 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2841,Z3858⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5095,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),Z5366,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1509,Z6990,Z1509,Z1509⟩,(R u16 Z2439 16),Z3278⟩,⟨⟨Z761,Z5736,Z761,Z761⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7330 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u52 (R u36 Z2666 36) 52),Z3604⟩,⟨⟨(R u52 Z1008 52),(R Z6571 u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1997 101),Z7643,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2868,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4662,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1134,(R Z6726 u68 68),Z1134,Z1134⟩,⟨(R Z2143 u44 44),Z7757,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2917 57)⟩,⟨⟨Z352,Z5147,Z352,Z352⟩,⟨(R u91 Z1381 91),(R Z6850 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2351 u38 38),Z3192⟩,⟨⟨Z671,Z5432,Z671,Z671⟩,⟨Z1542,Z7118,Z1542,Z1542⟩,Z2541,Z3315⟩,⟨⟨(R u16 Z793 16),Z5850,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u36 Z1822 36),(R (R Z7499 u21 21) u85 85),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2779 u38 38),Z3710⟩⟩,⟨⟨⟨Z35,Z4959,Z35,Z35⟩,⟨Z1183,(R Z6753 u68 68),Z1183,Z1183⟩,⟨Z2168,(R Z7817 u104 104),Z2168,Z2168⟩,(R u57 Z2947 57)⟩,⟨⟨Z459,Z5181,Z459,Z459⟩,⟨(R u91 Z1421 91),(R Z6883 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2380,Z3210⟩,⟨⟨(R u16 Z687 16),Z5490,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1592 91),(R (R Z7222 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2593 u116 116),Z3413⟩,⟨⟨Z916,(R Z5996 u68 68),Z916,Z916⟩,⟨(R u101 Z1891 101),(R (R Z7573 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2813,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5077,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1237 72),(R Z6776 u68 68),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u108 Z2259 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z509,Z5261,Z509,Z509⟩,⟨Z1496,(R (R Z6962 u21 21) u85 85),Z1496,Z1496⟩,Z2420,Z3265⟩,⟨⟨(R Z720 u80 80),Z5634,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1643,(R Z7269 u104 104),Z1643,Z1643⟩,(R u52 Z2654 52),Z3496⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),(R (R Z7602 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2855,Z3868⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5101,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1324,(R (R (R Z6817 u21 21) u68 68) u85 85),Z1324,Z1324⟩,(R u101 Z2304 101),(R u121 Z3142 121)⟩,⟨⟨(R u16 Z576 16),Z5393,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1514,Z6999,Z1514,Z1514⟩,Z2449,Z3282⟩,⟨⟨Z766,Z5749,Z766,Z766⟩,⟨Z1712,Z7347,Z1712,Z1712⟩,(R u37 Z2708 37),Z3633⟩,⟨⟨(R Z1037 u116 116),Z6596,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u36 Z2028 36),(R Z7652 u104 104),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u52 Z2872 52),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,(R Z6731 u68 68),Z1138,Z1138⟩,⟨Z2148,(R Z7773 u104 104),Z2148,Z2148⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5162,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R (R Z6858 u68 68) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2358,Z3196⟩,⟨⟨(R u16 Z675 16),Z5443,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1548,(R Z7147 u104 104),Z1548,Z1548⟩,Z2573,Z3353⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5854,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7520,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2794,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5011,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u85 85),(R Z6758 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2194 u44 44),(R u57 Z2956 57)⟩,⟨⟨Z481,Z5187,Z481,Z481⟩,⟨(R u91 Z1425 91),Z6911,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2389,Z3239⟩,⟨⟨Z691,Z5504,Z691,Z691⟩,⟨Z1606,Z7236,Z1606,Z1606⟩,Z2639,Z3433⟩,⟨⟨Z924,(R Z6070 u104 104),Z924,Z924⟩,⟨(R u101 Z1895 101),(R (R Z7583 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2824,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5083,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1243 72),(R Z6796 u68 68),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u108 Z2268 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z531 27),Z5309,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1501,(R (R Z6969 u21 21) u85 85),Z1501,Z1501⟩,Z2430,Z3270⟩,⟨⟨Z724,Z5689,Z724,Z724⟩,⟨(R Z1655 u80 80),Z7285,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u52 Z2658 52),Z3550⟩,⟨⟨(R u91 Z977 91),Z6460,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2859,Z3879⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5116,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1350,(R Z6829 u68 68),Z1350,Z1350⟩,(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5402,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1519,(R Z7010 u104 104),Z1519,Z1519⟩,(R u108 Z2462 108),Z3294⟩,⟨⟨(R Z772 u80 80),Z5796,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1760 u100 100),Z7360,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u101 Z2738 101),Z3661⟩,⟨⟨Z1095,(R Z6620 u104 104),Z1095,Z1095⟩,⟨(R u121 Z2096 121),Z7685,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u52 Z2876 52),Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,(R Z6717 u68 68),Z1111,Z1111⟩,⟨Z2112,(R Z7733 u104 104),Z2112,Z2112⟩,Z2889⟩,⟨⟨Z298,Z5131,Z298,Z298⟩,⟨Z1356,(R Z6839 u68 68),Z1356,Z1356⟩,Z2325,Z3173⟩,⟨⟨Z656,Z5409,Z656,Z656⟩,⟨Z1528,Z7022,Z1528,Z1528⟩,(R u121 Z2516 121),Z3306⟩,⟨⟨(R u16 Z780 16),Z5814,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1812 u100 100),(R Z7372 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2762,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4905,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1146 u85 85),(R Z6738 u68 68),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2156 108),(R Z7806 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z5173,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1393 91),(R Z6872 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2369,Z3202⟩,⟨⟨Z680,Z5460,Z680,Z680⟩,⟨(R u27 Z1572 27),Z7182,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2586,Z3378⟩,⟨⟨(R Z878 u85 85),Z5870,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),(R Z7544 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2802,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5062,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z6766 u21 21) u68 68) u85 85),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2207,(R u121 Z2978 121)⟩,⟨⟨Z497,Z5192,Z497,Z497⟩,⟨(R u91 Z1430 91),Z6926,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2404,Z3257⟩,⟨⟨Z706,Z5571,Z706,Z706⟩,⟨(R u16 Z1622 16),(R Z7249 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2646,Z3469⟩,⟨⟨Z931,(R Z6202 u104 104),Z931,Z931⟩,⟨(R u101 Z1902 101),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2833,Z3824⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5090,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 (R Z2274 u100 100) 108),Z3105⟩,⟨⟨(R u91 Z550 91),Z5341,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1506,Z6980,Z1506,Z1506⟩,Z2435,Z3275⟩,⟨⟨(R u16 Z733 16),Z5728,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u52 (R u36 Z2663 36) 52),Z3579⟩,⟨⟨Z1001,(R Z6540 u104 104),Z1001,Z1001⟩,⟨(R u37 Z1974 37),(R (R Z7621 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u52 Z2864 52),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4657,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1115,(R Z6722 u68 68),Z1115,Z1115⟩,⟨(R Z2139 u44 44),(R Z7746 u104 104),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u72 Z334 72),Z5141,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),(R Z6846 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2345,Z3183⟩,⟨⟨Z668,Z5415,Z668,Z668⟩,⟨Z1537,Z7058,Z1537,Z1537⟩,(R u121 Z2529 121),Z3311⟩,⟨⟨(R u16 Z787 16),Z5847,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1817,(R (R Z7490 u21 21) u85 85),Z1817,Z1817⟩,(R Z2776 u38 38),Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4930,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R Z6747 u68 68),Z1180,Z1180⟩,⟨Z2161,(R Z7811 u104 104),Z2161,Z2161⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z447 65),Z5177,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1402 27),(R Z6877 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2377,Z3207⟩,⟨⟨(R u16 Z684 16),Z5479,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1586 91),Z7213,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2590 u116 116),Z3386⟩,⟨⟨Z911,(R (R (R Z5978 u21 21) u68 68) u85 85),Z911,Z911⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7569 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2806,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z1233 72),(R (R Z6771 u68 68) u104 104),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u108 Z2253 108),(R u121 Z2982 121)⟩,⟨⟨Z506,Z5220,Z506,Z506⟩,⟨Z1483,Z6956,Z1483,Z1483⟩,Z2409,Z3262⟩,⟨⟨Z716,Z5604,Z716,Z716⟩,⟨Z1634,Z7263,Z1634,Z1634⟩,(R u52 Z2651 52),Z3489⟩,⟨⟨Z935,(R Z6264 u104 104),Z935,Z935⟩,⟨(R u101 Z1937 101),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2849,Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5098,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),Z5383,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1511,Z6992,Z1511,Z1511⟩,Z2443,Z3279⟩,⟨⟨Z763,Z5737,Z763,Z763⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7333,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u52 (R u36 Z2667 36) 52),Z3613⟩,⟨⟨Z1016,(R Z6572 u104 104),Z1016,Z1016⟩,⟨(R u101 Z1998 101),(R Z7644 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2869,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,(R Z6728 u68 68),Z1135,Z1135⟩,⟨(R u108 Z2144 108),Z7761,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u72 Z382 72),Z5158,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1382 91),(R Z6851 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2353 u38 38),Z3193⟩,⟨⟨(R u16 Z672 16),Z5439,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1545,Z7126,Z1545,Z1545⟩,(R u52 Z2553 52),Z3316⟩,⟨⟨(R u16 Z796 16),Z5851,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z7504 u104 104),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2784,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4962,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R Z6754 u68 68),Z1184,Z1184⟩,⟨Z2170,Z7836,Z2170,Z2170⟩,(R u57 Z2949 57)⟩,⟨⟨Z475,Z5183,Z475,Z475⟩,⟨(R u91 Z1422 91),Z6901,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2381,Z3211⟩,⟨⟨Z688,Z5492,Z688,Z688⟩,⟨(R u91 Z1596 91),Z7229,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2594,Z3415⟩,⟨⟨Z918,(R (R Z5998 u68 68) u104 104),Z918,Z918⟩,⟨(R u101 Z1892 101),(R (R Z7577 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2814,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5079,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1239 72),(R Z6777 u68 68),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u108 Z2261 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z510,Z5264,Z510,Z510⟩,⟨(R Z1498 u85 85),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2421,Z3266⟩,⟨⟨(R Z721 u80 80),Z5649,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1647,(R Z7270 u104 104),Z1647,Z1647⟩,(R u52 (R u36 Z2655 36) 52),Z3539⟩,⟨⟨(R u91 Z970 91),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),(R (R Z7603 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2856,Z3875⟩⟩,⟨⟨⟨Z247,Z5108,Z247,Z247⟩,⟨Z1330,(R Z6819 u68 68),Z1330,Z1330⟩,(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨⟨(R Z589 u44 44),Z5399,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1515,(R Z7001 u104 104),Z1515,Z1515⟩,(R u16 Z2450 16),Z3283⟩,⟨⟨Z768,Z5750,Z768,Z768⟩,⟨(R Z1737 u38 38),Z7351,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2729 101),Z3635⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z6606 u104 104),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7661 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2873,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4717,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R Z6732 u68 68),Z1139,Z1139⟩,⟨Z2150,(R Z7774 u104 104),Z2150,Z2150⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z5165,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1389 91),(R (R Z6860 u68 68) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2361,Z3198⟩,⟨⟨Z676,Z5450,Z676,Z676⟩,⟨Z1550,(R Z7150 u104 104),Z1550,Z1550⟩,Z2574,Z3372⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5857,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u36 Z1831 36),(R Z7523 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2796,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1200 u85 85),(R Z6759 u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2197 108),(R u121 Z2973 121)⟩,⟨⟨Z482,Z5188,Z482,Z482⟩,⟨(R u91 Z1426 91),(R (R Z6919 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2392,Z3245⟩,⟨⟨Z702,Z5505,Z702,Z702⟩,⟨(R u16 Z1616 16),Z7238,(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R Z2641 u116 116),Z3441⟩,⟨⟨Z925,(R Z6072 u104 104),Z925,Z925⟩,⟨(R u101 Z1896 101),(R (R Z7585 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2827,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1244 72),(R Z6800 u68 68),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u108 (R Z2270 u100 100) 108),(R Z3075 u44 44)⟩,⟨⟨(R u91 Z541 91),Z5312,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1502,(R (R Z6970 u21 21) u85 85),Z1502,Z1502⟩,Z2431,Z3271⟩,⟨⟨(R u16 Z726 16),Z5704,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1656 u80 80),Z7291,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u52 (R u36 Z2659 36) 52),Z3566⟩,⟨⟨(R u91 Z979 91),Z6488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1970 37),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u52 Z2860 52),Z3880⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5120,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1351,(R Z6830 u68 68),Z1351,Z1351⟩,(R u101 Z2316 101),Z3155⟩,⟨⟨Z640,Z5403,Z640,Z640⟩,⟨Z1520,(R Z7011 u104 104),Z1520,Z1520⟩,(R u108 Z2467 108),Z3297⟩,⟨⟨(R Z773 u80 80),Z5798,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1761 u100 100),(R Z7362 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u101 Z2740 101),Z3663⟩,⟨⟨Z1106,(R Z6622 u104 104),Z1106,Z1106⟩,⟨(R u121 Z2100 121),Z7688,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u52 Z2877 52),Z4538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1112,(R (R (R Z6718 u21 21) u68 68) u85 85),Z1112,Z1112⟩,⟨Z2117,Z7739,Z2117,Z2117⟩,Z2894⟩,⟨⟨Z300,Z5134,Z300,Z300⟩,⟨Z1357,(R (R Z6840 u68 68) u104 104),Z1357,Z1357⟩,Z2329,Z3174⟩,⟨⟨Z660,Z5412,Z660,Z660⟩,⟨Z1529,Z7029,Z1529,Z1529⟩,(R u121 Z2519 121),Z3308⟩,⟨⟨(R u16 Z781 16),Z5819,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1813 u100 100),(R Z7375 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2766,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4910,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z6743 u68 68),Z1148,Z1148⟩,⟨(R u108 Z2157 108),(R Z7807 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z5174,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z6873 u68 68),Z1394,Z1394⟩,Z2371,Z3203⟩,⟨⟨Z681,Z5462,Z681,Z681⟩,⟨(R u91 Z1580 91),Z7183,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2587,Z3380⟩,⟨⟨Z894,Z5871,Z894,Z894⟩,⟨(R u37 Z1881 37),Z7555,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2803,Z3747⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5065,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1229,(R Z6768 u68 68),Z1229,Z1229⟩,Z2222,(R u121 Z2979 121)⟩,⟨⟨Z499,Z5214,Z499,Z499⟩,⟨Z1447,Z6927,Z1447,Z1447⟩,Z2405,Z3258⟩,⟨⟨Z707,Z5587,Z707,Z707⟩,⟨(R u16 Z1625 16),Z7252,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u52 Z2648 52),Z3470⟩,⟨⟨Z932,(R Z6203 u104 104),Z932,Z932⟩,⟨(R u101 Z1903 101),(R (R Z7591 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2837,Z3833⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5091,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 (R Z2275 u100 100) 108),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z554 91),Z5348,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1507,Z6983,Z1507,Z1507⟩,Z2437,Z3276⟩,⟨⟨(R u16 Z734 16),Z5734,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7326 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u52 (R u36 Z2664 36) 52),Z3593⟩,⟨⟨(R u52 Z1002 52),Z6552,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1995 101),(R (R Z7622 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u52 Z2865 52),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,(R (R Z6723 u68 68) u104 104),Z1132,Z1132⟩,⟨(R Z2140 u44 44),(R Z7747 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u72 Z335 72),Z5144,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1379 91),(R Z6847 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2348,Z3186⟩,⟨⟨Z669,Z5417,Z669,Z669⟩,⟨Z1538,(R (R (R Z7099 u21 21) u85 85) u104 104),Z1538,Z1538⟩,(R u121 Z2532 121),Z3312⟩,⟨⟨(R u16 Z789 16),Z5848,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u36 Z1819 36),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2777 u38 38),Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4933,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R Z6748 u68 68),Z1181,Z1181⟩,⟨Z2162,(R Z7815 u104 104),Z2162,Z2162⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z5179,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R Z6881 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2378,Z3208⟩,⟨⟨(R u16 Z685 16),Z5481,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1590 91),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2591 u116 116),Z3390⟩,⟨⟨Z913,(R (R (R Z5980 u21 21) u68 68) u85 85),Z913,Z913⟩,⟨(R u101 Z1889 101),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2808,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5073,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1235 72),(R Z6773 u68 68),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u108 Z2255 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z507,Z5221,Z507,Z507⟩,⟨(R Z1494 u85 85),(R (R Z6960 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2417,Z3263⟩,⟨⟨Z717,Z5606,Z717,Z717⟩,⟨Z1636,(R Z7266 u104 104),Z1636,Z1636⟩,(R u52 Z2652 52),Z3491⟩,⟨⟨(R u27 Z941 27),Z6272,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1938 101),(R (R Z7599 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2853,Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5099,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨⟨Z560,Z5386,Z560,Z560⟩,⟨Z1512,(R Z6993 u104 104),Z1512,Z1512⟩,(R u16 Z2444 16),Z3280⟩,⟨⟨Z764,Z5747,Z764,Z764⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7335 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2700,Z3619⟩,⟨⟨Z1026,Z6580,Z1026,Z1026⟩,⟨(R u101 Z1999 101),Z7647,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u52 Z2870 52),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4669,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R Z6729 u68 68),Z1136,Z1136⟩,⟨(R u108 Z2145 108),(R Z7770 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z5159,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1384 91),(R Z6855 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2354 u38 38),Z3194⟩,⟨⟨(R u16 Z673 16),Z5441,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1546,Z7132,Z1546,Z1546⟩,(R u52 Z2554 52),Z3339⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5852,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u36 Z1825 36),Z7506,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2790,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5005,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1194,(R Z6755 u68 68),Z1194,Z1194⟩,(R Z2191 u44 44),(R u57 Z2952 57)⟩,⟨⟨Z478,Z5184,Z478,Z478⟩,⟨(R u91 Z1423 91),Z6906,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2382,Z3219⟩,⟨⟨Z689,Z5493,Z689,Z689⟩,⟨(R u91 Z1597 91),(R Z7230 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2632,Z3420⟩,⟨⟨Z920,(R (R Z6000 u68 68) u104 104),Z920,Z920⟩,⟨(R u101 Z1893 101),(R (R Z7578 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2815,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5081,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z1241 72),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u108 Z2262 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z511,Z5294,Z511,Z511⟩,⟨(R Z1499 u85 85),(R (R Z6965 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2427,Z3268⟩,⟨⟨Z722,Z5659,Z722,Z722⟩,⟨Z1650,(R Z7271 u104 104),Z1650,Z1650⟩,(R u52 Z2656 52),Z3546⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2857,Z3876⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5113,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1344,(R Z6823 u68 68),Z1344,Z1344⟩,(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨⟨(R u108 Z595 108),Z5400,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1517,Z7003,Z1517,Z1517⟩,(R u16 Z2451 16),Z3284⟩,⟨⟨Z770,Z5751,Z770,Z770⟩,⟨Z1755,(R Z7354 u104 104),Z1755,Z1755⟩,(R u101 Z2732 101),Z3637⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z6610 u104 104),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u57 Z2067 57),(R Z7665 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2874,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z6734 u68 68),Z1140,Z1140⟩,⟨Z2152,(R Z7775 u104 104),Z2152,Z2152⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z5168,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1390 91),(R (R Z6861 u68 68) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2362,Z3199⟩,⟨⟨Z677,Z5452,Z677,Z677⟩,⟨Z1551,Z7177,Z1551,Z1551⟩,Z2577,Z3373⟩,⟨⟨(R u65 Z859 65),Z5859,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7531 u104 104),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2797,Z3742⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5038,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z6761 u68 68),Z1201,Z1201⟩,(R u108 Z2198 108),(R u121 Z2974 121)⟩,⟨⟨Z485,Z5189,Z485,Z485⟩,⟨(R u91 Z1427 91),Z6921,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2395,Z3246⟩,⟨⟨Z703,Z5506,Z703,Z703⟩,⟨(R u16 Z1618 16),Z7242,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R Z2642 u116 116),Z3443⟩,⟨⟨Z927,Z6080,Z927,Z927⟩,⟨(R u101 Z1897 101),(R (R Z7586 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2829,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5085,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1245,(R Z6804 u68 68),Z1245,Z1245⟩,(R u108 (R Z2271 u100 100) 108),(R u108 Z3094 108)⟩,⟨⟨(R u91 Z544 91),Z5314,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1503,Z6972,Z1503,Z1503⟩,Z2432,Z3272⟩,⟨⟨(R u16 Z728 16),Z5718,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1657 u80 80),(R Z7312 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u52 Z2660 52),Z3569⟩,⟨⟨(R u91 Z980 91),Z6512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1971 37),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2861,Z3881⟩⟩,⟨⟨⟨(R u72 Z284 72),Z5123,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1352,(R Z6833 u68 68),Z1352,Z1352⟩,(R u101 Z2317 101),Z3158⟩,⟨⟨Z642,Z5404,Z642,Z642⟩,⟨Z1524,(R Z7013 u104 104),Z1524,Z1524⟩,(R u108 Z2473 108),Z3302⟩,⟨⟨(R Z774 u80 80),Z5799,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),Z7364,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2748 u85 85),Z3666⟩,⟨⟨Z1108,(R Z6624 u104 104),Z1108,Z1108⟩,⟨(R u121 Z2102 121),Z7695,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u52 Z2878 52),Z4542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20494 ok20494)
