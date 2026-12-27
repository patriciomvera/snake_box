import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s15305 : Store4 := (node (node (node (node (node (lf 90117) (lf 14832738445) (lf 17114833147) (lf 8117261023746805940236)) (node (lf 119859250954395) (lf 68725987057755) (lf 3522881) (lf 9445777877827245113356)) (node (lf 128655344124076) (lf 1099005867797004452) (lf 8855220867485170778140) (lf 1071978764487606286)) (node (lf 12819325103) (lf 62129856946225) (lf 12013043726) (lf 999895880608284720))) (node (node (lf 122891) (lf 101553901350691461298487368) (lf 1153060609204256988) (lf 8560027917512914272268)) (node (lf 121506840682637) (lf 9298167940976408625308) (lf 3260747) (lf 990879885126008846)) (node (lf 130303739076749) (lf 9150666052579048063144) (lf 8412670162993851039802) (lf 87971265249306)) (node (lf 565315) (lf 141303419363505) (lf 12013928496) (lf 14898937936))) (node (node (lf 5436088335) (lf 135254830145746) (lf 70926889590849) (lf 120955675049996)) (node (lf 106113677910173) (lf 70925010329681) (lf 3318163) (lf 96761721257998)) (node (lf 1482931) (lf 68726792429613) (lf 9371972926716181774420) (lf 10737991712)) (node (lf 5436416071) (lf 2023635) (lf 12013142084) (lf 130849266253892))) (node (node (lf 1253401) (lf 8120770585) (lf 3293453) (lf 1044912086343794700)) (node (lf 125356406538405) (lf 1153045214564941984) (lf 3187075) (lf 122052099473422)) (node (lf 16711622837) (lf 69826572574823) (lf 135799081828364) (lf 120957285662756)) (node (lf 1794255) (lf 16443416757) (lf 1071933684510212108) (lf 1071984262045827152)))) (node (node (node (lf 548883) (lf 6376005711) (lf 17114816699) (lf 87970325725196)) (node (lf 51129237069845) (lf 105181121531399715726983244) (lf 3227973) (lf 9932275726)) (node (lf 59926672416805) (lf 61029942616135) (lf 9298167905236374257692) (lf 8117306064141126238228)) (node (lf 17114325167) (lf 70926084186217) (lf 120958292295694) (lf 573508))) (node (node (lf 81000834017453136196747268) (lf 6241820755) (lf 115457138711704186634616894) (lf 96766418878476)) (node (lf 990878240020267148) (lf 9371954918371161194702) (lf 3244369) (lf 792723697592205326)) (node (lf 16040468655) (lf 1925227) (lf 8265096218100487585864) (lf 10335420442)) (node (lf 97926681115943860034904130) (lf 141303419314353) (lf 990890336124108848) (lf 17180917840))) (node (node (lf 5436219405) (lf 8120885333) (lf 116061638510497148659695712) (lf 130851279847436)) (node (lf 864779649745649816) (lf 6510321697) (lf 3244397) (lf 557070)) (node (lf 101716973625493) (lf 110016824881924623630434348) (lf 9298240000213807661152) (lf 127554087092256)) (node (lf 57729796874309) (lf 2056371) (lf 666609712007069708) (lf 1062970465587003460))) (node (node (lf 12416393365) (lf 6376104027) (lf 3244303) (lf 1044912086343876620)) (node (lf 11879653541) (lf 1876069) (lf 3309953) (lf 5369282574)) (node (lf 16711622825) (lf 110621361578709332567638062) (lf 1112510063635562508) (lf 990882084149575716)) (node (lf 1679437) (lf 2089207) (lf 81373255860236) (lf 1679437)))) (node (node (node (lf 4630618117) (lf 7449731143) (lf 70926889492573) (lf 8781370831999322030092)) (node (lf 88521223397525) (lf 105181121531399715324264476) (lf 3162439) (lf 1062930883167813646)) (node (lf 11879686285) (lf 135255904026855) (lf 8855446048566051340318) (lf 120956211920916)) (node (lf 11806492703664705503264) (lf 70926084186161) (lf 130853897093134) (lf 15570108484))) (node (node (lf 13691617421) (lf 51132995510293) (lf 141304358756543) (lf 8117360102938608271372)) (node (lf 52228882915343) (lf 9371954918370892693662) (lf 3277145) (lf 90165322481678)) (node (lf 3288719401) (lf 16040960235) (lf 8265105225299742343240) (lf 1062934181703188506)) (node (lf 98531217821735768226848834) (lf 111830139851395718072385586) (lf 1466436) (lf 130856648556636))) (node (node (lf 83418980732527781374738436) (lf 6510272537) (lf 9482761497348356702400) (lf 990868890010025996)) (node (lf 1008911880453079192) (lf 8657838161) (lf 3285391) (lf 14898937870)) (node (lf 2023609) (lf 9298240007368016167116) (lf 98415686041612) (lf 1071944679626932256)) (node (lf 876621) (lf 8389566565) (lf 9395355660) (lf 1153052355081388100))) (node (node (lf 85232590831888008332066826) (lf 6376087579) (lf 3162395) (lf 8560280119092047478796)) (node (lf 12416589993) (lf 59930162274341) (lf 7896107267041817853976) (lf 130849266253838)) (node (lf 12819325083) (lf 8855513644349823500462) (lf 1112519959240359948) (lf 11811815472)) (node (lf 5436448781) (lf 8658034793) (lf 8117234002149041668108) (lf 5436448781)))) (node (node (node (lf 1646761) (lf 16040845519) (lf 1153060609606975724) (lf 738667309400621068)) (node (lf 121506572230805) (lf 8265136760400524181660) (lf 3293511) (lf 792721498568917006)) (node (lf 15906218125) (lf 108807751488355205487820872) (lf 9298239971626505338924) (lf 140747421515796)) (node (lf 141300197695649) (lf 141303419363565) (lf 12013797408) (lf 655430))) (node (node (lf 2214715405) (lf 1098999269653364884) (lf 9445881518900173848766) (lf 8781442889593360089100)) (node (lf 104464343359642) (lf 53332690051153) (lf 3277149) (lf 1062939679260966926)) (node (lf 1080969475564880044) (lf 1941613) (lf 9298239987019668127816) (lf 792721500716531744)) (node (lf 1646665) (lf 2007251) (lf 2023504) (lf 5369282628))) (node (node (lf 98966516727957) (lf 6510256201) (lf 3178765) (lf 1152998479011282956)) (node (lf 88255274378863047984037892) (lf 123710025212065) (lf 3539315) (lf 17180917774)) (node (lf 8120639541) (lf 9298240007367613317292) (lf 806241099718197260) (lf 8191345248612301635616)) (node (lf 99740291233317385855844362) (lf 16712114357) (lf 990868890009583628) (lf 1071977664975962182))) (node (node (lf 102815008792731) (lf 14832853147) (lf 3309861) (lf 8781650055176219508748)) (node (lf 12550791341) (lf 130307766132901) (lf 9150548914451132366872) (lf 130849266335758)) (node (lf 8523341883) (lf 1974385) (lf 98417296834574) (lf 130853695766576)) (node (lf 7315628109) (lf 1121531563521933496) (lf 9445399575458545303564) (lf 7315628109))))) (node (node (node (node (lf 155653) (lf 15906480269) (lf 16980598971) (lf 8559982881516640485388)) (node (lf 119859250970779) (lf 68725718605909) (lf 3547567) (lf 9445804899425009385484)) (node (lf 15704998060) (lf 1099008066820260004) (lf 8855301932278463594524) (lf 1062977062656868366)) (node (lf 12819325087) (lf 62129856913489) (lf 12013060110) (lf 1044931877553078320))) (node (node (lf 221195) (lf 102157552558725185994768402) (lf 2089087) (lf 8707601870102859120652)) (node (lf 121506572181645) (lf 105785658228184424664186958) (lf 3342667) (lf 1044923081459761166)) (node (lf 1433647) (lf 8855486620552901755048) (lf 8855446067257749012544) (lf 90170288537626)) (node (lf 581699) (lf 141303419347177) (lf 98418102403120) (lf 15570108496))) (node (node (lf 5436219407) (lf 16510542034) (lf 70926889525345) (lf 122055186694156)) (node (lf 123708011454623) (lf 53332689952801) (lf 3309929) (lf 96762392346638)) (node (lf 1532083) (lf 110016824881924623630630988) (lf 8855446079352376918102) (lf 10738073632)) (node (lf 57729796874311) (lf 2023603) (lf 135805256138820) (lf 140746078863428))) (node (node (lf 2214797333) (lf 12691900407449786155032) (lf 3326221) (lf 1071933684510670860)) (node (lf 1026919682631073957) (lf 140752589668512) (lf 3219847) (lf 127550328700942)) (node (lf 12953526441) (lf 69826438324327) (lf 98415686500364) (lf 122056797306916)) (node (lf 1925327) (lf 991351) (lf 1152998479010840588) (lf 8781695135152958406748)))) (node (node (node (lf 9518817198302440800260) (lf 7449747535) (lf 16846250171) (lf 720652911562194956)) (node (lf 51129237069837) (lf 105180088500219139439820828) (lf 3260741) (lf 81368424022030)) (node (lf 59926672416781) (lf 61029808365639) (lf 8855211861385427648542) (lf 96766955749396)) (node (lf 17114325151) (lf 62129722695761) (lf 135804450734094) (lf 655428))) (node (node (lf 112711552966797) (lf 6241820741) (lf 141304358985951) (lf 792710504794947596)) (node (lf 1302559) (lf 8265145767599913156766) (lf 3260753) (lf 11006148622)) (node (lf 131404458762415) (lf 7449976939) (lf 8412670170690432434248) (lf 122056126218266)) (node (lf 97926090784102505085681668) (lf 1153054011731837160) (lf 999897535378866224) (lf 122060555403356))) (node (node (lf 5436219425) (lf 5839167513) (lf 9482770506747171700928) (lf 140746884644876)) (node (lf 1008894837821505688) (lf 70925010313297) (lf 3309933) (lf 573454)) (node (lf 1098979476296319140) (lf 110016824868412175078228012) (lf 9372026976508780085344) (lf 129753110380576)) (node (lf 7047028805) (lf 1859763) (lf 720652908340822028) (lf 1071978764487606340))) (node (node (lf 12416458905) (lf 6241869907) (lf 3260687) (lf 1062926485121794060)) (node (lf 128104984289445) (lf 59930430971973) (lf 1080950779504255006) (lf 120952453644302)) (node (lf 16711622809) (lf 110621361574202983892762670) (lf 1112511163147206668) (lf 8781641061171104284708)) (node (lf 5436448837) (lf 2023655) (lf 666609715228344332) (lf 5436448837)))) (node (node (node (lf 4630683653) (lf 5302181903) (lf 68727329366109) (lf 6493992581253686394892)) (node (lf 88521223397517) (lf 123709890978005) (lf 3211591) (lf 10334978062)) (node (lf 15906250925) (lf 135255904018658) (lf 8412670153098246389800) (lf 122055723565076)) (node (lf 106115691323553) (lf 62129722499121) (lf 135805658841102) (lf 15838576708))) (node (node (lf 112161730035853) (lf 121510330785941) (lf 140203773386943) (lf 8191147079233580695564)) (node (lf 105014166282395) (lf 9371950412022486253726) (lf 3178845) (lf 990882084149297166)) (node (lf 3288703017) (lf 1941739) (lf 9150548940839411433544) (lf 90170691190816)) (node (lf 12027664488512367419458) (lf 2023669) (lf 655411) (lf 140752253354076))) (node (node (lf 83418980840616371454885892) (lf 8120885321) (lf 3162371) (lf 999876089398984716)) (node (lf 1008911880453062808) (lf 6510223393) (lf 3309935) (lf 15570108430)) (node (lf 1564851) (lf 9298240007368016167084) (lf 135799081385996) (lf 990879885126402080)) (node (lf 745551) (lf 8389566549) (lf 76970377461772) (lf 127550328799302))) (node (node (lf 85232590957989897477251082) (lf 14967087323) (lf 3244315) (lf 8781641047976964751372)) (node (lf 128105521225897) (lf 130307766132963) (lf 8265042148516679974936) (lf 120952453726222)) (node (lf 1126004372998078618) (lf 9372026984762365821102) (lf 1153057303689166860) (lf 120958090969136)) (node (lf 6241755205) (lf 113643749955258445950943288) (lf 8191020978444014092300) (lf 6241755205)))) (node (node (node (lf 13490266265) (lf 15973728463) (lf 1153060609606975708) (lf 738667310071709708)) (node (lf 121506572230797) (lf 9298167940976811344028) (lf 3162443) (lf 10737680398)) (node (lf 97318390243469) (lf 108807456308923179341512744) (lf 8412670156396781273134) (lf 990873288056537108)) (node (lf 141300197630113) (lf 132507192107185) (lf 98417028759584) (lf 14764703814))) (node (node (lf 3288457229) (lf 134155184283796) (lf 9408965512754617893054) (lf 9395798028)) (node (lf 122058542669978) (lf 70925010329693) (lf 3162463) (lf 1071946878649925646)) (node (lf 1080969475564880040) (lf 68727060930667) (lf 8412724220483030745172) (lf 8117360113933724549152)) (node (lf 44535120453701) (lf 2007219) (lf 15839158380) (lf 120952453644356))) (node (node (lf 116558702772373) (lf 8120967241) (lf 3195149) (lf 76971183226892)) (node (lf 99517413531813) (lf 141302345490593) (lf 3252619) (lf 4698177550)) (node (lf 12953526453) (lf 1957999) (lf 12013633548) (lf 96768029491236)) (node (lf 1695949) (lf 16980549861) (lf 999876089398542348) (lf 1071984262045827142))) (node (node (lf 102265185861787) (lf 14967070875) (lf 3440955) (lf 9445732841830971326476)) (node (lf 15772016813) (lf 134706081079461) (lf 9150593950447406153752) (lf 999920069864292366)) (node (lf 4228243487) (lf 62129856946281) (lf 98418102239246) (lf 140749300564016)) (node (lf 6241755149) (lf 1153058410315186360) (lf 6051225687487578062860) (lf 6241755149))))) (node (node (node (node (lf 548869) (lf 129757137707148) (lf 17114816747) (lf 6051252709085342334988)) (node (lf 1286173) (lf 68725987057693) (lf 3178821) (lf 720657306387382286)) (node (lf 15704998062) (lf 1099008067021611172) (lf 7822320292945868685340) (lf 1153049056546455566)) (node (lf 17114325179) (lf 70926084202577) (lf 16576462862) (lf 96762392526896))) (node (node (lf 1155085) (lf 14430150867) (lf 70927023726687) (lf 8781388846397831544844)) (node (lf 990879889489084564) (lf 105784551419033653416149022) (lf 3178833) (lf 1062937480237678606)) (node (lf 61026184060943) (lf 9150634525732254580904) (lf 9150593972437638709312) (lf 96767358402586)) (node (lf 680003) (lf 132507057856689) (lf 98418102419504) (lf 15838576720))) (node (node (lf 3288604685) (lf 16510599383) (lf 70926889525313) (lf 127552744914956)) (node (lf 123705863938201) (lf 6510321745) (lf 3178861) (lf 1062946276330831886)) (node (lf 1482805) (lf 110016824881924623630630956) (lf 9150593984532266614870) (lf 120957017227296)) (node (lf 7047028807) (lf 2056419) (lf 129754385449040) (lf 120952453726276))) (node (node (lf 10805780629) (lf 12691900407449651839000) (lf 3162383) (lf 1152998479011299340)) (node (lf 1384489) (lf 15772459235) (lf 3416479) (lf 129749620391950)) (node (lf 16711688377) (lf 110621361578709332567834702) (lf 135799081844748) (lf 127554355527716)) (node (lf 1925339) (lf 1040503) (lf 5682263784414951669772) (lf 9445777921807710224476)))) (node (node (node (lf 1409392645) (lf 5436465167) (lf 2072701) (lf 8117288045344570212364)) (node (lf 18143888187405) (lf 105181121531399715726917660) (lf 3293509) (lf 81369229328398)) (node (lf 59926403915789) (lf 1108016365787996386) (lf 8412670147600688250910) (lf 9932668948)) (node (lf 1581121) (lf 62129722695729) (lf 127555362160654) (lf 14764703812))) (node (node (lf 11544002701) (lf 6241820693) (lf 141304358887647) (lf 792710504929165324)) (node (lf 18144022454287) (lf 9371954918371161194654) (lf 3162451) (lf 90164517175310)) (node (lf 130854635831471) (lf 7315742819) (lf 9150539933640156676168) (lf 129752707727386)) (node (lf 97926681079912863791333380) (lf 1153054011731804336) (lf 1044933531652653104) (lf 127558113624156))) (node (node (lf 1812111379) (lf 6510272585) (lf 9482770506746634698944) (lf 76970512121868)) (node (lf 8265006124671624773784) (lf 53332555735073) (lf 3162479) (lf 655374)) (node (lf 1098979476296319124) (lf 110016824881924623227781164) (lf 9298276029010826690656) (lf 130852622024736)) (node (lf 7047094345) (lf 1728691) (lf 738667307118739468) (lf 1071984262045827140))) (node (node (lf 50029859676187) (lf 8255152219) (lf 3227925) (lf 1152998479011381260)) (node (lf 12416524453) (lf 59930430971941) (lf 1080969471201927232) (lf 122052099489806)) (node (lf 1531963) (lf 9372026984762366017742) (lf 1044933529236733964) (lf 11811717168)) (node (lf 6241787981) (lf 2023639) (lf 666609715362562060) (lf 6241787981)))) (node (node (node (lf 4630814725) (lf 6375989263) (lf 139105067180253) (lf 90169349013516)) (node (lf 121506840682651) (lf 123709890928845) (lf 3227975) (lf 1062934181702746126)) (node (lf 11611185293) (lf 1908841) (lf 8855464068462118993960) (lf 127553281785876)) (node (lf 141300197744801) (lf 70926084153425) (lf 806241100255068180) (lf 15972810820))) (node (node (lf 3154370575) (lf 134155184283858) (lf 9445881521099734106334) (lf 8560081960708442816524)) (node (lf 122606352326811) (lf 1843297) (lf 3195229) (lf 999889283538255886)) (node (lf 864788446912544936) (lf 1958123) (lf 9150593976835685220424) (lf 96767761055776)) (node (lf 12027736546106405347394) (lf 2056437) (lf 1466448) (lf 129757271130206))) (node (node (lf 83418980840616371656237060) (lf 5839069209) (lf 3318163) (lf 1044912086343778316)) (node (lf 29140078338083) (lf 70925010214945) (lf 3391859) (lf 15838576654)) (node (lf 2023615) (lf 8855504637150434525356) (lf 1112470481216372748) (lf 1044923081460154400)) (node (lf 876623) (lf 16980582645) (lf 76970511679500) (lf 129749620490310))) (node (node (lf 85232590957988797898440714) (lf 14832853203) (lf 3277083) (lf 9445723834631716569100)) (node (lf 15637815465) (lf 130307497681061) (lf 9150485864056349065240) (lf 127550328799246)) (node (lf 4362592287) (lf 9372026984762097385646) (lf 98416222961678) (lf 122057602613296)) (node (lf 7315497029) (lf 141303956185273) (lf 8559955859918876213260) (lf 7315497029)))) (node (node (node (lf 13423149208) (lf 6510223433) (lf 1153060609606910172) (lf 8117306059743079727116)) (node (lf 88521223348365) (lf 9298167940976811278492) (lf 3195211) (lf 87965493886990)) (node (lf 130304007577765) (lf 108807751488355205353373736) (lf 8855392014166615818286) (lf 990873288056553492)) (node (lf 1153027620231053472) (lf 141303419363561) (lf 12013830180) (lf 17180917830))) (node (node (lf 5435940877) (lf 1761367) (lf 2105473) (lf 9395814412)) (node (lf 1318945) (lf 53332690051105) (lf 3211615) (lf 11811553294)) (node (lf 1080969475564863656) (lf 68726792478821) (lf 8855446078252865290324) (lf 8781442900588476366880)) (node (lf 4899528773) (lf 2056439) (lf 15973376110) (lf 127550328717380))) (node (node (lf 116560313385109) (lf 6510157849) (lf 3244301) (lf 990868890010042380)) (node (lf 98967590600869) (lf 141302345474209) (lf 3408249) (lf 5369266190)) (node (lf 12416622761) (lf 62129856929895) (lf 16577036300) (lf 11006410788)) (node (lf 1794253) (lf 16980549845) (lf 1044912086343335948) (lf 1062970465587003472))) (node (node (lf 119857371906203) (lf 14698569883) (lf 3522875) (lf 8707908114877520871436)) (node (lf 12483674284) (lf 1099008067021611234) (lf 8855148809891132719132) (lf 1153042459476590606)) (node (lf 12953575599) (lf 70926084202605) (lf 1466382) (lf 96761721421872)) (node (lf 7315496973) (lf 8389615675) (lf 6493947545257412608012) (lf 7315496973))))) (node (node (node (node (lf 286739) (lf 5436465223) (lf 17114816731) (lf 6493974566855176880140)) (node (lf 15944730714125) (lf 68725718556701) (lf 3195205) (lf 738671705165299726)) (node (lf 1417261) (lf 1892455) (lf 8265042150715703230492) (lf 90169885884436)) (node (lf 12819226783) (lf 62129856716849) (lf 12013142030) (lf 1062946276331094064))) (node (node (lf 3020136461) (lf 1744981) (lf 115457138711704186634747966) (lf 9445471633052583362572)) (node (lf 990879889489084556) (lf 105785658228184424664121374) (lf 3211601) (lf 1071944679626637326)) (node (lf 12819243183) (lf 9150666052579047833768) (lf 9298167925027583557696) (lf 10335322138)) (node (lf 811075) (lf 141303419347121) (lf 98418102501424) (lf 15972810832))) (node (node (lf 5436088333) (lf 6510272597) (lf 70926621089857) (lf 129751768203276)) (node (lf 123708011454621) (lf 8657838173) (lf 3195245) (lf 1071953475719790606)) (node (lf 64324987297813) (lf 110016382146554406048989228) (lf 9150666047623862812768) (lf 122056528871456)) (node (lf 5436416069) (lf 2056403) (lf 135805524607056) (lf 127550328799300))) (node (node (lf 101715631349909) (lf 1794139) (lf 3211535) (lf 990868890010124300)) (node (lf 57727649128485) (lf 15772475619) (lf 3539327) (lf 130849266237454)) (node (lf 12416524441) (lf 110620845065368920025317422) (lf 98415686582284) (lf 990882084149559332)) (node (lf 128657491869900) (lf 2040055) (lf 6051198665889813790732) (lf 9445804943405474496604)))) (node (node (node (lf 2483134469) (lf 6375989319) (lf 68727732019293) (lf 8560009903114404757516)) (node (lf 51129237020685) (lf 105181121517887267174711324) (lf 3342661) (lf 990873288056143886)) (node (lf 11879686309) (lf 135255501365474) (lf 8855392005370522796062) (lf 9932767252)) (node (lf 70922862469153) (lf 70926084186193) (lf 129754385448974) (lf 14898937924))) (node (node (lf 13691486349) (lf 5704818709) (lf 141304358887615) (lf 792710505600253964)) (node (lf 52229017165839) (lf 9371954918371161129118) (lf 3227993) (lf 90164651393038)) (node (lf 1450033) (lf 8255283307) (lf 9298113886230101524552) (lf 140747824168986)) (node (lf 97926681115943859833552900) (lf 1153054011597586608) (lf 1062947930162167856) (lf 129757136912476))) (node (node (lf 1220629) (lf 8120967255) (lf 9482770504547611443392) (lf 76971183210508)) (node (lf 1008911880453079196) (lf 70925010313249) (lf 3211631) (lf 14764703758)) (node (lf 1564857) (lf 139104396091621) (lf 8855473108646722584676) (lf 140748226822176)) (node (lf 1900745) (lf 9224480056518695862450) (lf 792710503452491788) (lf 1153049056546455620))) (node (node (lf 85231410240267290920763402) (lf 6241869851) (lf 3277077) (lf 8191345237617185357836)) (node (lf 15637749925) (lf 57731139018789) (lf 8264843990133075312664) (lf 129749620408334)) (node (lf 1414197357364863026) (lf 9372026984762366017710) (lf 1112516660705427468) (lf 11811733552)) (node (lf 7315529805) (lf 2039929) (lf 666609716033650700) (lf 7315529805)))) (node (node (node (lf 1646745) (lf 7449731087) (lf 141304224653533) (lf 738667309266403340)) (node (lf 86322065875085) (lf 139103322218653) (lf 3260743) (lf 738678302235164686)) (node (lf 15906218149) (lf 66527500755045) (lf 9298239969427482083368) (lf 129752305074196)) (node (lf 106115288670369) (lf 70926083956785) (lf 806241101060374560) (lf 17180917828))) (node (node (lf 9961593105864873598986) (lf 120960574963860) (lf 9445881521099734106302) (lf 8707655913298387664908)) (node (lf 122608365609119) (lf 6510338141) (lf 3244381) (lf 1044925280483049486)) (node (lf 1080961229026328744) (lf 1925347) (lf 9298185943824139583560) (lf 792721499911225376)) (node (lf 12027736550504854511682) (lf 2007267) (lf 974928) (lf 130856782774366))) (node (node (lf 99516339658901) (lf 8120885273) (lf 3547567) (lf 1071933684510654476)) (node (lf 29140078370853) (lf 141302345490653) (lf 3424627) (lf 15972810766)) (node (lf 135252682408114) (lf 9298240007368015970476) (lf 806234502648332300) (lf 1062937480238071840)) (node (lf 876635) (lf 16712114389) (lf 76971182768140) (lf 130849266335814))) (node (node (lf 85232590957989897410068490) (lf 16846135515) (lf 3326235) (lf 8560289126291302236172)) (node (lf 15637881001) (lf 134706081112293) (lf 8265105198911463276568) (lf 129749620490254)) (node (lf 4228341791) (lf 9372022478413690945710) (lf 98417028366350) (lf 129754184122416)) (node (lf 5167947789) (lf 1153058410315284664) (lf 8781316788803793485836) (lf 5167947789)))) (node (node (node (lf 106507) (lf 7583965257) (lf 1139548161054703836) (lf 8191093036038052151308)) (node (lf 121506840682645) (lf 9298154428528259072156) (lf 3244363) (lf 87966299193358)) (node (lf 130304007577741) (lf 132506789388489) (lf 8855464075059188760628) (lf 8781641052375011262484)) (node (lf 1153027619828400288) (lf 132507192074417) (lf 98417297096740) (lf 14764703824))) (node (node (lf 3288604687) (lf 6376054855) (lf 70926889590897) (lf 9395896332)) (node (lf 4362346527) (lf 6510338129) (lf 3277151) (lf 96761587040270)) (node (lf 483379) (lf 68727060930661) (lf 9298185950421209350228) (lf 10737975328)) (node (lf 57729259987013) (lf 2023651) (lf 12013060164) (lf 129749620408388))) (node (node (lf 116560313417877) (lf 8120967193) (lf 3260685) (lf 999876089399001100)) (node (lf 125355869667493) (lf 140752589668572) (lf 3449251) (lf 120952453627918)) (node (lf 12416622745) (lf 69826572574827) (lf 98415686483980) (lf 11006509092)) (node (lf 1925325) (lf 16443547829) (lf 1062926485121253388) (lf 1062971565098647632))) (node (node (lf 981886983952629915) (lf 1810525) (lf 3350935) (lf 8781695091172493295628)) (node (lf 15704899756) (lf 1062977070778040484) (lf 7822176177757792567324) (lf 1044957166320730126)) (node (lf 17114341567) (lf 62129856946257) (lf 2023438) (lf 96762392510512)) (node (lf 15906611405) (lf 8523833403) (lf 693631312992616460) (lf 15906611405))))))
set_option maxRecDepth 524288 in
private def p15305 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x68c0da4071804601c201bc021006d06ce0d181b28053007c014447d890611f223fc4df093511de23f84768913138c24444ad89ca1352250c4d10961127e26d84ae892b136c24a422389c2088a229c4e108a5002e270800a893b138425d43b189b20ec224dc4d70761088e256822283b312840ec4491893e0762244c49d03b1114e24d81d88017114c00543db83ea0f6a21dc3e70fe505961f38164886b0fa421a443987d210ea21bc3e9086d0f0e1f48438829b05040a6430f87d60c3a188c3eb062109061f68240848b0fb4122430d87860c32243c117101511c626884be810f007c043804d102600a2037c06f0f3111be08780fe88cb16d408380df01ba0f7c0a6446382ae019c13bc14900b105ae06e83df0901028613b816a80df1dc4050863f00de1b3222dc23f03b206cc24e84e309250f760ed81e10531092626084d280df01bc16e87710336068c3d281fd0f1600441f88249010a033c06980650e1e021c1178729035602d424287a109c208fc1ee43f1837a1e2a124c78b05ba066c01081a30f4a130c3d183a901ea04ec124812309c2119424884cd036608f411f87a104e611c2037c7710f4a01bc042845b0c7e08041f8445b8f161e940378771037a1e2c008808503461e9422d848509c212440d9823f06320b643d0445b83ea06ac113822f0e1e107e032805a863302142dc85b5047a08fc3d08273055a1ca404384630e1d0ab605a80cf05560ab403f819304322032125c193025604ea037c06f0d7a1b6412580a10ba1092e36681ef0346007c36481bb00220b4411084a709c6116c2438029035a041c08682e90d56051607480de80df0c640a281b9034601bc0f7803d08aa18ec325855b0aba107c11084a7094a138c2708487092206cc11f864305b2092c0d580130bd2027c231c0650196034c05b8449832e055a125c22f049617a404f806509dd01be0a2846f0f1606e401081a309861e8c07a824909c201bc1eec491036501be0d180210f1609242708465047e01bc3d04249802207d422c8485005206b4083810d05d2037c3af406f85b209cc11e878b002207d43d485b5004213342388123006a0f7403781db03be0aac15480b508461fa41248029020e0402124c46108c6130423f84e9091e06ac1138249048e0a6c206844888e3008401b80ab05560ab410c84230f4e1066195836887bb0b64139878b002207d40108123006a01bc40e8299044e0f740d584190912100c283406f824611c40088095013e1ca4387804d045e01bc0d5816d0912141e26d80fd08ba041c01444c3802207d40d182eb035a122424284db09c211742488029108206d20a2c14506331dc401e84550c5105160a2831908df18fc050c20101420fc6088803287b706b411dc23b068d0c660a281a303de070422a863b0c96107c11084a7094a138c2708487092206cc11f864305b2141c04f884b0bd105161ed81fd0042068c01e878b002206f418c87a301ea007403080650e1e08bc0d584890916136c268845d08de00a402a8107021a051406e875e863306f400881fd03460bac1f881ad0912123426d84c108ba130c01483191083041c184842b86261e9a20fc2d10c7d0f6e01e87a8876f03d400e4313866a04a407f415d82ba01620b5c275079d058e16d819501a210c421581571082058c0b5841f076e0f6c189832081ef03dc0ab43d5889a0f54227484f8f1a10443cb484d82861fa225cc4b909a2122a401c3e7100505ce0a181729097004c11781aa90930b1c1464847822a040a121c3ed0485135626a83b0908b0cd41b945d78bae011434f42c985920a2a236c4db08d9210e23884e109090cde19b83ce903b09cc40e422587da0892420c19502ae0fd4228483f8cb600ec374482585b6209241ec433055d20ee03580ed00390f561ea841e906f024c41b802e90730aec146483783ba01f241ac47f08c512d627184b49067045406e483187ba1062082c335020920be13d807c88ab080422a482d87da0fa4159482b83ba076c414c3ed07d20aa2186c3cb061911d62688474904f0e841b94825885a0aba411c2c50bb106560ca81998332055a3acc2c505a61d62410c2c50cdd1fe60ff87f88fd707f400680290fd60d1a265c4c109950ac615881e10559207e0f181e50555015e0a0805702be053240ec2d90539128e25181d89037205425343f787ce0fda263c4e3098d1fce0b587f29033173c02386c2902f09c40588070902b138c243481380e21fb422c4225844a090a408c46308fe123a407c4bb09c21292200c3e9080210d2406c409086d12060a0815b0299115e22b848082df0f240ab414b8282052a09fc13f02dd202e19980fe9013027c06944c989a211ba210c27900f9107621083b508390fe61ee841e860b0f9c1fc42ff85fe0edc182419f845608bc347419d833e053c0ce4455814200ba1fdc09d005d0ee622a84c2824304841018030847713240b4c4db0911028e10080a3005d05960b283fa82cf0f9c0b483fa82c7058c0b380d0846f08dc1dc823a900f0ed41e38234900b046c018480382d60fea1fcc16b07f1200609483708fff07d417583468ffb134425c47fb834207d4178801503591fe619981e68fef019402c4479898211e23fac27b03cd1fce1ea83f68fe3138424847ef89c211923f6c4e108e11fae26584c108c11fa60c2840902e5) (q (ReplayFast.packedGroup 6 0x412043c45908be1ff43d2806f0f3e13040fe810b09be023c055801f0b6a16e400481d7010e1ca409480b50f42135c0c887a9082220e20c8c19b074204ea054c7a5004e01bc05484c103fa042c3cf800d0e1e01940c881a7010a06dc065c2df0195069e0fe84da834b11f4273419183fa042c006870f00ca066c1d080d101920b6c04280910f4200a4394800f01621d7c087850a801b023c00680288217042c25d8770815302a4260417b8122016a0bac27b0905030611881ae815311740b484610996009c037879f0f4a07f400f84bb01820ca4094846f0ebe003c05484bf069a0a1c0d7878a8153007c0fe879f09760304094832f065a075c097845f0ffa02f42d985b7015205d415a828b051a0f4c20887a903360e8428084fd0a0605ec0c8822908ae0ec2063c19b0f5102a600f81fd0f3e12ec0608329025211bc3af800f03ae117c3fe84590fda118423c80a901221ca40ba82b5018e0a34208833d0f520e8416d813b0f4203941f9800701b105d600f81fd09760304194812908de1d7c23084cb034a12fc1a640a9803e07f43cf84bb018204a40eb845f0ffa009438780a9030e05d43d081a5056e0a320d2c5b50b72103420887a903360e84226813b085e135a0c3c2b50fd105d622f87fd04f6120c3d48411109103060978461099620d405e85b30b6e0d1c1a483d10822103c3d4819b0742019c25181a7034a13ac27683b102ea115c0c8406784ce09a424187a0804f01bc3cf87a50f4e019c260832b03fa007c2da85b901820214045808f0e521c3c0598027018613141a38463097e1d7a060c187065607f400f8009098a03041a3802905d2003c3af83fd81d20d9608780de801302ac00480c30e51061e055832b03fa007c22c80c30e52022c00440c3816a13ba004c7ed04de002403840c1865607f42da85b9020e04343af80e901be0ba41a184110f52066c24d81870269019e26087a50f4e01bc3cf85b50b720304061806706ca023c1fe436583fa16d42dc8365005200341fec3fd0e1d0d962da85b9021a1d7c074836507fb0194064819309a50d96086875f020e037c06e83df08ca120403580c880cf0cac0fe801f08c211642658067069210443d482db09dd019e2308249065607f400f85090246049c1b4802708be1ff415a832b0b6a16cc2db85b909ca1c3c03383650e5201f402d8267044e0a2a1b2c45f0ffa1164137850705160a341fe817907a60d92272c2b509ca1e8413487e9845a0a2a284c10708b207f400f80ff01fa07940b6807d0e52022c283c7ed04de01d4004c00908a513be3d0826909d3114c0d0878a89cb0ad416d87a9082213861168290818b09bc026807481871e943d381fd010a031c06280c30936136e01480110f15130e18481b489370cac083810d0ebe03a409a813d003a037c09181b9063e1e643d1830908d306d41b383ab84921262061c085056a1e943d3832b00de1e7c0fe801f08c2116422f84cb0fda1ff4061834908221ea416d87a104d2114c1458009045a0fcc38780910e51030e22c87990f4a04343af8107018e1e9c195806f0f3e07f400f81a308a609bc13487290f42024416d80c307560fc6074813c81831e9c060879886cb1fb41378453034e00240d28075076211f409f40c18f4a01bc3cf80c10196033c032819b0e1e1ea420e808f08220b1c28441b7811620bc39440c183fa16d42dc808501820d94014800d0e1e01940db43658b6a16e4083810d0ebe03a406e80df07be015c0dbc4e301a1030604281a3025e0cac0fe801f017a16cc2db846108b2132c12487f108a609bc136826b04d21ca43d080910e1e030418583090f46030c24d834907a2104414083b10f52115c0cd83a90a4614440ba81908187041c086875f01d6119406f819710760c7c09e40c186ca06dc211823d056101be36684af0d9a1e9403780c105ba1ea41c8877107121e8c16c87a10986030c055837909b211a424a8799047e0fc226cc0f509b10306261806f01821e9426d87a70d9a13040fe85b50b7212ec27084e383261122270c5b50b72034c032806b0e1e055c26fc0ab016e02cc3d0872904e2021a26dc37906fa0e041bd87a90ee21e8c0cd85b50b7203d4069813b030f01ac0c38156898701bc1bc80c10f4a16d42dc84c305ba1ea41c4837d07221e8c3d3877101ea092c26984d580d6055a269c4490191130e36684c10b6a16e406580cf00d6064c0ab44bb820e0c4a033c06702ad01be366803b00dd030625880c088db041c09e40c189861b3404280950e521e940fe809f0e1e003425d84d1005211643f6804d07e61e8413982d90ee2117423687ef06f216d42dc84d509a602ac05b80c109ae136609d8123006d135e078815689a7134c15544d5810a1e940fe809f0e1e003425d84d1005211643f8823d0f320fc61f881b289a71e9410c87a706fa1ea40cd80d10f160184117805089a30de4083810d02161d7c3b883130f4e0df41bd87a90f46066c266c0eb0279130e01d86cc89771b3425d84c180761dc225fc2f10f1512ee097806f09631b34257c2130f31126e00f87ea810f0034043448384322092214c21910790fce0118816835706840d541af834206ba0d4c1a1035106b60d081ac87c70f8c1f943e587ca10a2213c3e5084d06de0d181b680ef008c03b4075804601d2039c02300e506c60d181b0836b) (ReplayFast.packedGroup 6 0x11dc3c581a100de128a027c08501260274394870f009a01c201ac26f04d21ca405a87a0801f1b343c587a5001207e4001863f0b6a16e403380cd0ee2003c3878035020e04543af801505e20194064822b035e123426580a903b100d60338003005a18fa007c0030c7e030c03380cd0ee2051c0ee878b0f4a00240fc827f009e004c118807501121ca403f8087001e041c08a80f903ae1d7c17880c1091a122c26587fd01521ea424187a1034e0cec11b8283073a0bfc28680350a350a0e28780350a39069e3d281f9056e0a22054c1f908220e441a6407580121e2c1188013000618fc0618067028e07743d281f9001e075c01681150ebe0bc4060848b0ffa0a2c14784110f52120c0d3400f8f16004c033802103421e9400481f90186000c31f802d0152044408a87710ebe0bc4060848d090a132c007845280cf051c0ef878b0012000c31f87a5010a024c04e802b0e521c3c137806700de03140b6810280df08c400981f908e61fb40b484b301820cf414740678f4a030c004878b028e077c04280030c7e00ac0498729013a1c3c03a8771009a09bc01081dd034207e4037806708a611dc26283f302e21e8424187a880eb004c026826f03f204a423781010ebe05b417880750447210c060400f82e2003a0c3c0c1035e1c3c113841e82ef10443d441478d9a1e2c0d087a5001207e406180030c7e16cc2db802107f600bc018870f010a024c08a801304621ca43af826f009a0bc4060848509161fb422984c90ffa03141f98071065a0cbc0298187051e05dc3d08147082204fc3d4847b085a11fc158823d0445098e088831284871214137845283fb08643fa417183f210441c883488187030c366406f800618fc049809d0e521c3c011801300dd030e3d287a7000618fc06183810ee2042c3d283810ee20df43d4819b001207e4010832b02e2033c3c582b505b606843d082690456114c259828a82e31e9400481f900420cac001863f01260274394870f04de1e2c0d080130462114c24284b301820cfc14740c38f4a1e9c00480210656000c31f8171018602143c5802f03ba07f4114c07d0e5107f60d0808503f216d42dc826f0112114c38784c500ca0d24064841103b306543d440c3818605c43d28009000618fc0ec88370e5107663c581a10f4e07e4010832b04de114c262834705e21d7c0dbc1150059030e3d287a70012030c3b88171000618fc0498729013a1c3c092878b0342013413781f900420cac24484a308a6133c23b84c506d203141f9834907fe05e4208813f034a0f920b8c7a700121e9419580a88217044404340c38f4a0cac00480030c7e02a406180cd822200b2061c0030c7e1e940fc80210656024c394826f0f16068422984c50ffe030c3d140cb85e21d7a061c0030c7e1e940fc8349068e104417887a90ebe066c1d4811b099902a601080030c7e041c3c58087005a027403780130e1d021e042802c80df06843d281f9000618fc049809d0e521c3c137823108a6121425980c106820a3a033c78b0342128c1378729012600b2004c0030c7e11543cf40038962000a002c1e506d9000e36687a503fa01bc3cf800302160024033800506f216d42dc84db01161ca405984c109ae055c0cb807b825204ea004c00300ce021c36640038d9a1e9c0048459000a1e941c0877106fa1ea40cd837b0f46019c1bc806f0f3e16d42dc8003010a022c04787290e1e02d4059806500b601640ab880707f2058421c844a8007000c07a846c80131e94195806700de1e7c0fe801f0012030c045872880cf1e94037879f000a13440fe86cd00ce0034387806509b602140db803b0ee2032c0cd80c880cf1b3405487a500de1e7c00281fd0b6a16e422f87fd00ce075c19d81d9010a022c04781b70e521c3c3d0807b02e2019402d822705120ad415d80cd03321ea20ecc33b03ae07f414682b70f4207643d184c1025203d40c882c70f51076610c832906f20e241c687a90ee210b4094837280cf117c3fe845901521e94037879f03fa007c03384e8834f0adc3d0406783fa099c13780670e521ea40b184110e1e023c16384e082c7024403e40a9800a1e943d383810ee20df43d4819b00de1e7c26881fd0152003438780650192021426d40a988c2132c00287a50f4e0e043b8837d0f52066c1bd87a3065601bc3cf84d106f207f400f816301520d2c17480f5004e1e6409181a68153117424f845907021dc41be87a903360cac1bc81fd003e1e640d180a908a5058e00287a50f4e0e043b8837d0f52066c1bd87a300de0de42da85b90436058c16d82b107aa0f1c12141a788b21fc423082490346114c13382690f420b6c15782ab084608f41b581b3060e06e419140a9881a099c134828105061e8416d82ab08a2034411e83ef00c2098a013c0f50275001600286cc801f019c3d44005895e13043d28027021607f4054808700de1e7c006870f00ca16d42dc8229000707f4006870f0156007c2da85b90052000c002800f0ebe069c39480b30122118a0d3c26f00e211d423581d9006e0ca4091846e810f01bc3d2845908be1ff4043870f098201943cf85b50b72069c114c08501161ca405a80b309ae055c094819703220b7c06941a7815601943f681fd003e16d42dc800903ae04a40d387290166024426b805b0322089c3d48411051d069e094807302da))) (q (ReplayFast.packedGroup 6 0xd0a019c2970065032e0f1881f0552062c21b40ad83ca0a6204dc2d700130864004407d812202d403e408f87ce0c82028c1b301c609440284081882e0b7414e81e506a101e60cd813c8057083401540638442014e24a84a88057081c365401b808e1912005c0470007006c001808500c5001e19a81fc800701e40158467102a006c02982030f4a1e2c0ee81e9000e16d42dc80030e5201f40408183001616d42dc805b00b2089c039875f0292055a039c01505e206ba001c02b08ce12d400d80530f1608043cf81e9000601cc3a140798056119c25a80070036014c3c582010f3e07a40018743012e1ca4039c26f011d00ae003802b0e52006c04b8062805700ac00d80638d9a000c3a1803f028e00b2015c6cd095e000c3a186cd0036014c01582010f3e09bc00380630f16077c0f480370246023c25987ed00e605b4080406380061d0c05687290036025c0018743015602bc03e827b0f4101561988399085a0db2003c7990f1606f4003879880a7032c36640078d9a001c00d878b00a607a40f9802f01361e7a029c2130f161c3c00d80030e86032c0ed81dd03be0804101879f0f4a08c407c848509161fbc3f887fd036a06cc183823d00aa1e9c02980ab006e048c01f83710ee20e843d48411059e0a42029c0030e86014c3d082ab05660ad421681770521015600187430036032c100879f0f161c3c11880f909161ff402987a1042612143f881b3047a06d43f782030f4a077c0ee81db0042001c0d0801f06160cac229826b04da015415580ab006e04943b8811100f200b202ac0030e861e2c387823101f2122c3fe84a10992004c2d985b7056a0a442098411095a1374031826500aa05641f14079815601e401b81230201032e0018743029a0362003c0070d99029617583da800f1c3c394878b0026006c0018743015a00fc3b8814d03d20804101879f014a1e941378007001e032a0afc1f5035503e600980f8823f047c018414d8132006a0a3c1110ee1038e12c82470365036601f877081330444018408f84560b2200dc01b0d9901d60ff835480c3057c0a64053857a014a01ac0990101007e10884c2803718fc00180390e85002e03481568007000c03a800b04060464019400b8d9a007c005878b003601d431f8065062606f43cc401f8f32000c0ff801b0c7e064c005878b03ee004403a8213028e06f424287f1036606d411f83070f42207420b843b003e03d4260401f864e0d3c192401b8d9a064c00583b70ee200ec31f400b8d9a18fc0c9878b03ee00443cc81b900ea000c109803b0ee203d4005806500d6051c38784850916123c11787f1099220d40d981b5060e007c3af80d90f3e08dc047801b0019007e1d282f9023a0c8407183d90299002e0c98799042618fc3c581f7002206e403a80030b6a16e41d282b100161c3c02c805b044e0f840d5814b090a053c0cb87ef09a602ac26c400b8006064c158875f0f32084c31f878b03ee00440d081b9003e01d411781ab090a122c24787f109921ff441a81b301b21e7c047800d00c2002c145804d04ce00d411440d98f3208fc3d0823d0c7e1e2c0fb8011037208bc0d5848f106a122c26484850342007c03a80030b7207fc40e82d904e6105c18c82ad0052036400542b181ea0be408e80de851f08fc1474193839e1e8c31f80750d9a1e2c0c9806503960c4c15884c086271e2c387822f0f3e08dc047850485631e6400181ff05621d7c31f86cd0f1607dc00887a30326072c032870f045e06ac2478835090a1fc403a821300e206cc3d3823f09761e84014881d05b2105c18c42b18c7e1b340c98003098201ac032811d01d20a0a0c9c63f0d9a13040e78075003a03a40c982b1057701641f0805a83271c3c0e7801d01d21d7c078863f0f1607dc00887a300ea16d42dc81570f32064c03880c90f4e12ec26f42b1803a03c40a58058854b0b7414e428f84220c240d8428d80b2016c063c3e10295018603a82b5058e031c069401b80c2006c02a80d709fd0a1e08983128507037406f82fb0299088e1d3841706ad07e624a84b683b308fc0d941a782260d52038c21100e10656199811301fd061e20a83ce80eb000c03a81858406046401840f983e603e20b9c11301ea0e9409b40758f321b3431f80750981051e032870f037a02a611781aa80eb000c089842b0006044c109863f0f1607dc00880a900ea1d7a098c2ef035903e611881aa81870474061407581d201d206cc04d0e5103560c284090871030e1cd80e90496112409e405384d20a2a005c05301aa002a054c217000616d42dc80710f460e9407a808789c604f2038c2ef037e01c203bc7f1090901d606f80dd05d20be417d87a300ae00740dc879900e306b418484850fe206d2037c18102e5019e1528471092d013e0cd8139027a049c26b40078446001a007c11b0059000e36684af0005002621682a88007000c3664007809a0224038400380121e940fc80030c7e013c3c5802d022a1d7c00a82f1030e000c31f804f0f161e9400780ab001200d401681150ebe0bc400a81110ee2041c0d081f9004216d42dc848d090a132c23c87ef0fda127422980a9006e0cac3d4813102461e9c06c8007020a05b40c180770e5202d43d081570f32065403580d3056a08fc152404f801e002401a87a503f2008405580030c7e021404e804f0e1e) (q (ReplayFast.packedGroup 6 0x3d403283b702be0c7c1b2415f80ca01ac00881f70492027c02d822702be05a4254800306a600ac136c2d1071e0882124c06500d600440fb826d0916123c3fe88350052021402d822706a60924367426d80ca03d400881f7035a0cfc1748141011e138c1ff400d8d12003436742498116104416382890d2609a40e5c07d0da104e60b484a9032d01ae0358349026b071c0e581bd0fa502961f383e9089d01ae1b880a500d6033e08686aa80d7004419c80a506920c9403583a106f208ec19586d6814b0dc403580a5020e000c1a480e9033604d436983a106f20044189848d0492048c36b832b04160d9c18486ca814b01ac1d083790692004405286f50df20bac1c840a587420de40cd801103ee033c18982eb014a123c0b483d103aa0ca441a84a90b22164c0148221021e03fc0938085056a135406940cf86921b4a035c371060a0d240cd8339002207dc19281ad091a05a426583b9095201ac083810d027a04e435886b701ca04a435d8389056a0d0a035c305000600440fb833906920c940d6848f106a00a4042816909521234265819b0da60e2c05282cf03aa103411082b5050a034c067844d00d609b40c583f8860b066c1ff426d860a09b21a1c32b06f60c741a183ef081a1142182c30508a10d26001803d038e103c1a482f103360ea407a813d020e00441e886d6869303ac35780eb03360ea407a813d020e009c09181f7040e103c35d837f06da1acc16e837f038e100c34382a1091a132c124834908321034211844c86db081c0e381f7058a0da41b6440f83360ea407a807a86930cac1bf83488813071c0de86e88807019440443ff821e0fc21a6c12b085e0d32075c3a9033603aa1a7c307069d03ae075810f02790fe62c4858b02ad0fde1ce881b07110f461bf8390867f0f4419f43f3813e09b20dfc1bf0fc10f960a0805c837f06fc3eb43e382b6055a052c38b014902a600980a887c30b641398428876b0dfc1da43db813a06da1ecc0f909720226137823101120a2a1ebc37f0ef10cf640d822881ef03dc26a801c86370c2418d400184560b140f581a10552129c40a833d0452000414041478412051a1eac4a905510f4e1b480f882ff05fc1e14097812e00b21e8c22700b9008e01183d08703045406f433d83ae205425a81a9067a0a2213bc023070101a60348276869708041a543d184de0a5a1e3c3690ff50b5e21682d7089d0ed6178839087630054178810904750e7600a813081c305041dd83cb05fa03821ccc81b0ff50e46195823a82930524154438d844e06a20a4c4a7102a0a82076c0ed02920372053c669037e196a01ac2790069020e04180a6832f082c1c282d1044103ce0cb80f30279003607c88110019069e19981a686eb076c1ba438984160e0c1104381841209c4229406f820601bc07f437d87da055a047c3eb011d0abe0b9813d024e1122150c22f0541058e0488162852f07bc14b408183fe0202071c20b01c501c600a807084270b6c15741d984260762060c01301810d5608b835483eb084c0da407383ea01ca006c1fb001905d605a8174818b0224062423b83ea08ec0d6434186660d021bac1e306ad0dc601e800286df03bc00e436d845606f419f436b87be0bf20bdc06502f50da640d822086b3135426b801c86ab03bc17c80de86a71ea40d2c1a50c9600f436c41a5834a1d3c36c80410f5106960d284550f66000c16281ed06a61cbc1378355010a027438c822d051612dc0b480f90f2d0d563d481c10f390d4e36c81a501261d3c020800286a306ec3fd4075866601d2080c335020106960d286d8869f0cd41cf880084f7068c134820f08a501f613d807c834b000c021802d02221dea052c1a1014905e60e1801e827f05e41ff813f034a109a1a6c37503c60dba0c4c20f03b105de094817682c306241e1414b82c20f640a5430587ae0c12157c431016e0aba0b3c80302ce00721a5c11500610a060f68280868b07b4162822084fb077c081416382c609f421082bb046a016a1a0c11702050cfe0fb801103550cbe0d584b905110cb60b481a88367084c0d94325864a1ab435b82eb0d710c9619282ef05e21c0a192c6e505da1b8a191c393071e1dea14cc2990c590b3e1a281d106990b2616482ce8633010c2e8431383ea0bac0e481ac861700f436a42f3807a1af2167c5a70af600f42ac42c9859200ec02485868593159c0218550857b193c02185d284c3010c001425f80760124366425d85e6028212dc5c9008617ba12bc2570c6e177c021866a84af095c3c3803d0d89095e024803b0ded095631082f10cf9094e021863484a3094433481eb0ca909460fb81f10f8d0936126825304a213cc12784f484a3095c128853484a7093429884f104be14ca126c24d04a613dc12d84f884a7098412e8544849b0934129825509f500de1098036856700ec36e42ad8da20aae02187748553082415f82208543004c114429b87d60fa41b64299847e18ca14bc32b0416114a148c42d104d0a061348209091109b614d81dd054109ae21282a684cf080404c4265812a108212cc3330205091e0d584b9051508a60f581aa835f073c00e411f8406047a0c9c3c3086a053c1da83f683070d4c0ef835882ef0cd423741598412088440782a2829b09cc10c81e6828f0ae411041258806040a071c2cb070a088206cc2210502) (ReplayFast.packedGroup 6 0xfde1a18013002a17a430a83ef81d206ba1f5c00306860f8630480410ba10f663c483430c790f5e0e181c90f110eae3c883430c890c2e08a884703be00c2156c405086902b60ef80ac8557076403b87fa854306f40ec429187260f5a11ac1ff046905260e38148811307cc044428f83e60f620a3c1ed028d09c60f5828e83f707c40fd40b7816e0f8211ec1c7054103060f980c0843b040c2cd41e981461712004c00300121e4a080c0b104e20afc0334009838e1b540f5830b0c8e04043a5800908aa1c5c3d78043058a1ddc1ec872d02db024c066410180821b52004c0090eee023c32380db813a0332004c0430da90016183823d085a002410c8004818b007414680db00b101ce10c829080d7000c0358643007a1b42035c6d100060aac0888021000601cc1058041006200b43a3878f03d208041018085012602740d087ab0f6a1cac389802304620cac137806b09660874145407380e61edc0018177055901ce3db80030ec60eac3da878f0da2010c02087750e8e11543d583eb00e612143f68111019a04a40808093013a05b439580c50e250fae22a822b0f550eae001811f05590d9e04e800e831f063c1a942ef88220d4a152c01f07560dec184832b04220d9a135c26f056e02c4033422f845e08ac2f8425584aa0bac1778622805f080c017426580a6076211ac4170549085605a826480cf085411f8067036501a611b806904d608d40ab426b876609aa11ac3cd077608d21f4c22f045a1e320a4c1eb02910f8e1c783528793043c19b43bf8146040c01a83be8147028c1f1803d0792163a1f1c0a30ab50f2612c82c881470f242dd405f8146027402f43cf8abe0efe01e858080bf0eec1e68141046a017a0a9c33103fe0532017c093005d040e1df804b008615da07ec153028603f4081833502590f2619981430232040a1dfc3bf008216621dfc3bf07960f241dd83cd028615dc0238551023e0f742c78579079e16040dd83e3020e0f9e13e803087c70a74131859087bb046c19b42c782860b1a1eac1c7038216fa1e0c11d066d09660a1811304b10cde0748336877f15ec020859683f707ec0fb87c4871b0ba41c642f7894e20541f1425d85ee09720c4c1f703110d760f68281094e051a071c1ed01c50a3e0f781ed0f91088e0d8835d0551069e1d381a6838b070c1c183bf038a0a3a0f1c1e303b6088a1dfc49507a90c6e0e1831a876b08fc2a1439185c6152a1b8c1bb03921f6a190c2d307ed0a7600a83b48467206c1ce41e18376158a053c0a70376072433041cb8c3606ec30c418983d607cc333416f8416082433c416b872a090a0a5c19b05ba034a092c3bd02dd02ee0f081db07ba20c414e408d8466016a014c3f1001b03a40b583fc80170dc43698371011e002c01483e901ea07dc34480a902d212a400683a5031100a607a808f074a002c0fb801103fe0f0417481ad091e05a441a84a9029604940468029020e0ccc1828357082e02ea0a5c08f0afa15fc0a54189820e04f4182819b0175052e1d281730226049c0798156824b1a340238684811b023434d408f86e20efa02ec03d00b9022e092806e80bb00e43aa400b86e20e44005805d0da5021e089835680bb0fa41f381f7002201741748087035901761f381f70022021c0d5822704560174379408783ee0044242848f0fe220d401486cf0d96022c0c481cb0d25017607a83a5011e01941f381f70022107c02e83e5010a021c014811d08b211740a587f102d20c840d5830704561bac10381b487cf0f9c1f4c33f00050f9e15883a500ca027c146811301e50f8e1b681ac879f160c2c283ce87a307fc0d343c183fe0e940d3439180160efc1a181f700220f4401c83910356121401e87f10b8a171c3ab87d500ca027c0ec84e307810f461a181f700220f440d58485091e00f401c87f1106a1d5c3ee80290faa022c0ec873100fa1f7a1e8c343045600f43ee43c181a60b643ef4391844e03ec1a18390877f0d0c36a4391807a1d5a1b6c2e9034d002e1b8800a835f01940d7400b80161b4c083834301ea1a6c2bf86d50afa0e94043426b878208d210bc21704e202c41354349821e03a419b83fd01ba03b41ef82fd077e0b9407f812702ad0d1e01e86a6867f011c19f43438006011c01a833f807a1a6a193c3eb07ce0c9a19bc14101b90ca619a8800860b0e7c0948136859f05041f142c78252041215dc12910890a560cd83a9004d0a160cb881b0151090e1608220819f071c0014035806a000a030c3df00c100d60e3803480d7090c07c403586e2033c01a806b002207dc36982eb035a05a4254835302ee1b5c0cb8002819f0dc4067424984d20a220f3c2f105d61d92067c003002207dc19c8035064a06b40b484a9091a132c03581e7019e057c0d2c2d10349079e1c5838f0e09057e1a381d50441053e0eb828882770c7c1db403586e200d207dc09f083d032603283b68177000c1a981970dad00d601a806b03ee1a24001835301520b441c7802b06d100d601a8107021a1aac03283b7028a0c7c2bf857d00f7138c1f8403580ca057c124807b073e027c02c814100b608cc15d828d02a2053c0ad80d301920b6414982950176086c01a81e708160cda03dc06501ea027c02c805b051a056c079813b01a601ec07d82d905260a5410d81e6849301ac00183530d9e1b2c1c7836c82bf)))) (q (q (ReplayFast.packedGroup 6 0x37205cc155017220b2123c25d0ff1063e0c780668263072409841e18022040a0efc107060903f60f7826c819b033407e410384560cf41a240ff8646181c02185ca81b3050430340cd8e820af408181e10222033404c81df01b203a40bb83fd00ae11bc0dc812301da003409e831f0e9a0a943a440ed8132077c0888097048e03b206cc1e10e7e0af404c820103b61a6c0dd81ef041a00843a2825906a20bc4246848502d2132c3f884a901b207d43a68307065203fc1bc835304fa08820f0c1e1057903fe1d0832881db0454185803101da077c07f818102ad0a3e0e08100851706ec147423184620a2a123c3bd00dd011611582c5048d001e02280071099026e139809a808b086415d403b838e088201cc039008a012401d869e808b00e41918738807300e402380450d850bd60d1826908b50bae01e86c085cf010439e403f807e00ec30542d58c5e00e439c41e58d7e06ec36140cb83ca032a073c0e709c50ab60f682ac84cb071c13241f7802207da0afc1ef02bd091e0f98246850b0e0c18d400d821e0032132c1eb050906fe1b881be8003071c00040c38782030a129c0b10e4109463df84110f75065e02185e2821b099415440a18eca0434322408d85b2100a02ec2f90ade19542b682f505f60ba41288669038e1774106808d0ce208ac16281a902d212a4110805d00860de431a811d00f502360e3856f0ada0284020860f013e08d4340808d02d212a40cb867f04a615bc2b680c2811b027c2b781a9044e019404642438412090a0b5c20902d50b260f9832e858f0b142944171861e0c44173843304320dca0a7c4c7096a07bc1658411029e05c2108c21108d10ade196849082cb0594126429f8a8e15242208522830f08d41d1825d010102361f280a103fe02340c3829e855b0734162838885130c540e740d983d6068419580d884b3000c3ae81c704ce1d8416282590e66033404e809305121c1a12cc25900050a26147872284fb0b54165874484b30104355405781d2051400e80dd07be015a11cc0f50447044418240f7873e03d412580f6843b1074177853e83d3044c09e41e38226078c3fc41e1823e00220ebc1db06ed05d640c86988287010c35240d984160dfc06c82968283012403340fd8522000a070c2ad08020d5a019c333023200cc1ab40d783ae074415b822b0511014e11f81d703a207540e082bf01ae11c4151835f06c60aa402981b081af070411f81d103aa125c2558222805f083410585e0803316840a18019022208e200cc5a104b216c40f48019006a00ba00cc0e10b420f2412c856d01ea07840f4856706fe16c400c83cb07760504181855705e205d428f80d70a2903860f085a104b207a42d8835b00320f2c1dd831506f60bac0708301061a153c184821d0ac607a401a80fc843b161c1df855083c3168416385bc81c316841e080e901c103f601c821c805f040c10e80390b0d00660178019020e03f2017c259003200bc0838143047100be00c802f03c207a211cc27d013107862ad810d0b3900be00c8107066d006600c802f03c2159c088801903c2159c0a183e683c300642c3802f04b207a40178039043a00d42e04175814604fe0e3829c803304fc00c80a3020600bc0ba83cf006a078414e4175827e00bc0ba83c90b3d05d60518103005e00d42ad413f805e028c00c83dd07aa16c414e859c803300642de40e782821fda017c3e100cd006600c82c70591006600c83390146000a00cc1e9027e00bc0ba8003008611541e583bb079a160c2c6858903860bf402f85810aea08e417582310a560064070851301ce15e20bac103043a00fc2c3413f858e04fc01783ae827f00bc1d085a50b4e040c22a857b004216a408185ad038616bc21e835b07960eec1e681430b46017c17e823905d616540ba82310b561484216813f0a8100be1cf83d7005e0f86130857c87b3070411043d7873e0b221d5c0410b9d0d0e37380390ea10cfe05386548647011c024803d0d310c5e18b87ce857b000c033804b05790c7615f8758859f1cec3a980430d410af6033800300861a6a101c04300cd05f60be82ce80bb0af402e820285e7177400586e2857b1a8c02e860e85671784020861085230cfc1f0401b8006006c3a4427b80120f8c001426f909e0022135c03d0d39080e020866882bb18c402185d88113022415e804905650226315877f007a1afa033c02f0c520bcc001402f8eda1af4010831d0e6a11543b98003011201ac15c8269038e00bc004876f00ce05d413580ab0e161c940328162818b00740ae80c482eb09a415c81f3046203e4242848b02d209ec3fe84a905120cec0a3402f863a1cd422a8773005e080c39283fb051e1c2a044c003038e061418e873508aa1dcc001820d0686129c004826f0e160b1407c848b0ffa07cc18e873501120884392829102ea0c8a137c009063a1cd422a8773000608341a184a7004207cc0d0807d0e4a09bc1d584850916114c3fe822b058a0a2419d822087570c7439a809d00121fec0db875a86870c7439a881501f21c2c1fd809d040600b400488150ff604543ad431d8006010435e41f783ee06b20c8c003032218ec127c03d0d91064600183ab07ae0e2c1ec820703de0bac1f583f7062605a42548221090a1fc424683b90686174400f81b30c9204a412781910349093e072824f0639) (q (ReplayFast.packedGroup 6 0x15c40c38682822f045c0444137847e07040298160822f04e40018137027202fc001805502de071c0b5838702ba07f408b4131802a040c0ae407f80ce022409c8003017e01540b7813100fe04dc0e381eb057e05d42538815047a096c040c41705ba027c1f9838d010105d6110838702d501fe09c8003026e02fc09c800300aa071c0f5816b070e0aa4253881500fe0e740ae811783d60e1c15484a7102a12d411582490352103417480430306045c2e6416b808617820b0c1a304d20d741408493097a06c41b082a282870ae41c4413984be019a098c1970cd9038602086be81af038406b412d839a08c2062c09d00ca031401640bf817e019a08ac0430d3902fe0988003017e04b408a413184c2000c09880bf0096115434d4131800603fc1308003017e01ac1a9839305ba012415f85d5048a0ed2096c45504ad04560258142817f002400180430d92000c08a80bf00960b3a05fc115025a000c03580bf0726010c0db809d02921a3a096c11500060e4c035820900861acc15f81c702330e6401d4115800601ac1c9800081c30cec17a40d78042083c0de82a105ea07e406b40bf8112000c1c9806b009202fa06ac1bd055502fe000815c815f07040e6866080ff010c2ee4033822a1462014c2c906760ada005c06b0016000a008c0430d4d002e00580270405002e013800b002201fc057802900660b0421e82e3017d00ce02a873d023207fc21e80e1006500a621e80550c72181c2128028815f047c057403385821094019854a815f01fc008800b004e02ba014c2e3058210f401440af822610f41608055056610940ff80ae8023002c013843d00aa0b8403f8010817f06740c785228053152c01483c3031602fc2884011858210f4008842502590046008808280ff009c0058055070a01fc041c2e70d8d01fe1c28011823e0aca005c07f004e002c0988083008e009407f8011084a07fc0f882c1087a00f406a811d03021a5a06ac055015f03841c84083804e011c135400b804a009c07f800b070a009c02a834280ff0b04013843d00aa0b8409c8425070a152c1e180d5086a0b041c284250a96062c2888407004a01fc057817480ff020c03f4139804e04c602a8047068d002e1ca821f001504b6014854b031a10040c9823480bb00540818672804f061401380b28053152c0bf8522804f0614001812d00aa009c014863b00ba04e42b5867902620a9209cc0550c92071c1c2801503d607fc17b8242826303d409c405d8c7600540f5805d0cf204c433b405d802a07ac048867f070a071c1218265094e17d440a805d07a104e604f80e703d100a609680290c2904b6096800280eb044c03a412d825a0c540a0824e825b01540138029049e04b40b0816b027200f437f4139802207c4098c1c9027204c20b5c03d0e01058601e86b4825b00440f8818103e207fc3b281c902d6129c40a836d03ed009e001802900aa04b40b780270cf2194c30f866f070a07f2013c12d031210f40148055058219241c2842503f60a1c30e8015012219c416f854b02fe0584013428783f60154014812d0c920e140b7827d8c2a07f600a810283f718ec096c055007a04b437087010df600441c2820b020504b601e81890052015436b824f002204b43598181828202460e48091026104b600883850412040a014c05500520d042438181025900a615883ef023a00a20c4c1fb031207f4327410d838204320f0c1c703c100ee0f5803a8207071c081413183d604c2137c3a106990406103810084a710f41374033840200ca0b1c63d00161e2209ac163026a1ee211ac29f046a15342238526846b1114221843f0a4902ce0018067008602ca01fc03f01ff03fc191804b075508c60e3878283fb07c416641f3885a0b6c22740c183e603020bac0470d350556020815482c7073409a87bc82ab011c2ea41538082033202ac18500a901160e380448183030425c82308283071c00541378086176a02ac055050e04dc41f8784826f04dc2ea80430c5904de02482ea8203082410686ec816f04dc0aa813c80ab0154001403f807e05d202ac055019a012c0208047050e06142e7405580aa000a048c81b02d5015602a80b702810156048805502420c62048c091016e015409081fd0bfa015409085cf02c60aec08081530c6507f60b180550242024405b86350b9e02240f581ff05760cc404a827903fa08d43198353072a043205bc05502c60fbc05b409180aa048414d825300860242129c0550536019a02ac287030a000c0a085d102c6000c0448141037607ac10380430c2618d400a8131090a05a43f884a9036607d4183825302ba0a6410c827d00aa0d4a13ec2cb072a0882129c1530531058e13e816282eb05d42eb8203809603320b1c1850006080c04840b380921742048c1410ba101a6032817b0122058c0598068840709f40a8c203000500fe01f82d4818713541db40af815e094a02ec2e900ba06b400a876480f70c7c03d40b7823a03a406181510505026e05b819b01360b5c1fa837c853704741cd8331018603a41d983bd053601e420d8374849307b415c824885f30b4433a42cd83d607b432842bb83860cfa152c2650be509f60948172848f027c073808c80eb091c03a40f781ea0c9c07b426d8126003a0a6c3350299097616680cc82fb0ea403c4073866a04a4039415582fa) (ReplayFast.packedGroup 6 0x441028177025201cc20e82ef00620e7c00381048063071c0e7825505fe14da017c01d017a04bc0bb8004803b18ec0978019003a00c407a8037005e00341fe810f01920c7c09e855d09c500be017827d06fe192201bc0bd025e00640088569000a00341fe810f00f60322018c1c7039e005c01b401d862a064200bc0e907fa043c1a480dd00c20072008c011013608040a64011802e022c04d80310106012c0084031869602841008031020e033402580410d821aa40f2829c8143028408a87368143012c070409b802e022c07f403b8392010416985cd046600ea045c01704ce0a42026c0410d9100de0508764802f00cc01b8177002d00de0198017009a026c01b405180a217a201bc10f001a091c1de807d05b2022c11280cb00dd003608783fd001a00dc09d83f0813703ac019404d8066005c10a804981d20ff408780bf078a0b94037403781d20ff4087806101b9005e019812f017a09fc002c019019a00cc026837906fe0e2c1c7821f002e00dc0028239009101de07a824b03360b6c05281f307ea055a024c0730fc9001632885d90cba187433a87fb05b6001201bc219071e0e2c1bf837900661154024803701de026c32c85e30ff612143f8834f03e900de22a803300e604da00bc033002e19cc3f187e701ea042200bc03308aa0b6432b85e10ae2198c33f86250d061fec0cd8295090a048c3f780370156049c068801701850136066801900ee0132002c005090901de03b803304c6190203bc03308aa053c0248143073e026c07b81b9006603d422a863b05e200543fd81690952077c11d81d500db03f41a94049806609cc10c82d91052091c22a835b0eca179c30b85cd073e072c106804901c50136066803300ee013403680db01761eb4072878d038e0a743d84109822205f2072c03301ea041c0be87110f620d4c132878c81770964019406d8066194433986710cba187402f81bb053a03d409c810702f90136019827305b201340328247013e0ef4414814b0175013622a8033009a057407a806d0bd617dc2f6805f038e056a036c45500da0424326813f01c9042603684550382042431d415d88aa195419f80a18cfe028414e415b853a0b44083817d0bf1042622a829d0c9101b601980f508aa041c0be80518c92042431d404d88aa00bc01986250eca179c30b85cd0c32068400981c70042099411e8627090a0a5410a87ef052e048c2fd8037009a01b40284077819a07bc18a8077011a04c40a8c15b0c390236032803305b2091c04f808d039e0fb40a5816480ef0c5417f81ef02a201dc176815d0512073411b83e90a55057638d871f00e21c720adc6510ce601c432e40778ece1dac3b480770e110546066814f88aa0c540a1c191006501de009831300ee05e209cc2c505f104de1c5838f0d0104ce3b2838b0c45045e0f7810c81cb1bc401e8662807f00cc01f40d784160c2403181d10422048c0ca40ad82260e9c0d3807905d20394142403f830a00fa054c02101ad00a6162822b03d6068400a82f10052040a040c417074e0202028c1eb0152121424581690fe2132425480510075022e04f83f3015a022a084c26506a503e60f185e281df198c04d866481c7189404d862681a71a3c13286fc818f19840a1865e80eb0e9403a40bf86ca0dac06e409d857e2082043c379071e02fa031c38302f2070c03140818666021a02cc1ed01c60e2434040338066019a024c23d103603f2021c67b029217e2019c049006602d4001403381660614001804301f202cc019805907b603bc1c08833063e01841b740598166000c019826100b21b2c1bc8207010204ca02cc37900ca027402d80590212031c0ea82070d5e0ec437740c7813a019411381eb018e056c06982b50442129c40a8229002a1aaa084c1b9018903e600180b5000603e4021c0430d9d03e601981090166000c1bc8131046e073c07c82db022d03e609980f900861b2a07cc1bb01f205a4254814700d504ce02186888263073c0624117838e08ac1634109875e01541d640898b9a07f42ec403380ce00cc024c455016500ce019804900a7048405940498066061400180430092014c1cb803300aa022401781310b99025610383d88127083410485da8067019c004800300a60e5c0598455087a024c20e809504a6010c36d81c100650256059845500a610f4049841d00060e5c0218095081200ce29c81cf01de145c09980328127000c02980b30086024a05ac0430d91024e364845504e2010c0498397081202d40ea820707621aba05ac397016a1abc0fe86ea816b0e5c05a86b305a2017a05ac39705960884253822b029d025620886ce81270424355405f83de081c0dd836906a1014e1a980b3030a014c16d80b308aa000c02f8151012608dc35f86e50dbe1a2c1c980b48127014c059815108aa017c11b806700a602cc16d809300be115400186cf012a0b141c986ef0d220a2c34a40058fe207d400281b2812b067c04a40b5845a0256162853c8127024c05a882e80bf0b6c1fd8065013a017c0ed81dd1056034c109819880a702fc0c280528103004c081407f857e04da029c06700fe04e405f80550006045c044806b03d6068419c80a3010219241c381c702920aa42aa85f9094a061c04a85e504ee014c2f6408183d60ce4051809f02ba0e1c0e382a9094e2054040835282bb))) (q (q (ReplayFast.packedGroup 6 0x49c2b98156802f00040198113023e0ce4051856f009e1a02004c009019a0004019811f041a015400e80170032195a00bc0010066047c00e81890042007c04e820d0046071c00a8221094e20540d58227045e05ec00b4021800200cc08f801d0312015401086570c4a19cc33c867f037e08cc0a34021800200cc08f801d031200a405380270042198432e839d1036031a010c01503420004019811f0312083401080710cee19c41ae82b904d2051c00284a7094a17d440a87f1093a06ac0da822706c605ec15380b10c05009e0c4820d0eca186430e80270c3d00a60c4820d0c9a19443298655004f0ae40314023841a0084326865100fe194a00ec0330002015410d801d074a009c00081ff023e0ce40518075010215ca00fc619021a187a00ec01d03d60004019811f00aa007c33c810d0cc5007e00e801f039e00040ff8055043600cc08f87f9010209d40b382410046019404f824d0526016a011c01503d6010c1528091021a198200fc01d000200cc08f80a703d607fc10680550eca186430f8625003e018c24c82c1077202b4313401d8002015410d8033023e0ce405185610c9a194c03a80010066047c02a865703fe195415d801f0932125c1dc84710ff202b413c86590bfe0b0410b40138026006e0c28000802718140fe860c8013033400980088033000402a805d0c49004e009807d002f00cc00083a50666044c0b980f300de049c0924013806600040898033000203d408f805502fa0142006c00100660e9407a83390146044c157400980020154019811f001207ac106800d04fa0544338400f8066000408f80550c910036046800103fe00cc08f805501020142004c0010066047c05780550cae193432a801f093212541dc84a9055a19440ff80ad034a035a002c1eb07a500060048001000a003401c8001011e0012006c03500650016364803d00030004019820300ce0006009800f000204bc00c80ed00190006002800f0026005c03586c90002033400e80f500350076365837f0586017c12c400188aa03d4000801b84461b5a000c37f00021b3a00bc00f0026005c0118152802f0014009800f0202006c00b806b02a6008422a801d04b200ac13480cf005100ae07a82230fb1007606a8258802f006c035815306fe005c00084550f35006e00d801d00820334015838f01ea088c08487d0805703d408b82230f81007600d80f504461f2a00dc06b0f12005e1bf8116802702cc2e88041019a0014007863b00d6024c009801700361764000837f02ee178200dc315038e07bc00d801d0152058a00ec1c70cba076414784930c022054034823d0be1006e0f78001021a197200bc5d1000a18ec04981c70042190413480290c29004e002800f00d6005c00d85530025006e0078017025e006407a801b06f20dfc1c7800d00ca027c0a586830ae6092c231401b83de04342b28012802f003c002863b0126005c2e681c7057e04641bf838f0bc2103c2f14017801e18ec18a81c70c2a03540b14013801a043c1fe80c9013e0c7c07383f0801f00140078013002e00cc15e40178036005c030401b805e07241c5801700d60824133831d0232096200bc06b002e006c22a81e70f5a09a415c801d01b61c5200ec10b0181005e00b801b84da012200bc0db00d611541c58149071600040e4838b04121c2415f8118802702cc00981cf002d004e0078255000a024c0f781c7003a004c04e801b02d212a4110838b02661774338802104d200a200dc7fb035208ac30e4013803a003c12a80050126004c1c586448027071c0f78013005600ec00d402b83de0afc1e386048027071c0f782bf0442129c40a87fb035a06a4009822701f6179a00ec00500d5003e05a800e802304bc0198202801f00140f7800f0022099c080801d0dbe1b8437186db058a0714134823f0716073437381590552108c25287f1036202640948335060e075a00ec789006e07bc086806a802307bc04387810efa043435f400f83de19543268653071604342e94005801e012c0028066801f0014003c03301990016003800f000e00740088005019a013412e8259038e1fec0b484a900821b2c103805f00da0dfc03986d6800b001c01680f5003a001412c80150056040c084827a805b007400380110062015c03b802d010a096403d804500821b4a022c015008901ee00a802d010a1d24022c38b0206074c022407783ce041c12c80cf058a1fec2468169099612a40af838b00c31b4c020874880af1d14026c0410d9d00c617f801d03ce001c0088005026208dc162822b0a760b6c10e4005817a04bc002401d800e0074007c02f004620140ee81db001e046c0188097001900c602b80e90172051418f80b6805f003c08d81cf00ad008e1b3800c803b001c00e802f009a00c4097801903de1e2416281c100460254036837906fe01dc3ca40238f12068c07a84a502da1c9c01182230f2900be09780110dbe0104002401d800e004400e802f009b013439f403787161e42017c1cf018a0b140178037038204d201bc031046e073c17f81ef044212943f8870d045a14ac294803705b61074297806103ea0c92030c2510f8500de295852905b610740b3852f0a5a094c18b4031840e083436d402f825e00641bc837f07160e3c3e685c30f9e0d64095817104dd0076008878c800f0a44017801d0c76) (ReplayFast.packedGroup 4 0x1c0aa80090002047c139800d070a03e2006c0190012000408f80050562173400a800705a6071c1d281ff03d60bdc04a4007800e00040028009023e154c00685ca800b0004004800500aa1b5a013c0530001006605a800900021afc08f85d2800b00140258005025e001a009c033002500160028027008e0062013c02b004d006600c80090b9d009e002801b008e009c0f58019025a001431a83210c2500ae0908000804f00640708004803300140238022800b00040028033030a0362007c00900661a62002c20b0012000408f8021038e0bcc1c1800f000a172c0f086a0800b000408f8009038e0bcc1c1820b004e03a408e81af00320014105800903c2034a013c001023e00240e382f30706082c013802980120222013c1e10d9d001600485c90bb2208c002400f819a000401380e9035e04740e7800f0001009e01381af01e2019404f828c804f0024344800103fe099404083528047000408f80090ba1008600486c8803f000402a80330e7900260208008803b00040908355038e047407481ed04fe00640d78139045e0164253881503520ba406f4019874e01e2004c0090002048406680b301d204741aa81af039e003e41d82828013010401e8009019a003c00bc383070a0de40008033023e0ce40518113002e03d40b980f300f2)) (q (ReplayFast.packedGroup 2 0x60038009000201542f0811f0d8d001e0038025004202cc002c005062a0502003c0230036001c05e80fe800f001c00c820b0016003c1c380270025002e003801904160024000811f0b96176400e80170051001e003800d000207fc08f8009000a0e9400580810bc5001e003800d807e0002003c001023e) (ReplayFast.packedGroup 0 0xc0088021000e00040028047003d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15305 : (runProg 6 (evenMask 217) (s15305,get4 s15305 0) p15305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h44 h66 h67 h68 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15305 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u101 Z1940 101),(R u121 Z3132 121),Z6926⟩,⟨(R (R Z669 u69 69) u73 73),Z2332,Z3619,Z7033⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z2591 u98 98),Z5111,(R Z7165 u71 71)⟩,⟨(R u91 Z1590 91),Z2863,(R (R Z6130 u71 71) u98 98),(R Z7647 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2032,(R Z3210 u94 94),Z6955⟩,⟨Z712,Z2381,Z3666,(R Z7076 u71 71)⟩,⟨Z1140,Z2695,Z5674,(R (R Z7296 u30 30) u94 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2894,(R (R Z6450 u30 30) u94 94),(R (R (R Z7707 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z362 8),(R (R Z2217 u99 99) u108 108),Z3277,(R (R Z6986 u30 30) u94 94)⟩,⟨Z806,Z2443,Z3756,(R (R Z7109 u71 71) u99 99)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2771,Z5806,(R (R (R Z7435 u30 30) u94 94) u99 99)⟩,⟨(R u44 Z1823 44),(R u121 Z2937 121),(R (R Z6538 u98 98) u104 104),(R (R Z7739 u98 98) u99 99)⟩⟩,⟨⟨Z565,(R u44 Z2243 44),Z3378,(R Z7005 u99 99)⟩,⟨(R (R Z933 u66 66) u81 81),(R Z2485 u104 104),Z3866,(R (R Z7132 u71 71) u98 98)⟩,⟨(R u91 Z1424 91),Z2811,(R Z6064 u98 98),(R (R Z7516 u30 30) u94 94)⟩,⟨(R u101 Z1895 101),(R u121 Z2982 121),(R Z6899 u71 71),(R Z7813 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 Z1960 37),(R u121 Z3144 121),(R (R Z6935 u30 30) u94 94)⟩,⟨Z678,Z2350,Z3635,(R (R (R Z7042 u30 30) u71 71) u94 94)⟩,⟨Z1108,Z2600,Z5176,Z7209⟩,⟨(R u91 Z1597 91),Z2870,(R Z6146 u71 71),(R (R (R (R Z7688 u30 30) u94 94) u98 98) u99 99)⟩⟩,⟨⟨Z272,(R u44 Z2118 44),Z3234,(R (R Z6971 u30 30) u94 94)⟩,⟨(R Z722 u94 94),Z2429,Z3691,(R Z7083 u71 71)⟩,⟨(R u85 Z1178 85),Z2700,Z5754,(R (R (R Z7345 u30 30) u94 94) u104 104)⟩,⟨Z1733,Z2903,Z6470,(R (R (R Z7711 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z369 8),(R u44 Z2226 44),Z3285,(R (R Z6990 u30 30) u94 94)⟩,⟨(R Z824 u72 72),(R u44 Z2448 44),Z3813,(R (R (R (R Z7118 u30 30) u71 71) u94 94) u98 98)⟩,⟨Z1347,Z2777,Z5848,(R (R Z7440 u30 30) u94 94)⟩,⟨Z1830,(R u121 Z2941 121),(R Z6884 u71 71),(R Z7756 u98 98)⟩⟩,⟨⟨(R u68 Z605 68),(R u37 Z2278 37),Z3385,(R Z7012 u104 104)⟩,⟨(R u68 Z1027 68),Z2541,Z3891,(R (R (R Z7137 u71 71) u99 99) u104 104)⟩,⟨(R u91 Z1429 91),Z2830,Z6080,(R Z7533 u99 99)⟩,⟨Z1905,(R u121 (R u91 Z3038 91) 121),(R (R Z6906 u30 30) u94 94),Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z1970 37),Z3172,Z6944⟩,⟨Z698,Z2355,Z3642,(R Z7050 u71 71)⟩,⟨(R u85 Z1124 85),(R (R Z2645 u83 83) u99 99),Z5294,(R (R Z7242 u30 30) u94 94)⟩,⟨(R Z1630 u30 30),Z2874,(R Z6162 u71 71),(R (R (R Z7693 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z2135,Z3247,Z6976⟩,⟨Z739,Z2433,Z3729,(R (R Z7087 u71 71) u104 104)⟩,⟨(R u8 Z1207 8),(R u101 Z2729 101),Z5761,(R Z7374 u104 104)⟩,⟨Z1786,(R u57 Z2929 57),(R (R (R Z6494 u30 30) u94 94) u98 98),(R (R Z7721 u30 30) u94 94)⟩⟩,⟨⟨Z481,(R u44 Z2230 44),Z3316,(R Z6995 u98 98)⟩,⟨(R Z828 u72 72),(R u44 Z2452 44),Z3823,(R (R (R Z7123 u30 30) u71 71) u94 94)⟩,⟨(R u91 Z1382 91),Z2800,(R Z6030 u71 71),(R Z7451 u98 98)⟩,⟨(R u37 Z1876 37),(R u57 Z2951 57),(R (R (R Z6890 u30 30) u71 71) u94 94),(R Z7768 u98 98)⟩⟩,⟨⟨Z640,(R u37 Z2291 37),Z3441,Z7023⟩,⟨(R u68 Z1032 68),Z2560,Z5013,(R (R Z7143 u71 71) u99 99)⟩,⟨(R u85 Z1487 85),Z2855,Z6096,(R (R (R Z7635 u30 30) u94 94) u104 104)⟩,⟨(R u37 Z1909 37),(R u44 Z3069 44),Z6911,(R u37 Z1909 37)⟩⟩⟩,⟨⟨⟨(R u68 (R u67 Z177 67) 68),(R u101 Z1998 101),(R Z3206 u94 94),(R Z6950 u99 99)⟩,⟨Z704,Z2377,Z3649,(R Z7070 u71 71)⟩,⟨(R u85 Z1131 85),Z2668,Z5504,(R (R Z7247 u30 30) u94 94)⟩,⟨Z1651,Z2887,(R (R Z6306 u30 30) u94 94),(R (R (R (R Z7697 u30 30) u94 94) u99 99) u104 104)⟩⟩,⟨⟨(R u8 Z355 8),(R Z2168 u98 98),Z3262,Z6980⟩,⟨(R (R Z771 u71 71) u75 75),Z2437,Z3746,(R Z7092 u71 71)⟩,⟨(R Z1251 u72 72),Z2753,Z5784,(R Z7426 u104 104)⟩,⟨Z1818,(R u121 Z2933 121),(R (R (R Z6504 u30 30) u94 94) u104 104),(R (R (R Z7733 u98 98) u99 99) u104 104)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u44 Z2234 44),Z3372,(R Z7000 u98 98)⟩,⟨Z906,Z2465,Z3841,(R (R (R Z7127 u30 30) u71 71) u94 94)⟩,⟨(R u27 Z1398 27),Z2805,Z6054,Z7474⟩,⟨(R u37 Z1888 37),(R u121 Z2976 121),(R Z6895 u71 71),(R Z7785 u99 99)⟩⟩,⟨⟨Z647,(R u101 Z2311 101),Z3495,Z7029⟩,⟨(R u85 Z1070 85),Z2580,Z5033,(R (R Z7150 u71 71) u104 104)⟩,⟨(R u27 Z1566 27),Z2859,(R Z6114 u71 71),(R (R Z7641 u30 30) u94 94)⟩,⟨(R u37 Z1913 37),(R Z3102 u108 108),Z6916,(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1941 101),(R u121 Z3138 121),Z6928⟩,⟨(R (R Z670 u69 69) u73 73),Z2335,Z3620,Z7036⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z2592 u98 98),Z5144,(R Z7167 u71 71)⟩,⟨(R u91 Z1591 91),Z2865,(R (R Z6134 u71 71) u99 99),(R Z7648 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z2086,Z3211,Z6956⟩,⟨Z715,Z2403,Z3670,(R Z7078 u71 71)⟩,⟨Z1148,Z2696,Z5734,(R (R Z7309 u30 30) u94 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2896,(R Z6454 u98 98),(R (R (R Z7708 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z363 8),(R (R (R Z2220 u75 75) u99 99) u108 108),Z3278,(R (R Z6987 u30 30) u94 94)⟩,⟨Z813,Z2444,Z3799,(R (R Z7110 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2774,Z5819,(R (R (R Z7436 u30 30) u94 94) u104 104)⟩,⟨Z1824,(R u121 Z2938 121),(R Z6556 u98 98),(R (R Z7740 u98 98) u99 99)⟩⟩,⟨⟨(R u44 Z578 44),(R u44 Z2246 44),Z3380,(R Z7007 u99 99)⟩,⟨(R Z935 u66 66),(R (R Z2486 u104 104) u108 108),Z3868,(R (R Z7133 u71 71) u98 98)⟩,⟨(R u91 Z1425 91),Z2817,(R Z6066 u99 99),(R (R Z7517 u30 30) u94 94)⟩,⟨(R u101 Z1896 101),(R u57 (R u27 Z3003 27) 57),(R Z6900 u71 71),Z7838⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u3 3),(R u37 Z1961 37),(R u121 Z3149 121),(R Z6938 u104 104)⟩,⟨Z680,Z2351,Z3637,(R (R Z7043 u71 71) u98 98)⟩,⟨Z1111,Z2606,Z5218,(R (R Z7227 u30 30) u94 94)⟩,⟨(R u91 Z1598 91),Z2871,(R Z6148 u71 71),(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104)⟩⟩,⟨⟨Z293,(R u44 Z2128 44),Z3240,(R Z6972 u98 98)⟩,⟨Z724,Z2430,Z3692,(R (R (R Z7084 u30 30) u71 71) u94 94)⟩,⟨Z1183,(R u37 Z2703 37),Z5755,(R (R Z7348 u30 30) u94 94)⟩,⟨Z1734,(R Z2906 u104 104),Z6474,(R (R Z7718 u30 30) u94 94)⟩⟩,⟨⟨(R u8 Z373 8),(R u44 Z2227 44),Z3312,(R (R Z6991 u30 30) u94 94)⟩,⟨(R Z825 u72 72),Z2449,Z3816,(R (R (R (R Z7119 u30 30) u71 71) u94 94) u99 99)⟩,⟨(R Z1355 u94 94),Z2778,Z5849,(R (R Z7441 u30 30) u94 94)⟩,⟨(R u44 Z1832 44),(R u121 Z2943 121),(R Z6886 u71 71),(R Z7761 u98 98)⟩⟩,⟨⟨(R u68 Z608 68),(R u37 Z2281 37),Z3386,(R Z7013 u104 104)⟩,⟨Z1028,Z2553,Z4239,(R (R Z7139 u71 71) u99 99)⟩,⟨(R u91 Z1430 91),Z2832,Z6084,Z7555⟩,⟨(R u37 Z1906 37),(R u121 (R u91 Z3040 91) 121),(R Z6907 u98 98),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1971 37),Z3175,Z6947⟩,⟨Z699,Z2356,Z3644,(R (R (R Z7057 u30 30) u71 71) u94 94)⟩,⟨(R u85 Z1125 85),(R (R Z2646 u83 83) u99 99),Z5384,(R (R Z7243 u30 30) u94 94)⟩,⟨Z1640,Z2875,(R Z6164 u71 71),(R (R (R Z7694 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z2150,Z3257,Z6977⟩,⟨Z753,Z2434,Z3742,(R Z7089 u71 71)⟩,⟨(R u8 Z1213 8),(R u101 (R u85 Z2736 85) 101),Z5765,(R (R Z7400 u30 30) u94 94)⟩,⟨(R Z1787 u3 3),(R u121 Z2930 121),(R (R (R Z6501 u30 30) u94 94) u104 104),(R (R Z7722 u30 30) u94 94)⟩⟩,⟨⟨Z484,(R u44 Z2231 44),Z3317,(R Z6996 u98 98)⟩,⟨(R Z829 u72 72),(R u44 Z2453 44),Z3824,(R (R (R Z7124 u30 30) u71 71) u94 94)⟩,⟨(R u91 Z1383 91),Z2801,(R Z6032 u71 71),(R Z7462 u104 104)⟩,⟨(R u37 Z1879 37),(R u57 Z2952 57),(R (R Z6891 u71 71) u98 98),(R (R Z7772 u99 99) u104 104)⟩⟩,⟨⟨Z642,(R u101 Z2304 101),Z3445,Z7025⟩,⟨Z1033,Z2568,Z5014,(R (R Z7146 u71 71) u104 104)⟩,⟨(R Z1496 u94 94),Z2856,Z6100,(R (R Z7637 u30 30) u94 94)⟩,⟨(R u37 Z1910 37),Z3074,Z6912,(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z3207 u94 94),(R Z6951 u104 104)⟩,⟨Z706,Z2378,Z3661,(R (R (R Z7071 u30 30) u71 71) u94 94)⟩,⟨Z1133,Z2670,Z5553,(R Z7251 u98 98)⟩,⟨Z1652,Z2889,(R Z6318 u104 104),(R (R (R Z7699 u30 30) u94 94) u99 99)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z2169 u98 98) u108 108),Z3263,(R (R (R Z6982 u30 30) u94 94) u98 98)⟩,⟨(R (R Z776 u71 71) u75 75),Z2438,Z3750,(R Z7093 u71 71)⟩,⟨(R Z1252 u72 72),Z2755,Z5796,Z7428⟩,⟨Z1819,(R u121 Z2934 121),(R (R Z6522 u30 30) u94 94),(R (R Z7735 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u44 Z2240 44),Z3373,(R (R Z7001 u99 99) u104 104)⟩,⟨Z920,Z2471,Z3854,(R (R (R Z7128 u71 71) u98 98) u99 99)⟩,⟨(R u91 Z1421 91),Z2806,(R (R Z6058 u30 30) u94 94),(R (R Z7501 u30 30) u94 94)⟩,⟨(R u101 Z1889 101),(R u121 Z2977 121),(R Z6896 u71 71),(R Z7792 u99 99)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u101 Z2317 101),Z3593,Z7030⟩,⟨(R u85 Z1072 85),Z2585,Z5039,(R Z7158 u71 71)⟩,⟨(R u27 Z1570 27),Z2860,(R Z6122 u71 71),(R (R Z7642 u30 30) u94 94)⟩,⟨(R u37 Z1914 37),(R Z3103 u108 108),Z6918,(R u37 Z1914 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1957 u98 98) u104 104),(R u121 Z3142 121),Z6932⟩,⟨Z671,Z2345,Z3632,(R Z7038 u71 71)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z2593 u98 98),Z5148,(R Z7169 u71 71)⟩,⟨(R u91 Z1592 91),Z2867,(R (R Z6136 u71 71) u99 99),(R (R Z7652 u99 99) u104 104)⟩⟩,⟨⟨Z247,(R u121 Z2093 121),Z3219,Z6957⟩,⟨(R Z720 u94 94),Z2404,Z3689,(R Z7079 u71 71)⟩,⟨Z1158,Z2697,Z5735,(R (R Z7332 u30 30) u94 94)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2898,(R Z6458 u99 99),(R (R (R Z7709 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z367 8),(R (R (R Z2221 u75 75) u99 99) u108 108),Z3279,(R (R Z6988 u30 30) u94 94)⟩,⟨Z816,(R u44 Z2446 44),Z3810,(R Z7115 u71 71)⟩,⟨Z1307,Z2775,Z5820,(R (R Z7438 u30 30) u94 94)⟩,⟨(R u44 Z1826 44),(R u121 Z2939 121),(R Z6618 u104 104),(R (R Z7742 u98 98) u104 104)⟩⟩,⟨⟨(R u68 Z602 68),(R u44 Z2249 44),Z3382,(R Z7008 u99 99)⟩,⟨Z989,(R u121 Z2519 121),Z3875,(R (R Z7134 u71 71) u98 98)⟩,⟨(R u91 Z1427 91),Z2827,(R Z6068 u99 99),(R (R Z7518 u30 30) u94 94)⟩,⟨(R u101 Z1901 101),(R u57 (R u27 Z3012 27) 57),Z6901,Z7839⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 Z1962 37),Z3158,Z6940⟩,⟨Z682,Z2353,Z3639,(R (R Z7045 u71 71) u104 104)⟩,⟨Z1114,(R Z2642 u83 83),Z5279,(R (R (R Z7238 u30 30) u94 94) u98 98)⟩,⟨Z1606,Z2872,(R Z6154 u71 71),(R (R (R Z7691 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R u44 Z2130 44),Z3245,(R Z6973 u99 99)⟩,⟨Z726,Z2431,Z3697,(R (R Z7085 u71 71) u98 98)⟩,⟨(R (R Z1199 u71 71) u83 83),(R u37 Z2706 37),Z5758,(R (R Z7350 u30 30) u94 94)⟩,⟨Z1735,(R Z2910 u104 104),Z6478,(R (R Z7719 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z411 1),(R u44 Z2228 44),Z3314,(R (R Z6992 u98 98) u99 99)⟩,⟨Z826,Z2450,Z3818,(R (R (R (R Z7120 u30 30) u71 71) u94 94) u104 104)⟩,⟨(R Z1356 u94 94),Z2779,Z5850,(R (R Z7442 u30 30) u94 94)⟩,⟨(R u44 Z1835 44),(R u121 Z2944 121),(R Z6887 u71 71),(R Z7764 u98 98)⟩⟩,⟨⟨Z622,(R u37 Z2284 37),Z3415,(R Z7015 u104 104)⟩,⟨(R u68 Z1029 68),Z2554,Z4539,(R (R Z7140 u71 71) u99 99)⟩,⟨Z1447,Z2853,Z6086,(R (R (R Z7633 u30 30) u94 94) u98 98)⟩,⟨(R u37 Z1907 37),(R u121 (R u91 Z3041 91) 121),(R Z6908 u99 99),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1973 37),Z3192,(R (R Z6948 u30 30) u94 94)⟩,⟨Z701,Z2366,Z3645,(R Z7065 u71 71)⟩,⟨(R u85 Z1127 85),Z2647,Z5404,(R (R Z7244 u30 30) u94 94)⟩,⟨Z1642,Z2876,Z6186,(R (R (R Z7695 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z2164 u98 98) u108 108),Z3258,Z6978⟩,⟨Z754,Z2435,Z3743,(R Z7090 u71 71)⟩,⟨(R Z1248 u72 72),(R u101 (R u85 Z2742 85) 101),Z5771,(R (R Z7423 u30 30) u94 94)⟩,⟨(R Z1788 u3 3),(R u121 Z2931 121),(R (R (R Z6502 u30 30) u94 94) u104 104),(R (R Z7724 u30 30) u94 94)⟩⟩,⟨⟨Z485,(R u44 Z2232 44),Z3326,(R Z6997 u98 98)⟩,⟨Z888,Z2455,Z3835,(R (R (R Z7125 u30 30) u71 71) u94 94)⟩,⟨(R u91 Z1389 91),Z2802,Z6036,(R Z7464 u104 104)⟩,⟨(R u37 Z1880 37),(R u121 Z2973 121),(R (R Z6892 u71 71) u99 99),(R (R Z7773 u99 99) u104 104)⟩⟩,⟨⟨Z643,(R u101 Z2307 101),Z3446,Z7026⟩,⟨(R u68 Z1034 68),Z2574,Z5018,(R (R Z7148 u71 71) u104 104)⟩,⟨(R u27 Z1559 27),Z2857,(R Z6102 u71 71),(R (R Z7638 u30 30) u94 94)⟩,⟨(R u37 Z1911 37),Z3096,Z6913,(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R u8 Z2029 8),(R Z3208 u94 94),Z6953⟩,⟨Z708,Z2379,Z3663,(R (R Z7072 u71 71) u98 98)⟩,⟨Z1134,Z2673,Z5555,(R Z7259 u99 99)⟩,⟨(R Z1656 u94 94),Z2890,(R (R Z6358 u30 30) u94 94),(R (R (R Z7704 u30 30) u94 94) u99 99)⟩⟩,⟨⟨(R u8 Z357 8),Z2170,Z3264,(R (R (R Z6983 u30 30) u94 94) u99 99)⟩,⟨Z777,Z2439,Z3752,(R (R (R Z7107 u30 30) u71 71) u94 94)⟩,⟨(R Z1253 u72 72),Z2758,Z5798,Z7432⟩,⟨(R u44 Z1820 44),(R u121 Z2935 121),(R (R Z6526 u30 30) u94 94),(R (R Z7737 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u44 Z2241 44),Z3375,(R Z7003 u99 99)⟩,⟨(R (R Z930 u66 66) u81 81),Z2477,Z3859,(R (R (R Z7129 u71 71) u98 98) u104 104)⟩,⟨(R u91 Z1422 91),Z2807,(R (R Z6060 u30 30) u94 94),(R (R (R Z7512 u30 30) u94 94) u98 98)⟩,⟨(R u101 Z1891 101),(R u121 Z2978 121),(R Z6897 u71 71),(R Z7805 u104 104)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u101 Z2320 101),Z3596,Z7031⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z2588 u98 98),Z5069,(R Z7162 u71 71)⟩,⟨(R u91 Z1584 91),Z2861,(R (R (R Z6126 u30 30) u71 71) u94 94),(R (R Z7643 u98 98) u99 99)⟩,⟨(R u37 Z1915 37),(R u57 Z3112 57),Z6920,(R u37 Z1915 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u37 Z1959 37),(R u121 Z3143 121),Z6934⟩,⟨Z676,Z2348,Z3633,(R Z7039 u71 71)⟩,⟨Z1095,Z2594,Z5150,(R (R Z7204 u30 30) u94 94)⟩,⟨(R u91 Z1596 91),Z2869,(R (R Z6138 u71 71) u104 104),(R Z7664 u104 104)⟩⟩,⟨⟨(R u8 Z261 8),Z2117,Z3233,Z6958⟩,⟨(R Z721 u94 94),Z2406,Z3690,(R Z7080 u71 71)⟩,⟨(R u85 Z1176 85),Z2698,Z5736,(R (R (R Z7343 u30 30) u94 94) u98 98)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2900,(R Z6462 u104 104),(R (R (R Z7710 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z368 8),(R u44 Z2224 44),Z3282,(R (R Z6989 u30 30) u94 94)⟩,⟨Z819,(R u44 Z2447 44),Z3811,(R Z7116 u71 71)⟩,⟨Z1327,Z2776,Z5847,(R (R Z7439 u30 30) u94 94)⟩,⟨(R u44 Z1829 44),(R u121 Z2940 121),(R Z6620 u104 104),(R (R Z7744 u98 98) u104 104)⟩⟩,⟨⟨Z603,Z2276,Z3384,(R Z7010 u104 104)⟩,⟨Z1002,(R u121 Z2525 121),Z3886,(R (R Z7135 u71 71) u98 98)⟩,⟨(R u91 Z1428 91),Z2829,(R Z6070 u104 104),(R Z7525 u98 98)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 (R u91 Z3029 91) 121),Z6903,Z7842⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z1969 37),Z3166,Z6942⟩,⟨Z689,Z2354,Z3641,(R Z7047 u71 71)⟩,⟨(R u85 Z1122 85),(R (R Z2644 u83 83) u99 99),Z5281,(R (R (R Z7240 u30 30) u94 94) u104 104)⟩,⟨Z1626,Z2873,(R Z6158 u71 71),(R (R (R Z7692 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R u44 Z2132 44),Z3246,(R Z6974 u104 104)⟩,⟨Z733,Z2432,Z3727,(R (R Z7086 u71 71) u99 99)⟩,⟨Z1201,(R u37 Z2708 37),Z5759,(R (R Z7352 u30 30) u94 94)⟩,⟨Z1737,(R Z2911 u104 104),Z6482,(R (R Z7720 u30 30) u94 94)⟩⟩,⟨⟨Z459,(R u44 Z2229 44),Z3315,(R (R Z6993 u98 98) u104 104)⟩,⟨(R Z827 u72 72),Z2451,Z3820,(R (R (R Z7122 u30 30) u71 71) u94 94)⟩,⟨(R u91 Z1379 91),Z2790,Z5853,(R (R Z7443 u30 30) u94 94)⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R u121 Z2945 121),(R Z6889 u71 71),(R Z7765 u98 98)⟩⟩,⟨⟨Z639,(R u37 Z2285 37),Z3417,Z7022⟩,⟨(R u68 Z1031 68),Z2557,Z4914,(R (R Z7142 u71 71) u99 99)⟩,⟨(R (R Z1469 u21 21) u30 30),Z2854,Z6088,(R (R (R Z7634 u30 30) u94 94) u99 99)⟩,⟨(R u37 Z1908 37),Z3052,(R Z6909 u104 104),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u68 (R u67 Z176 67) 68),(R u37 Z1974 37),Z3198,(R Z6949 u98 98)⟩,⟨Z702,Z2371,Z3647,(R Z7068 u71 71)⟩,⟨(R u85 Z1128 85),Z2649,Z5413,(R (R Z7245 u30 30) u94 94)⟩,⟨Z1649,Z2879,Z6302,(R (R (R Z7696 u30 30) u94 94) u98 98)⟩⟩,⟨⟨(R Z326 u3 3),(R (R Z2165 u98 98) u108 108),Z3259,Z6979⟩,⟨Z760,(R u44 Z2436 44),Z3745,(R Z7091 u71 71)⟩,⟨(R Z1250 u72 72),(R u101 (R u85 Z2745 85) 101),Z5777,(R Z7424 u98 98)⟩,⟨(R Z1791 u3 3),(R u121 Z2932 121),(R (R (R Z6503 u30 30) u94 94) u104 104),(R (R Z7725 u30 30) u94 94)⟩⟩,⟨⟨Z497,(R u44 Z2233 44),Z3339,(R Z6999 u98 98)⟩,⟨Z894,Z2464,Z3837,(R (R (R Z7126 u30 30) u71 71) u94 94)⟩,⟨(R u91 (R (R Z1393 u75 75) u83 83) 91),Z2803,Z6046,(R Z7465 u104 104)⟩,⟨(R u37 Z1885 37),(R u121 Z2975 121),(R (R Z6893 u71 71) u104 104),(R (R Z7774 u99 99) u104 104)⟩⟩,⟨⟨Z644,(R u101 Z2310 101),Z3449,Z7027⟩,⟨(R u68 Z1035 68),Z2578,Z5029,(R (R Z7149 u71 71) u104 104)⟩,⟨(R u27 Z1565 27),Z2858,(R Z6110 u71 71),(R (R Z7640 u30 30) u94 94)⟩,⟨(R u37 Z1912 37),(R Z3101 u108 108),Z6915,(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u8 Z2030 8),(R Z3209 u94 94),Z6954⟩,⟨Z710,Z2380,Z3665,(R (R Z7074 u71 71) u104 104)⟩,⟨Z1137,Z2685,Z5639,Z7281⟩,⟨(R Z1658 u94 94),Z2892,(R Z6362 u98 98),(R (R (R Z7706 u30 30) u94 94) u104 104)⟩⟩,⟨⟨(R u8 Z361 8),(R u44 Z2175 44),Z3275,(R (R (R Z6984 u30 30) u94 94) u104 104)⟩,⟨(R u8 Z785 8),(R u44 Z2440 44),Z3754,(R (R Z7108 u71 71) u98 98)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2764,Z5805,(R (R (R Z7434 u30 30) u94 94) u98 98)⟩,⟨Z1821,(R u121 Z2936 121),(R (R Z6534 u98 98) u99 99),(R (R Z7738 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u44 Z2242 44),Z3376,(R Z7004 u99 99)⟩,⟨(R (R Z932 u66 66) u81 81),(R (R Z2482 u104 104) u108 108),Z3861,(R (R Z7131 u71 71) u98 98)⟩,⟨(R u91 Z1423 91),Z2808,(R Z6062 u98 98),(R (R (R Z7514 u30 30) u94 94) u104 104)⟩,⟨(R u101 Z1892 101),(R u121 Z2981 121),(R Z6898 u71 71),(R Z7809 u104 104)⟩⟩,⟨⟨(R Z668 u69 69),Z2329,Z3613,Z7032⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z2590 u98 98),Z5079,(R Z7163 u71 71)⟩,⟨(R u91 Z1586 91),Z2862,(R (R (R Z6128 u30 30) u71 71) u94 94),(R (R Z7644 u98 98) u104 104)⟩,⟨(R u101 Z1939 101),(R u57 Z3118 57),(R Z6922 u98 98),(R u101 Z1939 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15305 ok15305)
