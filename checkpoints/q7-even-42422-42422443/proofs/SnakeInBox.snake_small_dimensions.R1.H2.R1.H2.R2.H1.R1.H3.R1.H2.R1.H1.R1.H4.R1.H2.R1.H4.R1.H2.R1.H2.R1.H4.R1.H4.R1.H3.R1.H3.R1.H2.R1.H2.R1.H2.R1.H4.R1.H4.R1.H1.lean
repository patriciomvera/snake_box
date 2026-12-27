import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s41862 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14020088513050675347516) (lf 8191291202118238208026) (lf 90119)) (node (lf 99517145063587) (lf 1144014369366392837) (lf 99517145063587) (lf 99517145063587)) (node (lf 1040447) (lf 9298239979323086733370) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 140750105632828) (lf 6510338135) (lf 6510338135))) (node (node (lf 1646737) (lf 3522847) (lf 1153024869706203172) (lf 1646737)) (node (lf 11879669901) (lf 1144031962022789206) (lf 11879669901) (lf 11879669901)) (node (lf 12027664485213765386246) (lf 9371981935014948159574) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454243881) (lf 1153043559793541132) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5570256915) (lf 3277145) (lf 7969849227131725791292) (lf 5570256915)) (node (lf 3959873587) (lf 918829987132964910) (lf 3959873587) (lf 3959873587)) (node (lf 936861435992506508) (lf 1022435872199081998) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 8560289127390813863950) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868947) (lf 138547391594503) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 837769592691966006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1022439171941974048) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 6936768487716607623190) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 140204310257855) (lf 6936768493214165762080) (lf 1597575)) (node (lf 96218610196643) (lf 1135009369605242938) (lf 96218610196643) (lf 96218610196643)) (node (lf 1144019321196298414) (lf 8486484170782192386124) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 1044959921273897028) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11476885643) (lf 3244337) (lf 7674728331454972461094) (lf 11476885643)) (node (lf 1062946280492531852) (lf 125353386082400) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5436416071) (lf 1144039658134208608) (lf 5436416071) (lf 5436416071)) (node (lf 16175145129) (lf 7674521152677973508110) (lf 16175145129) (lf 16175145129))) (node (node (lf 12147925139) (lf 3375461) (lf 1153029269497610302) (lf 12147925139)) (node (lf 33538661720085) (lf 1144009971320225838) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966907023) (lf 1022435872601735188) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510992464) (lf 1153011674492731412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 103364831690892) (lf 1035923580733145134) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416622745) (lf 1135007169977679926) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 140752723410980) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7969840199041750106134) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3416479) (lf 7674692299359418548256) (lf 1613957)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 1441185969646010400) (lf 1026938369496236116) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 59930162274341) (lf 140754334449752) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3154255887) (lf 3506491) (lf 8560145030894435418160) (lf 3154255887)) (node (lf 105015240155303) (lf 1144039658134208519) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564335817) (lf 124807724097604) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707))) (node (node (lf 963870385950048390) (lf 3285391) (lf 1153043564356943952) (lf 963870385950048390)) (node (lf 6936804533563976614036) (lf 9297996781644673400884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1022431474689376278) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 7969876226739257507860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4228079631) (lf 98965106884660) (lf 4228079631) (lf 4228079631)) (node (lf 102816351084699) (lf 9298239977124063477814) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 1022424879364341808) (lf 14564384921) (lf 14564384921)) (node (lf 17249001705) (lf 1153035863883120662) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 598033) (lf 3326221) (lf 1153030366995988512) (lf 598033)) (node (lf 15637881001) (lf 126452763508820) (lf 15637881001) (lf 15637881001)) (node (lf 55531042086981) (lf 1080990361923141716) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 6051252709085342334988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3342661) (lf 1153024871048380472) (lf 9731956877)) (node (lf 1450033) (lf 810743596075876398) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 1022439170599796748) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 8191183109130111352846) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957927) (lf 981883681256456244) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 1022439171539320858) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 6789122477532624715798) (lf 679987) (lf 679987))) (node (node (lf 10805772432) (lf 1144013270459334708) (lf 10805772432) (lf 10805772432)) (node (lf 16980091067) (lf 963872581281824826) (lf 16980091067) (lf 16980091067)) (node (lf 8389402715) (lf 140754334187576) (lf 8389402715) (lf 8389402715)) (node (lf 1153056760913527000) (lf 1153009475872096282) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 286731) (lf 1153060609606910140) (lf 1153043560733065242) (lf 286731)) (node (lf 12148088997) (lf 918836587491065914) (lf 12148088997) (lf 12148088997)) (node (lf 4228341807) (lf 981896874993287244) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1022431477373730878) (lf 8523604059) (lf 8523604059))) (node (node (lf 7379454317793767374980) (lf 3260709) (lf 8560081975002093977638) (lf 7379454317793767374980)) (node (lf 12685025445) (lf 119855827910746) (lf 12685025445) (lf 12685025445)) (node (lf 12027736550504384708614) (lf 1035947767908532314) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960348811304) (lf 7010429358823966933006) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161191059) (lf 3391835) (lf 7969876248729490063420) (lf 14161191059)) (node (lf 12148170899) (lf 9298077843139431333934) (lf 12148170899) (lf 12148170899)) (node (lf 1062963875027648652) (lf 140754333843470) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194343) (lf 7010438369321756573716) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805797005) (lf 819750798753185838) (lf 10805797005) (lf 10805797005)) (node (lf 1515577) (lf 918834385179476022) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 140754333990944) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 8191147084731138834454) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 9445881521099733975230) (lf 7969786161343779700768) (lf 1335443)) (node (lf 127005338427555) (lf 112159112200268) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228358201) (lf 1035940071327137868) (lf 4228358201) (lf 4228358201)) (node (lf 53332287299617) (lf 1044959921408114758) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1206973497100812292) (lf 3359031) (lf 7010591507102250238000) (lf 1206973497100812292)) (node (lf 1433647) (lf 131950455947360) (lf 1433647) (lf 1433647)) (node (lf 5973286981) (lf 1135039055815114848) (lf 5973286981) (lf 5973286981)) (node (lf 1007725) (lf 1153003977508569102) (lf 1007725) (lf 1007725))) (node (node (lf 3691192343) (lf 3359079) (lf 8191291221909447508030) (lf 3691192343)) (node (lf 103916265447603) (lf 9298239972726016966702) (lf 103916265447603) (lf 103916265447603)) (node (lf 1071971074081079438) (lf 140754333892628) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312604388730732592) (lf 8560117993903508357140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214813711) (lf 1135002772535476270) (lf 2214813711) (lf 2214813711)) (node (lf 32439015923739) (lf 981884780768084022) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 846767996055027750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7674701301061115166742) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3383707) (lf 7231979448788838760480) (lf 319495)) (node (lf 3825606697) (lf 1135019265344110668) (lf 3825606697) (lf 3825606697)) (node (lf 1597507) (lf 1026940568519524436) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 140753059471464) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 783705509597364358) (lf 3375425) (lf 1153030368069730352) (lf 783705509597364358)) (node (lf 131404458762415) (lf 1135033558256893957) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107537483) (lf 1022401787203895308) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 7305631307199385174030) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3457393) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 918833286473154612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948497) (lf 140752723296278) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6375530511) (lf 98965106982964) (lf 6375530511) (lf 6375530511)) (node (lf 9224218816401005428890) (lf 918836585008037946) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 1022439173015715888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577798329) (lf 1153043560464629782) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 79791760605869320014184452) (lf 3195157) (lf 1153035864554209312) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 138547391594580) (lf 3959775243) (lf 3959775243)) (node (lf 97926681115943859833552900) (lf 1144046255204073556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 7674566187574735667212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3293511) (lf 1153025970560024632) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 9297969756748374245422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5436448837) (lf 1022399588314824718) (lf 5436448837) (lf 5436448837)) (node (lf 16980517101) (lf 1153024868229808142) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 3473789) (lf 14563942553) (lf 14563942553)) (node (lf 135802505339063) (lf 9371927873127721943092) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933445) (lf 1022408385615937568) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 7305631311597431685142) (lf 2007267) (lf 2007267))) (node (node (lf 11476967587) (lf 918834388602028086) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 8412697184591615311930) (lf 16980091061) (lf 16980091061)) (node (lf 6510256205) (lf 1022424880169648188) (lf 6510256205) (lf 6510256205)) (node (lf 1153056760108089528) (lf 8191147086930162090010) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 548899) (lf 14093884496544902529086) (lf 7674584212968361459744) (lf 548899)) (node (lf 1368103) (lf 963872583764852794) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 1080976068271833164) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587355) (lf 1044959920871243838) (lf 17114587355) (lf 17114587355))) (node (node (lf 1812062219) (lf 3211559) (lf 8560118003799113007142) (lf 1812062219)) (node (lf 15906349233) (lf 1080983766262743130) (lf 15906349233) (lf 15906349233)) (node (lf 15503794375) (lf 9298185953719744233562) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 5903633721598635327502) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 3195229) (lf 1153030368875036732) (lf 12013756563)) (node (lf 12550824099) (lf 1135002771931168814) (lf 12550824099) (lf 12550824099)) (node (lf 14966988999) (lf 1022408384810631188) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 8191048004439824875540) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684845197) (lf 95666572001326) (lf 12684845197) (lf 12684845197)) (node (lf 3825639449) (lf 8855355989767643299894) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881943) (lf 846766896543399972) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 7305739397988488773654) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 17249067249) (lf 6936804522011184791584) (lf 1089541)) (node (lf 8486285992611741450374) (lf 981896877879017548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325409) (lf 8486529206778466173004) (lf 4228325409) (lf 4228325409)) (node (lf 811075) (lf 1130522267685158992) (lf 811075) (lf 811075))) (node (node (lf 1155211) (lf 3178809) (lf 1153022671488221232) (lf 1155211)) (node (lf 61026184060967) (lf 139646433230855) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047159881) (lf 9371981942711529554020) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 7010456380421731205134) (lf 909387) (lf 909387))) (node (node (lf 100615582834835) (lf 3178857) (lf 1153043563148984382) (lf 100615582834835)) (node (lf 103915996995733) (lf 8043600170231632674868) (lf 103915996995733) (lf 103915996995733)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 8191201126827155750932) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4228128791) (lf 819754097153851444) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124557991190806554) (lf 1080963973644025910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 1153025968278323222) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 3260681) (lf 8191210140623480274976) (lf 1368199)) (node (lf 11879653543) (lf 119855693643860) (lf 11879653543) (lf 11879653543)) (node (lf 13624713411) (lf 1144034160575987796) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 6493893502061884063756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473615) (lf 3506497) (lf 8191327243009885143088) (lf 3288473615)) (node (lf 131404458746023) (lf 1144040758115811430) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698520779) (lf 1022413881831981068) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 8560009904213916385294) (lf 2056395) (lf 2056395))) (node (node (lf 5972893717) (lf 3391859) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 981883680853753908) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 1022408385213284378) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7305604289999667413014) (lf 974965) (lf 974965))) (node (node (lf 10551960982613844508686) (lf 1035926877187244037) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8389107771) (lf 981886979388637242) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 846777891659677752) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248985273) (lf 6789122479731647971354) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1384583) (lf 3326229) (lf 8560289137286418513952) (lf 1384583)) (node (lf 1400971) (lf 139647037456468) (lf 1400971) (lf 1400971)) (node (lf 125907840344261) (lf 9371927891819419615318) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 7674638245168773726220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 3342673) (lf 7969885253729721565240) (lf 14027071633)) (node (lf 132503030849705) (lf 8855256906177794457646) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912724082885) (lf 1022408384407977998) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 8560145012202737745934) (lf 15906676941) (lf 15906676941))) (node (node (lf 3959644171) (lf 3383707) (lf 3959644171) (lf 3959644171)) (node (lf 105015642841255) (lf 8486529193584326639668) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385237) (lf 1022420480244023328) (lf 5973385237) (lf 5973385237)) (node (lf 2023651) (lf 8560009908611962896406) (lf 2023651) (lf 2023651))) (node (node (lf 12013887651) (lf 100064618610742) (lf 12013887651) (lf 12013887651)) (node (lf 4228341807) (lf 1035930175722487866) (lf 4228341807) (lf 4228341807)) (node (lf 1567305452923551820) (lf 936852083230507068) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1040507) (lf 7010609509406131847194) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335429) (lf 141304358953151) (lf 6936723457217891975200) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1026922978682372154) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 8855401037858544992332) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338129) (lf 1022425980218163268) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624254603) (lf 3408175) (lf 1153024869840420902) (lf 13624254603)) (node (lf 15906152589) (lf 1135026961925505114) (lf 15906152589) (lf 15906152589)) (node (lf 15503909063) (lf 9298239996915272777818) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 6936651389728249266190) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182836929063844724740) (lf 3440993) (lf 1153043563014766652) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 9298122879135705120814) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966988943) (lf 1022420479438716948) (lf 14966988943) (lf 14966988943)) (node (lf 17114718383) (lf 7969714097152671875092) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684796045) (lf 95666437881902) (lf 12684796045) (lf 12684796045)) (node (lf 12416639157) (lf 100062001266742) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 1022425978070679588) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8560117995003019984918) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 565253) (lf 3195139) (lf 7969822190140798730272) (lf 565253)) (node (lf 1384489) (lf 1026932874152804428) (lf 1384489) (lf 1384489)) (node (lf 4094042145) (lf 9372026965513663807564) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 140754334384208) (lf 1859779) (lf 1859779))) (node (node (lf 13758505101) (lf 3359035) (lf 1153024870511509552) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 1080989263820882020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 9298240003512342544486) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 8559982882616152113166) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 819738705199775878) (lf 3309929) (lf 1153035867104346182) (lf 819738705199775878)) (node (lf 101716973625493) (lf 837768492375031860) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 1022420479572934678) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 8191210134026410508308) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6375858209) (lf 918833288956182580) (lf 6375858209) (lf 6375858209)) (node (lf 103916399648923) (lf 9298185933928534933558) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 140754334040102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783927) (lf 8191237156723686408214) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598023) (lf 3195149) (lf 7969876233336327274528) (lf 598023)) (node (lf 12416524453) (lf 125353251864660) (lf 12416524453) (lf 12416524453)) (node (lf 14161633475) (lf 138546787385428) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 5903633720499123699724) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957261) (lf 3195205) (lf 7010609525898806263864) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 1144046255673950320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663115) (lf 1022424876948422668) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 7010555459613533536270) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3252619) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 1135006070466052148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 1022421579353014298) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 8559982887014198624278) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 1135006071070359604) (lf 270353) (lf 270353)) (node (lf 12685107381) (lf 1080966172667183162) (lf 12685107381) (lf 12685107381)) (node (lf 1126020317460381850) (lf 1022425979412856888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248887001) (lf 7674566195271317061658) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1384581) (lf 3326231) (lf 6789194542823244169252) (lf 1384581)) (node (lf 12550758563) (lf 1035945570965700694) (lf 12550758563) (lf 12550758563)) (node (lf 1026932878448541828) (lf 1144031961552781398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7969849200743446724620) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3539287) (lf 8191327247407931654200) (lf 1543675923)) (node (lf 1080961229026295952) (lf 837765194645454894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912724033677) (lf 1022421578547707918) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 1153030365788028942) (lf 1941709) (lf 1941709))) (node (node (lf 14698111123) (lf 3506559) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322647) (lf 9371981916323250487348) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974708232082422267924) (lf 1022425977802244128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403))) (node (node (lf 10773132748219717271556) (lf 1080963975053443126) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 516151) (lf 8855464078357723643962) (lf 516151) (lf 516151)) (node (lf 53332690034775) (lf 999902478013808700) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 7969849208440028119066) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155655) (lf 1153060609606975724) (lf 1153035864151556122) (lf 155655)) (node (lf 12148056227) (lf 1144014369836744758) (lf 12148056227) (lf 12148056227)) (node (lf 34638576148527) (lf 9372026955618059157562) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 140752723607612) (lf 8523620447) (lf 8523620447))) (node (node (lf 1384601) (lf 3178789) (lf 1153025969217847332) (lf 1384601)) (node (lf 12684976293) (lf 119853210615813) (lf 12684976293) (lf 12684976293)) (node (lf 12027736542807803314182) (lf 9298239994716249522262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 1153049057351761932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 3293529) (lf 8191210156016643063868) (lf 10134659219)) (node (lf 12282405043) (lf 8043699246124900122670) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 1153043559927758862) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868939) (lf 139646903238663) (lf 120409073868939) (lf 120409073868939)) (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1130525562998865952) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 7010555464011580047382) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 7010555469509138186272) (lf 1204363)) (node (lf 100617059377319) (lf 1135009369739460666) (lf 100617059377319) (lf 100617059377319)) (node (lf 139650796044470) (lf 9298140910026889052236) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510288977) (lf 140752723673156) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624369291) (lf 3309873) (lf 1153029267886997542) (lf 13624369291)) (node (lf 1062952877965000844) (lf 126450683084805) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5973286983) (lf 1080990361923141728) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 7969669057857863204878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147957909) (lf 3391845) (lf 8191246185913173721150) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 9298185929530488422446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845455) (lf 1022439171136667668) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992432) (lf 1153018271562596372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 103364428988556) (lf 1035923580867362862) (lf 103364428988556) (lf 103364428988556)) (node (lf 833265998702641304) (lf 1144014369366638646) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804653068439) (lf 140754334023716) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 8191201127926667378710) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7969840204539308245024) (lf 1105927)) (node (lf 3288670245) (lf 1135019264605519877) (lf 3288670245) (lf 3288670245)) (node (lf 1441185969645944864) (lf 1080981565829988436) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280644) (lf 1044959923018727518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 1153025970023153712) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 1144039658738401380) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 6936696425724523053070) (lf 1941675) (lf 1941675))) (node (node (lf 1253401) (lf 3375473) (lf 1153049061915164752) (lf 1253401)) (node (lf 9002857885867424759972) (lf 9371783757939645825076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 1130517865746268182) (lf 16174948557) (lf 16174948557)) (node (lf 141303419117745) (lf 1153029266679037972) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6375563279) (lf 963869285229969460) (lf 6375563279) (lf 6375563279)) (node (lf 9224227824150620029098) (lf 9372026953419035902006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374549144) (lf 1022425978875985968) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249001689) (lf 8191327228716233981974) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 335897) (lf 3162383) (lf 7969930276531855818784) (lf 335897)) (node (lf 1400875) (lf 126452897726548) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 1135033558256894036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 6493974566855176880140) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3162439) (lf 7674701319752812838968) (lf 10805715087)) (node (lf 7583703087) (lf 7896017207143898185774) (lf 7583703087) (lf 7583703087)) (node (lf 44535388921869) (lf 1044959917515800588) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1153022669206519822) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393365) (lf 3391869) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957911) (lf 8412697181293080428596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 1044959918455324698) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 6936696430122569564182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1335331) (lf 837769595174993974) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 8855401027962940342330) (lf 16980091067) (lf 16980091067)) (node (lf 6107603021) (lf 855787289937690684) (lf 6107603021) (lf 6107603021)) (node (lf 1153056760913526968) (lf 7010555466210603302938) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 548875) (lf 1139548161054703804) (lf 1153049058291286042) (lf 548875)) (node (lf 15369314469) (lf 918836587625283642) (lf 15369314469) (lf 15369314469)) (node (lf 69823216705583) (lf 112156629172300) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 1022435875420307518) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3309861) (lf 1153018272770555942) (lf 1138699)) (node (lf 11879620749) (lf 1026940570734198874) (lf 11879620749) (lf 11879620749)) (node (lf 13490512067) (lf 1080983764853325914) (lf 13490512067) (lf 13490512067)) (node (lf 13282160193960214593576) (lf 8191020979543525720078) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403111059) (lf 3473755) (lf 1153029269363392572) (lf 10403111059)) (node (lf 12550856883) (lf 981880382318870574) (lf 12550856883) (lf 12550856883)) (node (lf 14027415751) (lf 1022399588717477908) (lf 14027415751) (lf 14027415751)) (node (lf 17114734831) (lf 7969669061156398088212) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684894363) (lf 837765197128482862) (lf 12684894363) (lf 12684894363)) (node (lf 3825655861) (lf 8043699250522946633782) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1022408385884373028) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 1153018271696814102) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 8191147090228696973344) (lf 1597587)) (node (lf 127005875298467) (lf 112159246417996) (lf 127005875298467) (lf 127005875298467)) (node (lf 4228358193) (lf 1080976068271931468) (lf 4228358193) (lf 4228358193)) (node (lf 12986944728738332016672) (lf 140752723689542) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 7674674293757002055728) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 138547391594592) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028805) (lf 1144046255204073568) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 5903651735997144842254) (lf 893003) (lf 893003))) (node (node (lf 3691175955) (lf 3408231) (lf 1153035866567475262) (lf 3691175955)) (node (lf 101716973740197) (lf 9372080992216517935150) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159822) (lf 1022401787874983958) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419363561) (lf 7010609506107596963860) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4228128795) (lf 1135002772669693998) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665770) (lf 9298140897932261146678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1022420480646676518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7969849206241004863510) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3178761) (lf 7305766425083811184672) (lf 581639)) (node (lf 7046832169) (lf 1144026464464650316) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 1035947767908483156) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 140754334580840) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187857) (lf 3408193) (lf 7969930285327948841008) (lf 1187857)) (node (lf 131403519221903) (lf 1135033558861054054) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107521035) (lf 1022405085738827788) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 7674566188674247294990) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3482023) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 8412634130898297126964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 140754333909014) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 6493947550754970746902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6375858199) (lf 1026919680013271092) (lf 6375858199) (lf 6375858199)) (node (lf 9224227823600260169882) (lf 8486421110491804434490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1044959919931719728) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577667257) (lf 1153049058022850582) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1106053) (lf 3227925) (lf 8191327234213792120864) (lf 1106053)) (node (lf 1433771) (lf 138546787287047) (lf 1433771) (lf 1433771)) (node (lf 97926681115943860034904068) (lf 1144052852273938516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 8191075021639542636556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3342663) (lf 7674728341350577111096) (lf 11879456909)) (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 44535388872717) (lf 1022401787338113038) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 7674701296663068655630) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 3506557) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 1080962874132398132) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933397) (lf 1022413883174158368) (lf 5704933397) (lf 5704933397)) (node (lf 2007251) (lf 7674566193072293806102) (lf 2007251) (lf 2007251))) (node (node (lf 12013838499) (lf 100064484294710) (lf 12013838499) (lf 12013838499)) (node (lf 2072765) (lf 8855419042361449857082) (lf 2072765) (lf 2072765)) (node (lf 8389402709) (lf 891816086956720188) (lf 8389402709) (lf 8389402709)) (node (lf 1153055660596461752) (lf 1153018271965249562) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 102263507648570) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523341879) (lf 1135019264605585484) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 140750239850558) (lf 17114587351) (lf 17114587351))) (node (node (lf 2885902347) (lf 3309863) (lf 1153022670817132582) (lf 2885902347)) (node (lf 15906250893) (lf 1135026961187028997) (lf 15906250893) (lf 15906250893)) (node (lf 127008023060679) (lf 9371972930014716657754) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 6124994650483552600078) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3342685) (lf 1153035866433257532) (lf 14161240211)) (node (lf 12550824083) (lf 1144009971320127534) (lf 12550824083) (lf 12550824083)) (node (lf 16040730823) (lf 1022413882368851988) (lf 16040730823) (lf 16040730823)) (node (lf 1958119) (lf 6493974571253223391252) (lf 1958119) (lf 1958119))) (node (node (lf 10805747853) (lf 963865986695086126) (lf 10805747853) (lf 10805747853)) (node (lf 11511025036863824265240) (lf 9298077847537477845046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 1022420480512458788) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 7674674279463350894614) (lf 2072821) (lf 2072821)))) (node (node (node (lf 106501) (lf 17249050865) (lf 7010591498306157215776) (lf 106501)) (node (lf 8486322021408760414342) (lf 981896878013235276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228259873) (lf 9298185946023162839116) (lf 4228259873) (lf 4228259873)) (node (lf 811043) (lf 1130525566220091472) (lf 811043) (lf 811043))) (node (node (lf 13758472331) (lf 3211577) (lf 7010609521500759752752) (lf 13758472331)) (node (lf 34637904994319) (lf 139647037456480) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512069) (lf 9298240002412830916708) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 7305604285601620901902) (lf 909355) (lf 909355))) (node (node (lf 118207768879251) (lf 3211625) (lf 1153049060707205182) (lf 118207768879251)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 1022413882503069718) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 1153024868632461332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375612439) (lf 819754097288069172) (lf 6375612439) (lf 6375612439)) (node (lf 105016045559987) (lf 1135007169977778230) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 1022431475763118118) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 7305793441184017317910) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1630343) (lf 3293449) (lf 8560145022098342395936) (lf 1630343)) (node (lf 12416524455) (lf 119855827861588) (lf 12416524455) (lf 12416524455)) (node (lf 14161584323) (lf 125351037239380) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 7674485122781442850828) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957263) (lf 3522881) (lf 1153040263674527792) (lf 5435957263)) (node (lf 131404458745999) (lf 1144040758250029158) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 1022418279878557708) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1153009475066789902) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3424627) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 98962489638964) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1022413882771505178) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 7674539171474529533974) (lf 958563) (lf 958563))) (node (node (lf 10551960982613844475918) (lf 1035926879268028468) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 68723570860085) (lf 102261024522298) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967331868874) (lf 1022420481854636088) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16443580633) (lf 6936696432321592819738) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1646727) (lf 3162391) (lf 1153043561135718432) (lf 1646727)) (node (lf 11745452195) (lf 117656670437462) (lf 11745452195) (lf 11745452195)) (node (lf 918844288368394372) (lf 1026938369496318038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 1153018271025725452) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 3424597) (lf 8191246182614638837816) (lf 14027202705)) (node (lf 132503030849681) (lf 9297978763947629002798) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912724082829) (lf 1022413881966198798) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 1153025967741452302) (lf 1941733) (lf 1941733))) (node (node (lf 6107389979) (lf 3408255) (lf 6107389979) (lf 6107389979)) (node (lf 105015642841239) (lf 9298185932829023305780) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 1022421579755667488) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1153009475603660822) (lf 2023635) (lf 2023635))) (node (node (lf 8338730055520019054755) (lf 1026920779524898870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516155) (lf 1080966172667281466) (lf 516155) (lf 516155)) (node (lf 1567320846489043028) (lf 1022431477239513148) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1007707) (lf 8191201130125690634266) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1138823) (lf 141304358887647) (lf 7010510433512864399392) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1035930177802911802) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 9298122895628379537484) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338081) (lf 1022431477776384068) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403045515) (lf 3440943) (lf 7231979452087373643814) (lf 10403045515)) (node (lf 15906349197) (lf 1144034161046044762) (lf 15906349197) (lf 15906349197)) (node (lf 8486466154191170060422) (lf 9372026973210245202010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 7010438366023221690382) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981044251920580612) (lf 3490145) (lf 1153049060572987452) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 981880382721572910) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040730767) (lf 1022424877485293588) (lf 16040730767) (lf 16040730767)) (node (lf 1958063) (lf 8191075026037589147668) (lf 1958063) (lf 1958063))) (node (node (lf 846764701211852940) (lf 95666572099630) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416639145) (lf 1026920777310175286) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 1022431475628900388) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 1153022669743390742) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1155205) (lf 3227907) (lf 8191183119025716002848) (lf 1155205)) (node (lf 2751782949) (lf 1035940071326973957) (lf 2751782949) (lf 2751782949)) (node (lf 3825606689) (lf 9372081008709192351820) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 1130525566756962392) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3391803) (lf 7674701315354766327856) (lf 13758505101)) (node (lf 97318524510375) (lf 1135032459349426276) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399365) (lf 9372081023002843512934) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1153006176531857422) (lf 1958125) (lf 1958125))) (node (node (lf 963853893275631750) (lf 3342697) (lf 1153049061244076102) (lf 963853893275631750)) (node (lf 134702591025317) (lf 837768493180338228) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632368042000) (lf 1022421579084578838) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057660081) (lf 8560145015501272629268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127759) (lf 918833289090400308) (lf 1812127759) (lf 1812127759)) (node (lf 103916399583387) (lf 9371972910223507357750) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438467608) (lf 1022418282294476848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 1153029266813255702) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204805) (lf 3244301) (lf 8191237162221244547104) (lf 204805)) (node (lf 15637749925) (lf 125351037140999) (lf 15637749925) (lf 15637749925)) (node (lf 8338874188302428700867) (lf 139646433230932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8191029985643268849676) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3227973) (lf 7674692312553558081592) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 1144046255808168048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 8191147080333092323342) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780631) (lf 3449251) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 1144013269855010868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698602707) (lf 1022424877887946778) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1153006177068728342) (lf 974931) (lf 974931))) (node (node (lf 794657) (lf 1135006071204577332) (lf 794657) (lf 794657)) (node (lf 12685107381) (lf 1135009369000935482) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 1022431476971077688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248886969) (lf 7969714100451206758426) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1646725) (lf 3162395) (lf 8560081973902582349860) (lf 1646725)) (node (lf 12550758539) (lf 1035945571099918422) (lf 12550758539) (lf 12550758539)) (node (lf 1026932878649892996) (lf 8486529212276024311894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1153025967607234572) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 3178841) (lf 1153043562746331192) (lf 1812111379)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1022424877082640398) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3539327) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 9298239976024551850036) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1022431475360464928) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8191102048734865047574) (lf 2056371) (lf 2056371))) (node (node (lf 10773348921001831055364) (lf 1080963975187660854) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8523341879) (lf 9298185936127558189114) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 1044938474623098940) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 8191210137324945391642) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 548871) (lf 9445872513900345131196) (lf 8191327230915257237530) (lf 548871)) (node (lf 15369281699) (lf 1144014369366392839) (lf 15369281699) (lf 15369281699)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 140754334220348) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1646745) (lf 3195173) (lf 1153029267752779812) (lf 1646745)) (node (lf 11476967565) (lf 119855693693018) (lf 11476967565) (lf 11476967565)) (node (lf 98531217821732469624815622) (lf 9372081014206750490710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 5534689832924518449166) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403094675) (lf 3342681) (lf 8560145037491505184828) (lf 10403094675)) (node (lf 12550840499) (lf 918829987938271278) (lf 12550840499) (lf 12550840499)) (node (lf 1062963875027697804) (lf 1044959917650018318) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927727) (lf 1153049057485979662) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983751221386) (lf 810743599364210734) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1044959918857977888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 7674638250666331865110) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 9445881521099734106334) (lf 7231916398394055458848) (lf 1335435)) (node (lf 127005875314855) (lf 1144016568860000314) (lf 127005875314855) (lf 127005875314855)) (node (lf 139650796044462) (lf 9371927886321861476428) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510288929) (lf 140754334285892) (lf 6510288929) (lf 6510288929))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 8191291208715307974694) (lf 7453250302387237781643)) (node (lf 1062952877562298508) (lf 126452897726560) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7047028807) (lf 1135033558256894048) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 8191029986742780477454) (lf 909421) (lf 909421))) (node (node (lf 810731505810817156) (lf 3424613) (lf 1153030369009254462) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 9371972905825460846638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159878) (lf 1044959918052671508) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510795824) (lf 7231952420594004721684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 103364831641740) (lf 1080959577006932014) (lf 103364831641740) (lf 103364831641740)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1022413883576811558) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 1153024868766679062) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 122887) (lf 3514795) (lf 8191201133424225517600) (lf 122887)) (node (lf 3825541157) (lf 1135019265209892940) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969377509408) (lf 1135024762163740756) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280612) (lf 140752723886174) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11745239183) (lf 3244349) (lf 7674728336952530599984) (lf 11745239183)) (node (lf 131403519221927) (lf 1080990361923141637) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 7010483402019495477262) (lf 1958115) (lf 1958115))) (node (node (lf 1677910037) (lf 3408241) (lf 1153043564893814872) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 918833285667848244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 972859989528608790) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 1153043560330412052) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6375858203) (lf 981883683739484212) (lf 6375858203) (lf 6375858203)) (node (lf 9224227824150620029082) (lf 9372080996614564446262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1022431476434206768) (lf 1794139) (lf 1794139)) (node (lf 17249001657) (lf 1153040261929697302) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 598041) (lf 3211535) (lf 8191291205416773091360) (lf 598041)) (node (lf 3959808043) (lf 131950321729620) (lf 3959808043) (lf 3959808043)) (node (lf 97926681079912863791333380) (lf 1144040757645852756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7010483400919983849484) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456911) (lf 3211591) (lf 7969849224932702535736) (lf 11879456911)) (node (lf 7583703081) (lf 8043591159733843034158) (lf 7583703081) (lf 7583703081)) (node (lf 5167996997) (lf 140754333827084) (lf 5167996997) (lf 5167996997)) (node (lf 8389501005) (lf 7010609502809062080526) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 3416479) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091751) (lf 8486484157588052852788) (lf 105015777091751) (lf 105015777091751)) (node (lf 981902380672499858) (lf 140754333941786) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 7010483406417541988374) (lf 2023669) (lf 2023669))) (node (node (lf 2617548835) (lf 837769595309211702) (lf 2617548835) (lf 2617548835)) (node (lf 1548469) (lf 9298122885732774887482) (lf 1548469) (lf 1548469)) (node (lf 8389353557) (lf 1022421581634715708) (lf 8389353557) (lf 8389353557)) (node (lf 1153056760913395896) (lf 7231916395095520575514) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 286739) (lf 2089087) (lf 6493992592248802672672) (lf 286739)) (node (lf 15369412773) (lf 102263507550266) (lf 15369412773) (lf 15369412773)) (node (lf 8523341883) (lf 1026932871938080844) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1022439173955239998) (lf 14967070935) (lf 14967070935))) (node (node (lf 1006739467) (lf 3326245) (lf 6936804525309719674918) (lf 1006739467)) (node (lf 15906250917) (lf 1026940570868416602) (lf 15906250917) (lf 15906250917)) (node (lf 118210990497987) (lf 1135026961187078234) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404901) (lf 1153002877996924942) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3490139) (lf 7969885255928744820796) (lf 12013723795)) (node (lf 12282388643) (lf 95663954755630) (lf 12282388643) (lf 12282388643)) (node (lf 14966989003) (lf 1022405086275698708) (lf 14966989003) (lf 14966989003)) (node (lf 1974511) (lf 8191029990041315360788) (lf 1974511) (lf 1974511))) (node (node (lf 10403094669) (lf 918829990421299246) (lf 10403094669) (lf 10403094669)) (node (lf 3825655833) (lf 918834385984782390) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 1022413883442593828) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 6936804516513626652694) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597603) (lf 17249067261) (lf 8560081971703559094304) (lf 1597603)) (node (lf 127005875364007) (lf 963882479369502796) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228358177) (lf 1135019264605683788) (lf 4228358177) (lf 4228358177)) (node (lf 827491) (lf 140754334302278) (lf 827491) (lf 827491))) (node (node (lf 1207006482650996740) (lf 3424567) (lf 7969822198936891752496) (lf 1207006482650996740)) (node (lf 34637904994343) (lf 138547525812320) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973352521) (lf 1144052852273938528) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 6493947546356924235790) (lf 892971) (lf 892971))) (node (node (lf 5838921751) (lf 3424615) (lf 8191327250706466537534) (lf 5838921751)) (node (lf 101716973740181) (lf 7527091336166825705524) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065127054) (lf 1022405086409916438) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074417) (lf 7231970434992514236436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6375612443) (lf 1144009971790233646) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124558541550665754) (lf 9371927874227233570870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 1130506871703568422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089207) (lf 8191210135125922136086) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171591) (lf 3211529) (lf 7674701306558673305632) (lf 1171591)) (node (lf 7046897705) (lf 1144026464598868044) (lf 7046897705) (lf 7046897705)) (node (lf 5570617411) (lf 1080983764853276756) (lf 5570617411) (lf 5570617411)) (node (lf 134705812644005) (lf 5534662810227242549260) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1140973581) (lf 3440961) (lf 8191291214212866113584) (lf 1140973581)) (node (lf 105015105904783) (lf 1135033558995271782) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679563) (lf 1022407284762116108) (lf 1679563) (lf 1679563)) (node (lf 1859787) (lf 7969714093854136991758) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 3539313) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 1022405086678351898) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 6936669408524805292054) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6375858191) (lf 1026919677798285319) (lf 6375858191) (lf 6375858191)) (node (lf 1548349) (lf 9298077849736501100602) (lf 1548349) (lf 1548349)) (node (lf 122610245066907) (lf 140752723509296) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985321) (lf 6125039693076896153626) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1187975) (lf 3277077) (lf 8560262115688654241824) (lf 1187975)) (node (lf 1400995) (lf 138547525812308) (lf 1400995) (lf 1400995)) (node (lf 125907571876035) (lf 981902372954128470) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1153009474932572172) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3211601) (lf 7969876246530466807864) (lf 14026940557)) (node (lf 11879702673) (lf 6863008546213539004462) (lf 11879702673) (lf 11879702673)) (node (lf 5436448781) (lf 1022405085873045518) (lf 5436448781) (lf 5436448781)) (node (lf 1974509) (lf 7969849201842958352398) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 1135006070466150452) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385285) (lf 1022418281220735008) (lf 5973385285) (lf 5973385285)) (node (lf 2007219) (lf 7969714098252183502870) (lf 2007219) (lf 2007219))) (node (node (lf 11476983971) (lf 981884783385329718) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9298140900131284402234) (lf 1564735) (lf 1564735)) (node (lf 8389402701) (lf 1022425979681292348) (lf 8389402701) (lf 8389402701)) (node (lf 2056315) (lf 7010591495007622332442) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 8560027928508030550048) (lf 1138821)) (node (lf 56628540203047) (lf 102263641866298) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341871) (lf 1144026463994544204) (lf 8523341871) (lf 8523341871)) (node (lf 139652943790294) (lf 140752723623998) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 9597722763) (lf 3326247) (lf 7010609516003201613862) (lf 9597722763)) (node (lf 12684927117) (lf 1135026961791287386) (lf 12684927117) (lf 12684927117)) (node (lf 14430036163) (lf 9298194960918998990938) (lf 14430036163) (lf 14430036163)) (node (lf 15638257865) (lf 6493929531958414721038) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 8191327249606954909756) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 963865984212058158) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027382927) (lf 1022418280415428628) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 7010483405318030360596) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684894357) (lf 963865986829303854) (lf 12684894357) (lf 12684894357)) (node (lf 101717107974313) (lf 9371864823832450269238) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 7969822184643240591382) (lf 2007269) (lf 2007269)))) (node (node (node (lf 172037) (lf 141304291885296) (lf 7231952427191074488352) (lf 172037)) (node (lf 8486322024707362447494) (lf 112159112298572) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4094107697) (lf 9298194953222417596492) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 1044959922079203408) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3277113) (lf 7674692308155511570480) (lf 13758472331)) (node (lf 34637770711055) (lf 1035953265466703877) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399367) (lf 9372026978707803340900) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 7674539167076483022862) (lf 811051) (lf 811051))) (node (node (lf 118209782161559) (lf 3228009) (lf 1153035866970128452) (lf 118209782161559)) (node (lf 103916265447589) (lf 9371765743541136310324) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 1022418280549646358) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 7231979442191768993812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4228128783) (lf 837768495663366196) (lf 4228128783) (lf 4228128783)) (node (lf 105016045559979) (lf 1144014369366736950) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348821) (lf 1044959919260631078) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7674728322658879438870) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 139271) (lf 3326217) (lf 1153025968949411872) (lf 139271)) (node (lf 15637749927) (lf 8926265428) (lf 15637749927) (lf 15637749927)) (node (lf 13624729795) (lf 126450683084884) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 8190993956846249820172) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3547567) (lf 1153043562209460272) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 1135039056419192944) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663171) (lf 846753702403866636) (lf 1663171) (lf 1663171)) (node (lf 1663147) (lf 1153011674090078222) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3506547) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 1026919677798547508) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 1022418280818081818) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7969687076654419230742) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 1035926879402246196) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 1026922976333430842) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868826) (lf 1022421581366280248) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16443580601) (lf 7010483408616565243930) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1187973) (lf 3211543) (lf 1153049058693939232) (lf 1187973)) (node (lf 12550791339) (lf 117656804655190) (lf 12550791339) (lf 12550791339)) (node (lf 8412634141899923931268) (lf 1080981565830070358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 7674692288364302270476) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 7969930289725995352120) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 9371765740242601426990) (lf 16174686377) (lf 16174686377)) (node (lf 112713566560397) (lf 846754801915494414) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 8191237152325639897102) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404369013426299748362) (lf 3441023) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 100617327796375) (lf 9371972909123995729972) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 1022424878290599968) (lf 5704818709) (lf 5704818709)) (node (lf 2023603) (lf 6936723451720333836310) (lf 2023603) (lf 2023603))) (node (node (lf 1351717) (lf 1035927978779656246) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 1135009369001033786) (lf 8523341883) (lf 8523341883)) (node (lf 1567320846086340684) (lf 972880880249536572) (lf 1567320846086340684) (lf 1567320846086340684)) (node (lf 1007675) (lf 1153024869035114522) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 1153012774809681952) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1035930177937129530) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833775) (lf 981896875395989580) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 1022435875822960708) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476787339) (lf 3457327) (lf 8560145025396877279270) (lf 11476787339)) (node (lf 846773498378748044) (lf 1144034161180262490) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1646665) (lf 9372081016405773746266) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 7231799294908138962958) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 7969876249829001691198) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 9298140893534214635566) (lf 33538930286613) (lf 33538930286613)) (node (lf 13624729743) (lf 1022425976996937748) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 1153009475469443092) (lf 1974385) (lf 1974385))) (node (node (lf 87971266199692) (lf 1026916381478387758) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416639129) (lf 1035927976699134006) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 1022435873675477028) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 7010609507207108591638) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1220741) (lf 3260675) (lf 1153022670414479392) (lf 1220741)) (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 11806195463340117327904) (lf 981902372551442516) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1876069) (lf 1044959922616074328) (lf 1876069) (lf 1876069))) (node (node (lf 1679501) (lf 3440955) (lf 7969849220534656024624) (lf 1679501)) (node (lf 105015240155307) (lf 1135032459483644004) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564270277) (lf 9372081028500401651824) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731))) (node (node (lf 7896026202252887867526) (lf 3359083) (lf 8191327260602071187536) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 8412553066105004310580) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 1022424877619511318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314385) (lf 1153025968144105492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4228079639) (lf 98964972666932) (lf 4228079639) (lf 4228079639)) (node (lf 105015911276699) (lf 9298194941127789690934) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210304249880) (lf 846773493613166640) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781943) (lf 7969930271034297679894) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204817) (lf 3260685) (lf 1153029267484344352) (lf 204817)) (node (lf 12416589993) (lf 125353386082388) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 1135032458745249876) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1153003977374351372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 3260741) (lf 8191201146618365050936) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 1144052852743716988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 1153018271159943182) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393367) (lf 3187075) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 963869282746941492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134467) (lf 1022425977399590938) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 6125039690877872898070) (lf 974899) (lf 974899))) (node (node (lf 6509830169) (lf 1144013270325116980) (lf 6509830169) (lf 6509830169)) (node (lf 139100906021045) (lf 1144016568389894202) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305365) (lf 1044959920468590648) (lf 6510305365) (lf 6510305365)) (node (lf 17248755897) (lf 8191075029336124031002) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1253521) (lf 3408159) (lf 1153018272636338212) (lf 1253521)) (node (lf 11879669925) (lf 1135024762163740677) (lf 11879669925) (lf 11879669925)) (node (lf 1630279) (lf 9298185951520720978006) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1153029266142167052) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3422724115) (lf 3211609) (lf 7231979464182001549372) (lf 3422724115)) (node (lf 3691421747) (lf 9297996778346138517550) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1022425976594284558) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 8191327224318187470862) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111115) (lf 8926167047) (lf 14698111115) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 9372080995515052818484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 1130517866417356832) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1153012774138593302) (lf 1859795) (lf 1859795))) (node (node (lf 88255274414891845003001860) (lf 1135007170581987382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 9371972912422530613306) (lf 516143) (lf 516143)) (node (lf 6510338139) (lf 1044959920737026108) (lf 6510338139) (lf 6510338139)) (node (lf 2056379) (lf 8560145018799807512602) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155659) (lf 1153060609606975676) (lf 8560289133987883630618) (lf 155659)) (node (lf 125906229436579) (lf 1144014369970962486) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705591) (lf 963882476215369804) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087639) (lf 1022424880303865918) (lf 6376087639) (lf 6376087639))) (node (node (lf 1646761) (lf 3227941) (lf 6789194543922755797030) (lf 1646761)) (node (lf 12684976269) (lf 119853210615815) (lf 12684976269) (lf 12684976269)) (node (lf 12027736550504451858438) (lf 1026940568519573594) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282128667113555558440) (lf 5903624714399380570126) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 3359067) (lf 1153025970828460092) (lf 12013707411)) (node (lf 12148170915) (lf 8855355985369596788782) (lf 12148170915) (lf 12148170915)) (node (lf 1062962225558880396) (lf 140752723230734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 5903633724897170210836) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805797013) (lf 819750798618968110) (lf 10805797013) (lf 10805797013)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110882003) (lf 140752723378208) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 7969786155846221561878) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597579) (lf 9445881521099734106302) (lf 7674638256163890004000) (lf 1597579)) (node (lf 100617059360931) (lf 1144016568994218042) (lf 100617059360931) (lf 100617059360931)) (node (lf 139650796011694) (lf 1026932871938179148) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510223393) (lf 1022431477910601798) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3424565) (lf 6936804530807277813808) (lf 1155085)) (node (lf 1062952877964951692) (lf 131950321729632) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436416069) (lf 1144040757645852768) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 8559964868217642598414) (lf 893027) (lf 893027))) (node (node (lf 1237015) (lf 3457381) (lf 7969930293024530235454) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 9298194936729743179822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999913480043151502) (lf 140752723279892) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488242360368) (lf 7969822183543728963604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214813719) (lf 1080959577141149742) (lf 2214813719) (lf 2214813719)) (node (lf 34638710399003) (lf 9298122883533751631926) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 1022418281623388198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 7231979443291280621590) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3547567) (lf 1153024869437767712) (lf 188423)) (node (lf 7046766629) (lf 1135019264605519879) (lf 7046766629) (lf 7046766629)) (node (lf 1441184869865881632) (lf 119853210615892) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 140754334498910) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11745222795) (lf 3350935) (lf 1153029268558086192) (lf 11745222795)) (node (lf 105015240155279) (lf 1080990363466727526) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 7231844330904412749838) (lf 2056431) (lf 2056431))) (node (node (lf 2214797335) (lf 3441009) (lf 1153049062854688862) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 8043699249423435006004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948553) (lf 1044959918186889238) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 1153049057888632852) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4228046863) (lf 98964972765236) (lf 4228046863) (lf 4228046863)) (node (lf 9224227824150619963546) (lf 918836584202731578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 1022435874480783408) (lf 6376087579) (lf 6376087579)) (node (lf 16577798361) (lf 8560289131788860375062) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 598057) (lf 3178773) (lf 8560226086891635212320) (lf 598057)) (node (lf 3959775267) (lf 131950455947348) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115941660810297348) (lf 1135039055815114836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 7231844329804901122060) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940559) (lf 3227975) (lf 8560145035292481929272) (lf 14026940559)) (node (lf 7583703057) (lf 810743596881182766) (lf 7583703057) (lf 7583703057)) (node (lf 42336231399437) (lf 1022398488803180558) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 8191201123528620867598) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 3441021) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091735) (lf 9298140896832749518900) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385299) (lf 1022407286104293408) (lf 5973385299) (lf 5973385299)) (node (lf 2056437) (lf 7231844335302459260950) (lf 2056437) (lf 2056437))) (node (node (lf 11208532131) (lf 918834388467810358) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 981886979791339578) (lf 16980091061) (lf 16980091061)) (node (lf 8389353549) (lf 882808887701962812) (lf 8389353549) (lf 8389353549)) (node (lf 1108019664322756792) (lf 7969786158045244817434) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 548883) (lf 14093884496544902529118) (lf 7010501426313609642016) (lf 548883)) (node (lf 8412526037914533249156) (lf 102263641767994) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 1035940071327039564) (lf 4228309039) (lf 4228309039)) (node (lf 140202699612375) (lf 1130525565012131902) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812045835) (lf 3162407) (lf 7010591501604692099110) (lf 1812045835)) (node (lf 12685025421) (lf 1035947767908483077) (lf 12685025421) (lf 12685025421)) (node (lf 14430052551) (lf 1144034160576036954) (lf 14430052551) (lf 14430052551)) (node (lf 15638257893) (lf 5682272792713718054926) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 3539291) (lf 8191246184813662093372) (lf 14161207443)) (node (lf 12282388627) (lf 1080959575597416494) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 1022407285298987028) (lf 14027415695) (lf 14027415695)) (node (lf 16175194287) (lf 6493947549655459119124) (lf 16175194287) (lf 16175194287))) (node (node (lf 12684845205) (lf 95666437783598) (lf 12684845205) (lf 12684845205)) (node (lf 3825639465) (lf 8486421108292781178934) (lf 3825639465) (lf 3825639465)) (node (lf 135804653084887) (lf 1022418281489170468) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 7010591492808599076886) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002353) (lf 1153018272367902752) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 963882479503720524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228325425) (lf 1144026463994642508) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022435876628267088) (lf 843875) (lf 843875))) (node (node (lf 9731940491) (lf 3473719) (lf 8560118009296671146032) (lf 9731940491)) (node (lf 26941189316623) (lf 139646903238752) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047094345) (lf 9298194966416557129828) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 6789095451536813932558) (lf 909411) (lf 909411))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 1153040264614051902) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 819754093865517108) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071978770662473870) (lf 1022407285433204758) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363537) (lf 7969840197942238478356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214780943) (lf 1144009971924451374) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124558541550600218) (lf 1026920777310273590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 1022421580158320678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 8560145016600784257046) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 3227913) (lf 7969849211738563002400) (lf 1237127)) (node (lf 11342766245) (lf 117656670355540) (lf 11342766245) (lf 11342766245)) (node (lf 13356277955) (lf 1135026961187029076) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 5903597691702104670220) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731791) (lf 3473729) (lf 1153035865627951152) (lf 2214731791)) (node (lf 105015105872015) (lf 1144040757645852677) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980291) (lf 1022408384273760268) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 8191075022739054264334) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 3359091) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 9371864822732938641460) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 1022407285701640218) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818463007429755056) (lf 7010456384819777716246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960982613844508694) (lf 1026919680147488820) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4094124085) (lf 9371864826031473524794) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 140754334122032) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248985305) (lf 6493974574551758274586) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1253511) (lf 3293461) (lf 1153040262600785952) (lf 1253511)) (node (lf 1532075) (lf 139646903238740) (lf 1532075) (lf 1532075)) (node (lf 125907840311491) (lf 9298140915524447191126) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1153011673955860492) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 3244369) (lf 8560172056890246201400) (lf 11879587985)) (node (lf 16174686383) (lf 7527091332868290822190) (lf 16174686383) (lf 16174686383)) (node (lf 5167947789) (lf 1022407284896333838) (lf 5167947789) (lf 5167947789)) (node (lf 16980484325) (lf 8191210130727875624974) (lf 16980484325) (lf 16980484325))) (node (node (lf 3959644179) (lf 3359103) (lf 3959644179) (lf 3959644179)) (node (lf 135802102669463) (lf 1144013269855109172) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852466261) (lf 846764697520144416) (lf 7852466261) (lf 7852466261)) (node (lf 2056439) (lf 8191075027137100775446) (lf 2056439) (lf 2056439))) (node (node (lf 12013854883) (lf 100064484393014) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 1026922976333529146) (lf 4228341815) (lf 4228341815)) (node (lf 8389304397) (lf 1130512370738184252) (lf 8389304397) (lf 8389304397)) (node (lf 1024123) (lf 1153022670011826202) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 1153011675298037792) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1026922978548154426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 963882476886474828) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338137) (lf 140754334236734) (lf 6510338137) (lf 6510338137))) (node (node (lf 10403029131) (lf 3359023) (lf 8560136018197622521894) (lf 10403029131)) (node (lf 15906349221) (lf 1135026961187028999) (lf 15906349221) (lf 15906349221)) (node (lf 15503777987) (lf 9371981937213971415130) (lf 15503777987) (lf 15503777987)) (node (lf 15638257833) (lf 6789077437138304417806) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 3375457) (lf 1153040264479834172) (lf 1220629)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 846758100450377748) (lf 16040845521) (lf 16040845521)) (node (lf 2089199) (lf 7231844334202947633172) (lf 2089199) (lf 2089199))) (node (node (lf 12684894349) (lf 981880385204600878) (lf 12684894349) (lf 12684894349)) (node (lf 101717107974297) (lf 981884780365381686) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 1022424878559035428) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 8191183113528157863958) (lf 2007221) (lf 2007221)))) (node (node (node (lf 303109) (lf 3162371) (lf 7674674284960909033504) (lf 303109)) (node (lf 8486322024707295297670) (lf 112159246516300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4094107681) (lf 9298239989218691383372) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 140752723771472) (lf 1892579) (lf 1892579))) (node (node (lf 1187981) (lf 3326265) (lf 8191201142220318539824) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 1035953267547095140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 8191048001141289992206) (lf 614443) (lf 614443))) (node (node (lf 118209782145171) (lf 3260777) (lf 8191327254005001420868) (lf 118209782145171)) (node (lf 103916265447573) (lf 7527109350565335220276) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395921) (lf 846759199962005526) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347153) (lf 7969849205141493235732) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6375612431) (lf 837768495797583924) (lf 6375612431) (lf 6375612431)) (node (lf 105016045559963) (lf 8855464076158700388406) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 140752723427366) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 7969876227838769135638) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204807) (lf 3178765) (lf 7674728328156437577760) (lf 204807)) (node (lf 11879653541) (lf 9060483156) (lf 11879653541) (lf 11879653541)) (node (lf 14161600707) (lf 131948912312404) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 7231790286609372577804) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473613) (lf 3178821) (lf 1153049059767681072) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1135039056553410672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794251) (lf 1022421578413490188) (lf 1794251) (lf 1794251)) (node (lf 9224444023323630321834) (lf 1153012773601722382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3539315) (lf 5973155865) (lf 5973155865)) (node (lf 93694038668630720082395158) (lf 1080962874132299828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933443) (lf 846761398985261082) (lf 5704933443) (lf 5704933443)) (node (lf 958515) (lf 8191048005539336503318) (lf 958515) (lf 958515))) (node (node (lf 270361) (lf 1080962875541815348) (lf 270361) (lf 270361)) (node (lf 1423205656064114740) (lf 1035930175722389562) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1126021967331803290) (lf 1022424879901212728) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16443449529) (lf 7305631313796454940698) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1253509) (lf 3277079) (lf 7010510435711887654948) (lf 1253509)) (node (lf 11745452171) (lf 1026938371845161046) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 1135024762163822678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 1153024868095590412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3490135) (lf 8191291218610912624696) (lf 1204243)) (node (lf 16174686353) (lf 837765193840148526) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323589) (lf 1022420479036063758) (lf 130306155323589) (lf 130306155323589)) (node (lf 2072813) (lf 1153029266276384782) (lf 2072813) (lf 2072813))) (node (node (lf 12550627475) (lf 3473791) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 9298194940028278063156) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 882793496149786656) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056419) (lf 7010510428015306260502) (lf 2056419) (lf 2056419))) (node (node (lf 55528894308389) (lf 1035927978913873974) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309039) (lf 1144016568389992506) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1022435875286089788) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 7674701303260138422298) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 6789194540624220913696) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1080966174076698682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015844192430) (lf 8412697194487219961932) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018337) (lf 1022439174357893188) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624270987) (lf 3211569) (lf 1153025969352065062) (lf 13624270987)) (node (lf 1062952877965000868) (lf 125353251864672) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 4899528773) (lf 1135032458745249888) (lf 4899528773) (lf 4899528773)) (node (lf 16175145161) (lf 7305586271203111387150) (lf 16175145161) (lf 16175145161))) (node (node (lf 10182981059645284720644) (lf 3539297) (lf 8191237178713918963774) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 1135002771931267118) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966939791) (lf 1022431474555158548) (lf 14966939791) (lf 14966939791)) (node (lf 62129454063665) (lf 7010501419716539875348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103364831690900) (lf 1035923578652311557) (lf 103364831690900) (lf 103364831690900)) (node (lf 12416622761) (lf 1080963973643927606) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1044959919126413348) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7305757412386998288406) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 3293443) (lf 7010609512704666730528) (lf 1351813)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010416) (lf 117654187327572) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 140752723837016) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3473723) (lf 8191210149419573297200) (lf 1171471)) (node (lf 97318524510351) (lf 1144039658604183652) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 138001326563388) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 963870386017198214) (lf 3457387) (lf 1153040265822011472) (lf 963870386017198214)) (node (lf 103915996881045) (lf 8855274923874838855732) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078722576) (lf 1022425977131155478) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314353) (lf 7674728321559367811092) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6375563287) (lf 98961684070407) (lf 6375563287) (lf 6375563287)) (node (lf 105015911211163) (lf 9371981917422762115126) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 1022420481317765168) (lf 14564384969) (lf 14564384969)) (node (lf 16577650871) (lf 8191291199919214952470) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335889) (lf 3293453) (lf 8560181050895361425440) (lf 335889)) (node (lf 15637815465) (lf 126450682986501) (lf 15637815465) (lf 15637815465)) (node (lf 46734412161093) (lf 1144039658134208596) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 8191048000041778364428) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3293509) (lf 8560136028093227171896) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 1144052852877934716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7010591488410552565774) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877015) (lf 3219847) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091763) (lf 9298122882434240004148) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 1022431474957811738) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 1144013269854748679) (lf 6509830161) (lf 6509830161)) (node (lf 1548475) (lf 8043744288718243676218) (lf 1548475) (lf 1548475)) (node (lf 6510305357) (lf 140752723574840) (lf 6510305357) (lf 6510305357)) (node (lf 15638143161) (lf 8560009910810986151962) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1384593) (lf 3490079) (lf 8560118002699601379364) (lf 1384593)) (node (lf 12685025451) (lf 1135024762768031830) (lf 12685025451) (lf 12685025451)) (node (lf 56630687899719) (lf 9298194958719975735382) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 1153035863212032012) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 3227993) (lf 7674701321951836094524) (lf 1812127763)) (node (lf 3959857203) (lf 9371783754641110941742) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027697860) (lf 1022431474152505358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523751535) (lf 1153040261392826382) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698373275) (lf 126452897726469) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 8043618185729653817398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 1022435873407041568) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 6789194535126662774806) (lf 1859763) (lf 1859763))) (node (node (lf 10773348927599102173188) (lf 1135007170716205110) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341871) (lf 9298194943326812946490) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 1130531062436134972) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 1153025968546758682) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p41862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad43fc876f0d8e1d9c38e87470e8a1f8412e80f3098205ac95c8e4b05de0a3c1448ce51b4600cc12392bb0d1624cc4af888503fe07ec18b81e5074636e41b291bf1c2e0ffc4ce52bb894a12ac7168e2500a6010404451ad8ff246b2443c959110d4ae655f8ac301114ad63bb86c70ece1a643a382890ca94ace1e687fb0ff21fb43b786d10ffa1d9c65b8c9117f60fd43048173256a064495c87e30d2232bc38187a12566205c2828973186625942648909117617243b083aca5731fe465b87fd17f60fd455e8abb1c2e1fe436986c70ffa1094211839b073a0d94177874b0e8e0b6434f92b781ce022295ac7fd17f61fec64881731ac94ace2a18c9f0bbe30ca958d155087d4abe0b58088a55b0bbc38782daa5570ebc94f85c8a5530e1c1bf810b02ba04ea953c7fb0e2e135c41587730ba54a1e3fd85d70baa1b2494352a5a4fe176436b85630ac209c4951c26d005d457e1ef915ea5430c4c188922aa4771fe438c923aa53f230c46a890ea53b1fe43da8711104d0d763d5835ca53703bc0f048f592b623d294cc16b04ba4a5e0798088a52b23544615293915e24be4a5892ea3fb1ae48fe88bea3f31fd420391f8a5231264337528f92de22e4946c7f110221d741d5528ba3222582944c72305c20b5a943c77310554a163fa83ef23f14a0e91086d6a5031e84381880ea4ff1b343be85d886bb04b41ae527d8cf61c8a93dc5430a5149e625f8088a4ef1ff48a783c922a20c44189923090f7257443d5275a3ce01a28a7c7fd0daa09e413d914ea4e71bac3a252718dfe203a937c93f0d7149b63858824a4d71bb4934c4d7248d499e38782d6a4cb1edc41252638fde1e8c409522d8ffa1e041888313245a176a930c7fd0baa1e041e548419082258a92fc787109321244b08800a4bb09d436b525b8ffa09d420d871907861dd441552558df2495292cc8c90885495e13783df24ab02f4151490792e2241a40ac7f11029494e24c914aa4a3258c4b288caa49f1c348e4491b8f4a204a422c845123549360858140a49716d42c245af8f7e0e1a2d4c5af0ee616a2924c7070fe21e942088810a48f1c3436b524589b213540175243a3da49063f887a10e062042331c62f0cc548fe31b871309321eec33b523d899a486291dc41b104d48e620e8826a46f09541278654a46b18dc31d8230927b1ae44b0897112792436422890ca42f1ff490b523392ca2422918c4dd245948be0518181245b136c017522b89a6133c017518da31a2422914c783244f028c22c8113005d489633d8660a44748144ba52218c7218ec017521f8a6214aa90ec96312ca251290dd1531285486637c91c8a42f0f8c40552158dfe484e3f88810a4230f7c14f520f84ea0b6a906c6350de64722905c0bd054147b68f8896e90871fc440b8975108622b44b988411176099418091ed0756482621a8358a40f226c902c95b1259480e13282b6a4030f7c1e151ff81d60be28f6c81723da0ada8fec94b127d47ee05e82a4a3f30c041d551f784ca0c041d851f582be04e2407c7f1101d47ce13282e3056d47c64b88960a3df252c44e51ed913a252c4bb51eb845e1c5411951e9820604928f3c94110a119961878783021e0e02162c0510cca0b1411851e5807e093c0f3820e86970d9c1d1434186821db41a551e380a20944160822e820f04240838782a3c30c141e151df82721efc09d51dd86060e028a5c7bd2295476e3ba87810b4d163e2c3858f0f05476608985cd0ac9475e8eb906d095e418a8ebc4b1095a419a8eac03d02c602222cfc6690972167a8e9c6370cd61b5a8e8c7970689473e028826b04da08c28e6c251049e0a7a8e5c6f10dd61a8a8e4c7fd04de1b5a8e3c16b098a46fa8e2c4cd0dad167e028859ea3870d94160841ea383092c123900ca37f01441298088a37b107c38c8422a377173c36b51b984d61be48dbc4d10dad167e119802d093516662cf85990f0546d602984b9011146ce83a871f20d146c678e881f1e3546be815881f205d46b63fe8422a35718dc3fc87b50f0546a61d191a78f2e0d228d2c18703160d228d1c193032e0d228d0c95f11094676127919ca33f059c0f0519d80a2079c119502da0a60b04816519b85820144128823491c725744715199898602224a7c961109222e44a783ab0d6a1d8a8cbc6a70d5a1d8c1d5895312b622f28cac07d0b85464e38d852ea32325c445c518f8fe20c043d283b122d220428c6c84112e545368a685daa3170e2c2205189860a0d228c3c7f70dee0fac3c98804a30b18d432951838f7e1e0a8c0c7fb09a217628adc7fb22b545b63fb86f509a2202c3b585d898c345b463091791971234e4bd8443108f211c469517f897a1f828bec173076145ee09681cea2f31e4c3fb86f7101545de237802ea2eb082404451738ff6156c30684d70ba545c63fd855b0c1a135c2ed516f8ffa09bc1e4516d87d6318465c516b8fe245aa8b2c7f122ca21244b09161117621044b9916b902620543a886a5100145861d6875722c145a64b9916792ca22ea8b2c7f1117225bc1d6875d1025458e17f83aa98c317ac6305161875e1ab4400515f84de0f1a8aec30b084d456e26b855b0bb5456622784b30f2a11da8abc7f302e60eba8aac8c922a725c44b751518bb21e041e4514f8bb245362b08563005d452e31b8715045a19da8a4c7b91055) (q (ReplayFast.packedGroup 6 0x40d601e80411e2e0c7c81a530992e2248432186e3148a4c1e2668502a60b0ffc95f87ad15b9225e4b88896a60700f401d803f05420a9c131826f079a28843fa9285075627f417d82ff13b24c061cc8346a5b30a84153826304de0f3451087f505fe0eac45c89711242190c37192d8a5ff08ec6da52e3a5c601a2720d2fb1c814bf603492e301594bee03b807503c14be618f832108794bde01f804121094bc61ef8a20910b00ec01f826f11094bbe28786d6a5b3150c52252bf87da0ffc56e92b58e16209a720ca690082287455d870d0e8a150c5228aab08c201040ed905c9c7300ec01f87470d960a82716c70f05de1d1a712c7090ce1368e1f68389083210741cc8a21135227643fa826505fe0f3c21e83ab1a5346444644a1d8c6a2872672c30b06fd28763ca86990ca522161ef82a48fdb1b4c3f68885007e00ec6948ce5007601043688503143a2912694c885007601043fd86d11a52140c50e8a310bca28a2694c885007600fc3f686d319cb1d041504a8d9296249a50ece391c4a13ac67248ff8ff21ff416384248cbf1c0c32f484f92b2213c034453f8a7e4afc03448858ece1dbc95a87ed0d421b1c442874b151a2874348871d1c72362447f87df1c8202242e0815f02ca34a49788e2d094200d46a580471bc2054c71c80dd0d8e1d2c17792ef03c64b646d18245063e4b0e03492c303f14b666f0828925b14bd63c386e10c5a0d1c1a281f5079a4bce3228801124a256c4b352f1893600b417792ef9bc21fe43bd876f0ffa08c41c1842125bf10c470b4e4181ca0bcc7208d08a5b310dc7024e418ff21ff40da84251c2d23fe71c87670ede28746c480dd0fca390425681550c5214fc477895911fe16f42dd857b25b2126c227856d1c494b6636886c71c5a16046a5815d0112039429452c982ba02226dcc2c10461287654589950fc921ce4ae8872932b059c50e495192ca25443b14885910a1fb495a92df0ede1d9c96c87e50e821a44350863d1b9e39044ca808923aa050c1d0816702ba0e746948d891a9600d407c80db008e36e4964823323ca00b46d1847704863894254857310a321440344db98ff21ff421084331c2d26567208dcf0ef21dbc36986c7009e013402880531a9634246dc82d91c5a16b4157858113294bb6972811b25d723f4434c95f10d14ba62f28c8ea5bf4ad444287ed25b203b4078854d25bd4b9e2f38c2ea5cb12a42de52df8c7a39046c492df19c94b8e42c884ca5bf11ec712856d09de189460552d98e821f7c96c80f11bc24b7c6e752db8bc24b6a96cc7df0e821a8496c52e18bce178451b52d99bc2373c96c808902d24b7e21d8d88a5bb311c2f78c1ca5b7179c2f28c0aa5b31b1c02686d300a20b64027876f0ef60e0c6f08dcf1a9634246dc8353055e262296bd2d725b230b42f18c58a5b317742ef8c12a5af323461185e9189d4b5624d852ea5a70fbc5e252d185fe0c0459952cf86b625d4456c95b11594b363c792cb92b6254e4a9876290c7257443152c98ff21b4c36387fd2567108c16b4e4b87ea0fec5c24dff8f421c0c29585290bee11f440b92230cbd37be49788be9b5b1fe43fd8614951b1b443638a1890b3257c42c4a8b82d2287607780889433013402985288fdb221495a87770ede1b1c3b387470e8a1f8c545825d01e61fb450e8089237e014c3388a1915991fb63f68a1d807e01047258da30c7e38923f6c0f30ece1dbc3f1825d05c22a2c04491bf0d8e1ddc3b7867100a61e1c37087670fc60e243fc87ed0ffa286450e8ad307a20fd421f9251100128667258db90cba38b2442d2b50eee1dbc3638767110a2a3450c86990e8e1d1432987e30caa09740798041011246fc6d687fd1c0a0f541e8820d136d36b636387770ede19c402987fd159a288c6d683cf041a276a6d6cdff1b5a19746f74a19a56a1b1c9598a1904ba1a843a352b58ede1b1c3b3869f0e8a2af626087e094332a3444286d30d8e4ad43a58a1915762af404480ed054528663fe8e051b9e0f4421c8a19142e362495dc0f101114ad654688850ffa4ad470283d11432285c95e52b5951a2aec55e92bca5672a34442876f0ece1f8c350869f1c0a378421b84351b12373c3a092ba967b02dc1514a8d910a1dbc3fe87671516381454687e51bc205a421b8d88951b1a641d08a8d17f60f3c5b94a8d87421a641ea83d116792a2e3b787670fc205ac3f148858ede1d9c44287e5151a2a2c0b48d8895172a343b3876f110a1f8c34f86a1256a4acc6c48a8b25771b44363874b257603bc9664a8d8ece1dbc44287e30d3e1a8495a92b30d8e378454692c90e964aec36886c725964b3604491b5009a14a2965c0eb19ca38e43fd86d10a0a13b460f85e5181935966b281a71a954b263a0843b1b9d2a2e3fd92c90ff617942a48a8a951b1d9c3b788850fc61a7c3f292b525661fec03b81651a522a342a1847b1c4a15d4964cc530bc23122546c7fb1c72189c64385e518a52a2e5468a8b01114b1e54f8aa101114b1603481fb258746844264885910a1f7c72092b525664b0c6c492c5258e178462952c78ff63122962c571032a34a2961ce410ff64b0c31285e5190d2146428811b128221b28f3c5bd00d2479c48052c39c82189462952bfa57e213a960c8ff257f256447752bd85ee022295dce390da2010401d85031c4a33942758a38910b) (ReplayFast.packedGroup 6 0x85480e81db138d26c601e803f136239be3cb930c864f010450e87b31302272c4ee86e10f0e4ad419383ed1cde4bec4964e6f8e161ecc93686910cde14443a2492d936a0f4400a807500d603244c287ef003201e411889c703b62004769896312ca232c80e82af0885000618c8041143a01ac00c8079000208bc44e892d1cde3c827a3d15508813c864068077062e01e41d184210f160f548478e41071643a2737c077062e01e41d1878b07aa39bc4ce898713421b841fd893e9cdf0f543c583ff1c820e2c1ef90e09c8327cc4fa86e1127d24b6035807900320004117889d00ee0c5c1d187ed110a38e45018421135a2b441fb892c9c731eb420f92b4926b0994942492784ca458a44ec6910f5e3892000d2fb0001226e13f86d680031ecc18c87ef008228743f68001133a0f5444d8abf07fe22744428a16913b1c1c0208a1d04ca0bfc1d588bf1186252c46a889d12f6490455b86911c4a212445cc21105c20ada44dc3d50fde00f401f926d256a0c9c2fb83ed142e099417f83ab117225c44648a9f03b646c4220831f202d212634887090e8d0c9e20c92b480030c644248885064e423c370862d0f161fbc01e803b006200fc020871d07aa474c80b90851e4239bc400814d01aa25a44b1894b12ca249c46586450cf212ac71c82e1087e0e3c34489351272256448a885b10a602a40008068864f1fb418c8849110a1ecc44d92b5135a28941ea83f1064d226e1f687ed0632212444287b307aa0c9c93683d50dc218b43c587ef113619e4979489b89ca1c2c71c874504fe143436b43278dc218b43c587ef135a289413282ff075622e44b88921114a191c193857514dd212618c87ed10921ecc95a86e10f161fbc1ea889b1e8e39043488ad11342286c1ff870723e3099481ac80123e24a3a720c3d50082390484791fc9c8338e495a8041135a28941f88e4104fe40d488251fda26618fc890489b87aa1ecc95a86e10f163d1c8e989ad144a226c1f88e390cf213828e9c93f211f0ffc1fa898a91370f54370862d0fde01044d68a2507e2226c270827f206b18fc87e4f47861609bc9004f41880224fa79fc605101d212618c86e10f161fbc1f68f3f0d223d044d083d5110a212450d4f419e7e19e41f683190dc21ecc3c5803d00761fb41ea893f110a13849368f4103393d0e0ed84409e83005c00a86110309139601e803b03491386370862d0f161fbc01d8041144a13844d6826505fe0eac26388b912e2248432184e50a0e292a79fc3191e8218fc71c82e107da1b8401e83d50f161fbc79f8f469093099417f83ab109222e27a0ce3905c20fb4370803d00820f543c587ef1e863cfe400831f1ceb25b4423843e9c832b44384866f1c4a474c2858744927f1fbc92188009137138426392468d7315cc97644e78b121e0a270ca25135a099417f83ab0e0a47f218cd2f706321dc47208691159619e40208a1d157618b43f689a9257e226c4ec89a90e0a1b343678679007600fc02082a1054a1d041e68503148a4bc4371878f0c5a1fd413282ff075622e445f89711296248449f86430d72139c2708cdc86334bdc18c4e57862a1e0a4c0c79726010c6618c8041143a2aec7208679135218b43488acb0fda4c1444d89d90f1e00ec01f888514421fd413282ff079e0eac45c8971124219143718a451302368e15086d50a0d26060208e4100761d04284492d842a0e2c84743198082287455d862d1c8219e43488acb0fda26a49828319113726a43828797260227f43d482150cc224ac496896512b622ec44d930286331fb44d493051c821a4456587050cf2010450e8abb0c5a276418c89fd0f5208543308641a5264c2a18cc041143a2aec4ec878f0fda26a49828e410cf218b401d803f110a28843fa826505fe0f3c1d588b912e2248418c82a10daa141c52286e3206a190a18cc7ed13524c1451087f504ca27641e782ff075622fc4a5893f113a22e44b888c90082287455d81f70f1e39043488acb0e0a01e4035801904620c640ea86790c5a00ec170872d0e824be415c843d07120e444c093090c8239d24c0c7ed13524c1451087f504ca27641e782ff075622e44b889210082287455d878f1c8219e43168981007a00ec01887d31b46190c7a08e571e7e1b8c25680cd25f90c6697b8318a61b0c141ed8348a5ef00ec01f82ef04d60a8218cc3191b464bda981d303135200ec01f82e1056e098c13282a507b22882985c2fd07160d62983c6cb0e9539d635c84c70a061b5c522827f09ce138473a50a3a3de22fa81ac46114d10c6618c8da38082287455d8a6908c229146bbc0410076254e2a1930686331fb44d4930500f201ac7208691003208c45658041143a2aec81a90a306321c343a5431993520b844a9930106321e3c4ec495380824c2c4fe43198cf218b401e80410f664c044ec9309261a3c5c6bb90491b464be418c835f15ba23343c187a112b615444a95309a6021ecc3f289d90c5a00ec020930f05f60c2c51087f504ca0f3c1d5930911714c3e03b801700d61e0c1c1858b02754b6604680a9095a4b8a851d03500f201ac7208691003208c44d48acb0082287455d90a3042a27f498089d90f1e4b644d450359c821e5c3ea89d9206a4c360ed8aaaa5b31fb49828e410cf2010450e8abb0c5a00ec01f874125b14c2e10a90a2a60300f401f83032601))) (q (ReplayFast.packedGroup 6 0x36e631a92428fd7006c3f54995a06a4aa24b8c7fb22991aa6354919692cb1fbc8b046538c6a194a4afc7fd22a125763fa917c92b7101c8c749598fe2497a4abc62f25f125563d891fc92971fe491c49278fea249a32fc62f0cbd25260288db8928309744ca434b82ba0d2a49dc6f923f524de20191f692371fc448d49298b0e47621d7c7f5075d190e3168642823300d408c41fb806e07ea0fec03703f907e601b81f888d300e4234446580721192231c03908c5119e01c8466815300cc05440ab806602aa056c033015904be023812e823b00d408e40c3808a030a10cc0490431086e024821a842f012410b421f8092087a08fc035023d11ae01c846a83ff00dc0ff421d8092087208dc0350235120e0258482890b012c242448180961202244c04b0911121e025848690271fc440946618c5e1982491c965124524764b88928915325c445440139282004a46ec94111b922264a0888890bb250442e48e7928224da41dc9591075236e4ac88da90d7256443548d592b2239a440c8d5110123de48e88f690ff247443f4939929649ba492c94b1291229e4ad88a691e7256c479491392b62492463c8c71225238646388e0922b231c49d4905918e2412478c8c711e123ae46388ea9223245449c48a3922a228a449c9151125222e48a888a9073257c41c48d992be2442447c95f11b120de4ae883690ab2574447476392ae1d8a429c9550ec501a642a8068909b214c034484b909a01a241ec84b00d1004e41e8012907f20fc009483b9076004a41cc83900254c4e0fa86469187230c46a897b102d489637e862f24492426304840d02e60eb43b087f1075e1adc3ae86b3102e25cc4b289090b910eae3fa83aa87631fd41d843ad8fea0eb240bc7f1102d17263f985c88c8b18b432246478c5a191a790c6ed1e4147d602791f4925b1fe44964e258c6e38928b1c54322c5405e3759016a4af1be492b47ed8fee1fb28afc7fd22bd4ab613592aca4db1fe493652a78c224a9a932c7f924c9477e02791de858b094416251eb80a247aa91bc635246d47a601e91e8a49b013c92651e18ffa47822cfc2550b3d08be028822e84630144118423380a208ca11bc051046d126e029849a90531fe441448278ff2209a412c7f9104920ae3fc882aa2931fe48a4423580a208d22ebc7fb0bad17563fd85d487971ff41e545db8ff6176a2e9c7fb0ba517663fd85d8900f1fdc40341f38c7607ca22dc63908b519de31b86768277013c09d413d809e04f20a0c04f028104fe027813e819301340644125807a049209cc04f0271195631a86548caf18d432b46758c6e19d2339c6370ce519c631b86708cdf18dc337420f807e083a23ac04108e911ce020847288f3010423c4477808211da23dc04108f50f0e3fe83c2878b1ff41e243c78ffa0f1a1e4c7fd0791196631a865890171fdc40548098fee2022402c7f71009200e3fb8802a0ef00fc83b4a1d8dce287297bc6ed25ed49fe3fd927ea46b014491a51598082456292fc4150c16497a41bc83700254c46250853e813b032404e809f0dad4c3e24d863908ae1e0a984c783022a4c02982c6cf04f609e43c193038aba157c01753018d9e4c0235cc15100721ae2980c6cd014a488297dd04721c210ec85c52f98e061982979c26b01ce03b416c919d05414bb63b487710fc14b5613a841705b54afe026805105b1227631b822d11394ad63ca86350caa1f8c12c91b0a5271e5434c87e0a523180c3048c8ca51f1ec438686370d224a4292fc7050f42205a921c63b0d9e083c1504f2185ee3c8291dc7a10f4631fa900cef3055e427a842c39d210947f61ce81350705194e3ca917f0ca5426e09a909a8fd7009c26c92d48fd31fa43b287eaa3e3057c0ae87e4a3a71dd43b691b18fc21f8c0b583a2a2c71c348aac4cd0a55426e2e085a8a10b0e6c044507780e2007c1075035809e01441c350178e1a150c3a54f218e1a15243a54e6f8e1a1a7c2a387449c8318bc38287a9042a19826f7c7ef2069274e50485ef141925be3c386e110031fbc40049638c6e2272496c7ad256922ee1fd83f513c513863d6923a80034bdc0004319a1023ccc18f90e080030c640208a1d0fda000444284e10ee218dc45d841f256a37bc8478e14917701dc03a8981139626144da86e10f0e0fc40f0892c89c3000403b807509c207844cc881183b6361a270c31907aa221400087710c6e010450e803f0fda204495a88bb15a228941f88d951c0e2afc31f84e091770ffc70a481180021b3c01f803b110a0c641ea82a105c21e2c3f78041143a00f41f68d271b420c7c21f88cb12ca258c45d8801124e1b8450b4327807a00fc68c8d93063e374a035c03b007e0a92000c319008228743f68001064e2214406806b003201e48478e41130208bc210889d213e20444ce898b13421b843c383d1127d204640883d1143608544f148118e0e1fbc4e987a5042a204455b896f0dc2497a720d08f0fde272c4c289b50dc21e1c38383d123e138e61ec803d007e1e5c8c449d393e61e1c720432793a601ac03c8019064e08bc44e8041143a38e46f7c06b00f20064117803f0082280c4d68abf15a2108451283f70c5a1c143d48215213641dc1e882650c7e4a146f7866093a701dc03a81e1064e00f401f89d31cde26124e9c06b00f20064117889d007a00fc4d88e6f13a6) (q (ReplayFast.packedGroup 6 0x2154441883d0d0607eaa4bd4971105534623188e110c14d3626184c1010e02149a654cf81e6153aa66c0870106170aa65c4f30a9d503e041940ea99352f408d54c782d20782a62c2f904ba097c3f454c384ba0be28aac71722a9530635d86c90a094c8e37c9322a97f02140f054bd91c221c2a5dd1912973232422054b7832e0a828a3c71f228d4b1601b867f0cf64b12a5ac0ef05f252ce04181e0a963129442754af810e0be2a56d18b24a252ae36e878b29530f5440054a78606515aa52c7bd0e2a08b433854a3924a233aa50c6c10daa0a7aa4fc6f709f71e6c40544f389e613ec36b4385848a00dc023814924e90df61c2877506f952760a880f90b0204baa4dc4cd0a09526637c8506a92f215410c549582221e0aa49c0f90235524643588a0a91f07ac107486f8c9a083a42fc06500c2019c0fc888b10de217ca46c119000e02a2a45c5950275522637894878f2a1952a42c57b0b85520e1b783630f0552061ba8782a8ff504c08d547d8c9e11daa3dc0fb023551e6434811aa8ef001c055547583fa51ce10d947190aa220aa37c88b10dd51b61a981e5043551ae22791fb0d1e11daa34c85910c9519e37986d7050a1952a32c08d01854a368a991912519518e3bf877107051d663ac875f28c3484ca2fd16907555176137939307be0c1418882a3054a516e12b820ea83f4914a0f545985fa0e2c19154578f660dfaa2ac0ef233d49e602092788a7f12b431480dd0a7d514ea298c550bc2312aa29c5eb0bca3222a28c55b0b55513e3ae83aaa89b08f410e544b86ca0b3c21354498e0e09946f754478ae2046aa22c0e5058e23fc04e544391162132a20c367027d50fe42689110d1550f698185aaa8771e8492092230cbd50e63ba87810b5550de08a802ea86b099415c5433812a03228fdc4b323f550c60f281f8a85f1e2c5b1542d808200ec281542b86ca0b049415429860a4e4aa13c7fd0616460aa12c26f078d5036185940ca847056c09f54218e2608ac33b541f8e261b5aa0ec707102d506e0dd8ec4a833229c192540787f2501aa0bc275278516162a98584a82b1b8c9e4541390ba21b2a08c2ff079e0eb2a07c07d05f1503620b940b84ea0f2aa04c4570ac9501693a9404a80f04b43d593f8a80b24042dc5403905a4ffaa00d30507854ffe1f18806a7ab1ecc9ea53fd821604ea9fdc30b08324fca9fcc38b05fa0d6a9fbc39927b54fd618593f384de0f7c1e153f1825a0d6a9f7c1db22f525961e88964a7db107c41353eb86161e0a9eac79727a94fa638987bb093219ba9f3c41312354f9635b83b0882b105440953e382e6103440a88130d661d741d853e1882a4f729efc3d3124d4f763838814a7b70c0c8e853d98f3620124a5c7b90e32252a9ebc30d04614f561cc87e4a7a70c0c1cc8342a7a309ac15153cf84d60b6a9e6c0d501594f2e38c841b10554f262308646a78f08341a453c587b60c149bb93aca7870f6c8f053ad87b64eb29e0c305260a47828c5c3d523154efe1dc8782a77b491436b532d8f3a4cb29b6c71326d94eee378879d23094d863ca9360a773025401753b78c9e1a8a9dac7af0ced4ece0ac8138a763083432a53afa44639029d6c30507894eae2028c02a75309ec1e353a78cf219c29d2c1a703563eaa9d1c2e124ad0d76180835c90a7214c2c253a1825a1eac925c55324954e7e36a82a2a73b0c041d6539b82be04fa941c2530469060e0c18181077e4a0a914c81d103248a48e453998d6e17229cbc07d0a9d4e561828344a7270f7c8b74efd9f8606bc77e5391852e1b5a9c7c15b02714e36434884aa71708349c4c6f30cb149de0bf9276a6bf13449b24b91a6be2e429c3c17f23014e1637b9380a5fb1c6c36b4b9197624bf45e08b9f0bd22e449c1c6f527030fac405537f876e108a9bec26f07854dee1828782a6f30fcc47b5377879209d42135375899a4d929b9c26f23c14dc6101829ea6df13442e953618f5e4d829b6c4990a494dae389876b0eca126433787d30b4d4da62298472a6cf1ed43888824a6bf4bf49af53658df202f428253638f224b2a9b0c68f26b14d7e3c98bc0a6b319bc33a86bb0e2a48dc9ac822ea6bb47b4400535b8e2a19ba9acc1e70ca94d5e17f83d311ef200494583ac90a723dc4295355880220529a9c1a71f614d4612a822ea69f058c1d1534d8fc24d2e3cb83a2a69323840345347813a14a2830d06f20c216047b953458d36194a238c6f108e246129a1c7f1081a0bfc40b934192a225ca992c6ef26494cfe04d80c8a67b042c99dc15d02714ce613086a2900f1e4c403533787b60f2299ac25d07454cce4268893042d4cc616d82dd04e608ca997c2750785230e20688c31211490e3719242a65b08341a1532b804e0322994c12f264f21cc41e53258f324612991c26b0dad4c863cc86ef10054c7e38c931d8f5a209298dc71924c94c6631a826b262f1bcc36b531589ae174a988c6f510114bf65d885eb173d4be676981b11d514bd63db861323ed4bce3c987e2a557097c35152a9821604e2952c5a90b4e157c09c526f8ab6174a92fc7931005490e2308642a47309941d851fd8f5a47da293c6c90a4d47ee227849aa3ef1c5c41251d9906e20f26ffc7f11bfd465e0259310a31f00cc97e517d8fde4bd28b0c7fb254945463fa92aa9087102c421409d809a02728a6c2ed25e5) (ReplayFast.packedGroup 6 0xce4adc55998e3e5662acec4b72b3956f63a09338ab7734742c08d0aab7318d431d8ef6914b464445255b78c7e35d2adac04b008e34faad9c7710efa16b428885aaab6315d45aa55af8ee21dfc31b863b046608c420e8380ab2356bcac88d7eab5f189c3128e2eab5b18d431d825b041d56ae71185731c7d56a66ba85731afd569e17b874aab4b18d431c8476ab4701d403f80ed01e636e2ad0c6350c6e4ce49558ed4ab37566c6b4559f92222132acec6370c72163424d559b8cba35e2accc2af114519063d483f71c82085432055979c7e38dc3148d86ab2b19ec724559386a634b2ac8c6231af53a3601e8e8cab1f367c692831f1bb9563625d8476ab1718d431b8c5f18d219ec632558992e6459c1d655879bba10ec6e555859b1e18fc6eb557f82d6022412e957eab07479416b557f84b20a829d8c7710efe18dc31d808302d63bfe1188382957b1dc43b484c315793be625a852e9def09641074ed59b0e377c21d8dcc9d1b041404b92209a0f18d431b8a6b810a020c3514a5b87d627363cc880a937f05f40bc802e92fb1e749d8479b814604440c24059808e0164754466d83de0c52335d1e5023b1bcc8c240598cda1e5c0248ed700b20dac771866d00963be48f48e8d023a3bfc8ac87950fa63bdc8f289cd1e0904768f48e8d00923b5c02c836b1dc619b43358573023a3bda335c0491dae26fc18f8ed50f2a479208ec66d0096456477c40598cda012c77c805922b23bda02cd57f1d1a341c0258ef90cd6165477f85a11e0615ec33680491dae15cc4be8059137e047452d863d23ca3b5431f831f1e0a1f54771411d809e187c30e8ed31df6056c0788089237e093c771831f1da901662b9857b000a000c02b8059062e1e6c08e8a6b10da21c446e890508c617b42db557f8cda55ee3cb91e8aaeb113c23b4d0780963be433585951dfe1684781857b00923b5c24984b9096a12cc8ce8f051df63bdc76a861d0c7e15b452dc00500ae01642db846711ba2402335c66d00923b5c0258ef90b3e3c146838eff14b60214043813d0052040c335823294b7341c77f804b1df2012476b859f1e0a0504336804b1df200ac0148103093619ae746804b1df2012476b866b0eca1e5c8ac87952aea3bdc76a85730c7e296a683c04b1df2012476b859f1e0a19b40af813d02061e5c8ac87d70f2a3a3477b8ee323ca273676a831f0c7e2732336c0491dae012c77c8d091a0e55ec0af8595096e55fc09e802b29e619b424d557f809e0dec1ba836b0fc619a4987557d89ae14aaabdd57b1da6056c0248ed700963be46848d072afa55fc3369581a9e604e2abfc0491dae012c77c8d091a0e4e3c0158029021a08cc2d28087093555f6abd8ed302b6012476b804b1df23424683837706f60dd41b586650b4a04eaabdc0491dae012c77c8d091a0e55f42d2957b2afe0ddc1b58ef308623b8aabfc04b1df2341cabe8d0900923b5c33694f3028216962ce85a50f0555f60248ed72afa012c77c837503de55dc119557d84a2094c76e843b1dc555ee0248ed700963be4abe859f2af605743f4557d86f60dac3f2557b827a167c01487e92af3094c11955778cd219b43f05481a3be520409c51e982b247a2abac20f23ca096c33843c3862209e41e155738cee4d4433755718de211bc32c556f8df20a92ab6c0eb01e6140aab5c7c50fa21e0aab4c0e3267d1cee39d87330dad48b63c0922caacf15642e4556588324522ab1c7a524255586014820eaabf1c24348874487bb1ba41ee93d8901f1ecc1c0474fa6ba203a3a6c74f0d761d32aaed27f0dad556e0e38ec2aab3056c09d514f8f0217348a783caa58b091c96255578c1e20aaaaad027209a10bc81b5553825a3dbaaa8c15d027d553e4b489250e4148b62ed84dd245955362ad85a6aa9712643dd85a69e7f1e8c79f554990822002aa3c7b32a8b1ff49f55543a52a25ec909554189ae1492a9fc3fb242554f612580d701520ba442c889eaa770c240838348aa73484c35983aaaa6f1eec337553586160f0a8bfc47b097e45faa99c4bf08f554c634787e6aa5f34a421f552d8ff21ee4a95c3030f0554a637f86df0a6a1c82a93c67905c21c8aa92c7bd0f05548e0f3822eaa43134426d8474aa3f104c8bd551d825a3dcaa8dc20d0de60a7a491c923128954660b4951781e20782a8ac30902420d12a89c6f109fe141c8c280ed0d3a1a6c0445511854e0a8c1018271005d543e33d8642aa1b1dcc3f3550b824e0e02a84c7b307324772a83c78b07a62002989c45d262554160b285c2aa0705fc2ad9180a7631bcc9d853c18ffa4f02630cc6119455406a7d815f027647d42c5837329f153fe3508001011153f62a780e70a5d53ee086810f29f31f4c3e38782a9ef0ad410b54f5863e07e2a79c10f021a1e0aa78c4cd0e364c8aa77c029004a038c0ad80c9044e04e2a45c15f291553b635d86c90a0553ae9da86a28a1314243608500a9d30c1c18683a2a9cf0c4413c83c8a97b127c225811b297a118aa72c65d0431538e32e8219090e23ac44a51c588ee11cc37891c4a9c3215410b94df85520322a6ec03301b220f2324c64909ee11d2a6dc6c30daa1412a6cc3390249535e3ce8658a39712e433491cb238914b647588788a4f149c29654d58e2220aa451c84d11460ba2a69c3ff07e20fdc5c352c5809200dc0f292c50432)))) (q (q (ReplayFast.packedGroup 6 0x1b6c36e8c5314b63162b7ed32309ea0a82329c65317a609bc3fe93ff18b21b843728c53181618d4b6552eb82a24baa951c0bd0c6a13448b085070dae05e40be846f25454ad61f8952f2c29194eb848b532dfa316c4188652905f0bbc9e846538db25c245a996fd18b620bc62c86e118a6295c52a870b0f5a1a643ca96590ca61f8c95a970d85ee4212b84d7092e174b7462c570987ca295c52a86e10dca314cab88c0a905f0fac4178808adfb0bfc1e796fca4db1eb49365707a3220eaaab8c79d041a24ecab8827104da00bc184812106915c161f589cca7b30f9c9ec56fd87ea1a9436c86ad07565c0445f87a50f4247bc5cc8c5512c622741088b0d056e5bf41708c5910662122b81d6690cdd4ffe41993feae031a943569460adff1ef433b40f5830e063407a56fd8e0e0ffc13283d1251a25844b78c532dfa1e843d18c55187e1a3c9f456fd87a20ffc3838265251a25844b78c53242625cc8b3961507562d4c3ab88010dba315cb7dc69912f94abe12e92aeadf3165c09e51e386ca478ab4dc4732d3611dab7bc4ad01be20f2b7ac58101fe04bab79c71b267d5bc6120863f2ddf07940fd56ed810e020438d96eb8e1a0be2b74c6c10a555b9e38d8528adcb193c107544781f60544a2356e382ae213ab70c6ed0e91118e0ab85bc800b00e446d884f000a118ab6fc0e5267d5b7642c969cadb70b3436b56d98d761b2c14f56d7808203b427c8089004211d28ccc25f23315b5605180a10dad5b4e26f9668ada303c42a756cf860e00bab66c0f103495b2e38684cd0dd61b5a0c0c181005d4aee0ad92baa4db20c4936537b8ffa4deab64c30706124912b63d39323925b160bd817724415b0e37584cd22c65b0615f96bf81ca027290ed21d0e495af6171872285bb1dac3b987e485ab0b7436582d485731c0415c49cd8dde2732b5dc97b10295ae64b991672739547e305951e8a03140428286f12ae95ade185932eaa1f1b6ca8756b5ac024ff42ec56b38ab6183c2e9551fa7ce547c43f8978ad631db41c056af8dba541ab56c26512b5594e2259652a9270514a4956438b4204ea005c00b2c855aae0ae836702715aa6239966908a21492b48c0d92d215a9e42c88ec988318fc62054e381920aa4a7156a5ab3e1a1ab51d635093552560899494ad4313b4b4ec08d2d395a0e15a9682ad3f020c03f81e0ad3b0334055569b8de21952b4cc1e5042d5a5e2608088ad2b12dc04456938f961f5c0835691811e02ac430968f91e214eab46d2752d1724042dd568991d601a2b43c4bb09f211cab42c10b03355a0e32e821cad031f3c3e194f2acff12dc0b4858d0b854b8e04780d925c6588ab08c4e92c210a9e262961e853b0a7436182a6acfb0a1436b567b91c61202b3cc57508cd14b6097852d0909587e0b4961eaa4b00a41178231061e54922dcc5b928f223f2b3bc669046559d627f82caace712fc23b56718972126ab37c11d041d59b600e801709764aeab35c8e3090a15ec09f464d8f2e1932b34c44f096611cab33c4bd0b85588e06c9622accb036427688ed811e02aa46ac7b70c265862005c8ef11da235442c800b2cc71284240566184c20222b2fc1692cbb038c0f0565b84a60e8ab2cc6990dce1d1ab2bd4f3027559561b983790f0524b6418892caca7160c2405651820604eab27c36906be1e0ab26c25b2369592e27784630017002c05554b1809652c2b24c017003a0222b23c1eb0629591600a801b01110cee19d832b0f05590e250853aa91b2164a46564189de02aab1fc45108e951de47788ed10d62164a3b8118ac7b1ec43d7849aac7709aca0756398656083a19ec125065a0cf43c15637a3f658d63898670ac670534a3d56318b225882b17c4c102be16442e1562d8c9e11d2a3ec4bf28f958ae1bb91e290a300d44285629806a05442568850ac4f112c32e8482ac4b0234b11c4eb0155569e37695a6ac43057c9fe561f807603a4044561d8a1e146c36b561b8982153ab0cc7171055585e38d9432ac2b0f3cb09c3f1124d527e30993caa5631e941fd838b2562484a96ec3e7293d4b5e229847885970b2c96b92dd0bd617b460442cba5b64b5a15fc2bf05961b5ab08c0fb0aea52f2b07c0fb063e0462326c64d23c958360af85910275582e02484a50cba2134b04c8930435581e040807f08ee00b4107560581f6580e0a8857125d7046c97585b6ac03166c087813aabff042c8fa519581024652afec231004a0322afdc6eb0a0d46660799198abf300e42549274abef344432e8d1ca39b47344a48381046536feafb8dbf0876374aafbc437087236eaafac09b244157b636795ecabe70e64adc55f1809e0144a3155d3809a01b416f82f89b1f2ed41f78bf697030fec5c04d15aba6363c6e983211a2957be0678cfea7031bdc3b49380abdb0a94aed82a2abd71c7c6bd55e9863a053c08c4d938c7e364aaf3c11524415746ae68e21094e38d297fd5d125fe367aaf2c3212861578e436811aabc30384a1955df81aa577604780a8abb718d431d945aabb3037c0688cfeabaf0c845aa55d586a62cbaae9d5d31a320c6c68755d3863a0c7c6c955d1848e09046c55443a88607faae7c039006e365aae6c4af0956386aae5c1e52585231643588c4ab93035406e8cdcab8f213c425885b291b21a4a4655c5806a00e468d55c381ca570616382f8ab7f) (q (ReplayFast.packedGroup 6 0xe64a84834702465942bd4c5532f511d7e35a875f07555fde37c80bd28b210fc0fa82e105415fd626b85d6afe71ecc3cb83990fcd5fc631f8464afdf00ec01e819caa1b1daca8657ed834e3e0a99bc305266d5fae257884eafd31c6c29553f18f564fc2bf3c42727855f963d7866eafc71db43ba87e6afc30c2c20b93f2afbf0e2c21f57dd87160c92bedc05100a619dabecc6d505415ece1718701075e5ecca1a57d784d6107abeac0db11455f4e0bf9428afa3079c1c157cf83ce08c2be6c7b72a995f2e2989364af9303ec08c57c787fa5c42be2c17307e65042bd4c62f2f515f0e449883e9caf00ac0168e56af8309dc139802eaf7f137426d96cf005e080c1a153d38f2e4f4a1d7c3f104ca0ebabdec3ef27395eee2ad8782af730fcc1d757b7834e1102bdac30f005d5ece0d484428ceb1ef433a57b18e36135c36b57af88ee1422bd6c7bd045a0e0abd5c71b0a495ea63d392caa40f0adc9038660a74f47bc49282b70e4608449d3552f84ca0b8ca9783aaae630c1cb9857a78e221ed433857a5820a0492bd1c4bd08e545460b99150a04b55c4bb94f25a04a3c92bd0d0711da207247b8573184da5cc2bcfc52b2f3b1b0436a82a4af37114cbc956fd84d65dcc37c826b0c6a4e2c10696fcaee718d4379938b2ee65e4abccc273045207caba5d74b03095e5e01f803b05395e560c281050349452638c841d22915e4629584c71271535ea6b97910ca95e4e9c5897d2f2312fc239578f8dbe1b6c619578d80560612bc5c3f307fa2bf29e3c79d278d46de37591b6a2bb457c8ae9392af130fdc2215787831a0a92bc2d02b1f9e06fc7af578384060a927b3c18d06720a72763cec703923d9a876cf6d03923b32761cec31ec60724822503b82165aaa812c5710aea43b27b0cbc105c62bca793c4371dcf3b9c7d181b71d313b9e0d981af1dcd3b8674b8ee09e4b3c942b68f269dc340ec7b081c91d813a5e7708f97036e3a5a78dc0bd03493a1e2b990249cb33c1c78d81c91d0d23167358e4f039239621ebc8c507ad4dce1ec9372af0304e403e933eaeff06dc74a577d9db206bc7c1577b8baa175c3c086d5079145de3ce9176aef306dc76c4f378aea3cdabbbc7730bb513f627a84fd0dad502e20d940aaeeb1ec42d55469a8d25192854d0d9215210e48194f298aea3ca2bb9c4510dad5dc635d86c909fd5dbe2288478aedb12f423b576b8e021c8abb4c68f2ecf1ebc33851778de246148bb8654840f081c01756b7882e5adabb2c45108e54dde9bb83c4ad1f5a3c03457638caa195c259844f0de211cabb0c4af2d495d7e0b28124aebb19ec65d575b8a621422bacc91d12855d5e38d82d6a68f1b2c36786d5268d5d560af813aa1f35d542178431205143c687c8f950b0643c2baad0ad086640e2ba9c4590ac9498693086d50bad5d468fa85b0ae9f089c16a5237a46e08c2ba6c5090a0a0104915400b89da002aba5c0270ac95d263f9855512a145de1039176ae8f10043059262ae8b0fecab157438802182440a4e258dda1d2a457c265060208541ac82b723de22ba45cc7090e9222e4712537184da4dc2ba0c15d02755cfe8238ff503523ba2b9ec1f52e6d5cee3d291532322484c3599284ae7325bc4b0919122a61e1c37088f7075e1d743599212ae6f1b843c38644a4631e0418492310bb55a0e3809682ae6b5ccc4df85d50bae158c26e802eae67158426d85d2a933134405e9498ae2b00b422b9714ae63080c0f9572fae5e1e042e9572f8bae174c3b585610686080c4df5727ae4e2002b96c6ed2e5709bc14f572987a209944b79727a5164a12944c715294a08b433c9288ae4b0f44400896123220fd43d292850d664d72b83c9610d665c1ab91c26f2a695c8613586ed0dad5c7e3048173102a204c35986b10eb6454293ec2e324f9493e37684d7249d516e37c956f28b60a8a9aed35d24254f7ea83928b27bd5c7633d8e40ad7b0c2c9c954cb81da532aa7fc69f29fd544e3ca9512a39709548e5541f8c6e507aa00c7fd2801060e3fe81829bff18bc6ff40a38da2028a52dc6dd14b5002e06c800a8b7305442dc560b8482582a19ec1630679574e03895d2a8cf18d4a33453f82aa14fa982c7fd26094c3e029930e90871c1c42151f98f4a47e295ac3cf256955c61f29570ad071b74b5e552584825a0a3acd2352a491abe3578758918718244614db98d7a36e2b8ac7112e29558e37f9562adeb052cb7a44638962118ab6bc4bb2dad4aee02792baac1f053cb0756278956589ab12c0d32c49579611d95e4ae37053408d54e584825392a7ac24529e951ae25f946aae33180c9f356f982be5be2b72c25b2dc91926261864889f70fa427d486f84b621bab1cc2592c715c5e0ac9650ac5b12fcb16567784aa59daa4fc7b7293d50c611d9430ab471af4ad155ed8d7a57b29d8c15f276153660b194d8a94f0e64a5354218f7a5082a32c0cd28c951060ae944092af1e844ab465f8f42197a4a4c251129124de3fa89369253114c494561781c2585aa91c24f2a4501660228058aaeb12ccaba5543897a5692a6ac7b529a94e2e3ce938a8fdb1afc3f651f9880e550c8fc57158f6a55ca051d49501460612b89c3cf05c64ad2770c1af03663b82b88c3d505c639d4a55570f883254d2b67c3092d9d5c2691592a102ee0f2252dd35d2ac5194e36c865318ae) (ReplayFast.packedGroup 6 0x64de02580490cc564d624a85b0b267225cb4159318dd64972c97c0e30191542ea8581ceb24f25a44929682ab3f1b74bb583d1112d4a4e2ac81730b9144de04280830d461fa25ffc461226d2fc63ca870b0f5a4a4a5ebd59f0d112f2e5f8992717fe1e4c9c18bcb0bd22f5ac96c7ad308964ae20f88d4b2531c5c292592797e217ac5eb59258a4a648e25b849a84e7089c13982d6b243135c30885d2acb31ec43f352998a624d7a949c6e70d32596494993450e8a4a643f14b3d8dda2cf2c8fd41329256476085991b81360612b30c4c32cc1646678181af1f91645e24d852ea4bf1ba4419925eb22b1eb441691f6a4e317fc3d19270b22707c418a591184e65ec2c87c2e30885643633c9242aa7f1e94a9f590b87165c42c84c6e90dd62f3215dc25103da0aec11759078f5a20aaae5c23b2b955bae07296eb2d7d641609f81390f6253ca82ed0d31e4615cc8634f1da0ba41bc2b98f1cb2070c4c1e55901886643a2c7fc5930a4d63f626698fb8a8613fa939c5430e1a49ca97ec27525f963e649288beb1ef03e4428528587a2459c42092850d5a2002484c40d1211525e11d9496a4bb1ff492e53c98f1a4f22bf8c4ab2fe146e63fd91b8af631fecbd851b78ff646daa0ac78d2829198e3d0866292a71bac4a952438f1a490abc7c6dd2f1d58e60f59638b1d30f8c0bf83c90eda63a44af52298ffa48a2a71c24129c563d60a68850b13f0c04c4f8934adfb1c3c17796fcb1e708e410c581f8f6a607ac78c5430a4920a641291bd10515d8ea919762b1df10141d858ed8dde606ac75c5f70ba563a6360880ab1cf17a461d58e58dfa1c82776d04f035e3bb2ac0c0bd0539476e3fc87b70f0616c48ed815f2b01638e488883eb1c309941d558df85de1082c62c7bb3189637617782d8b1b70bbcb7053e5879e0c8a23ac44f08e948ce8b3923327c938b63768e2cb1b31c3429458d78a6a1b7c39258d18dfe1c82a93c7fb0c6e1c548dc53bd8e1a4ef2a8dc97d2a4e546a9f2d3e50b911b8e31686e331a1635622e8646b1a71b2428358d18fea1c1c1328938b19f04b463758cd8dee4f62b8fc71b279d242648491692e3d632e3058c6eb19309ac38782ef05ad631e94a897b118224342ac8605102e1ac42e4549783ca525c0fe58c5893216c2c2cc301080e6162c61c26b05b1630613e828d0dad62fe19c81a4b17b0414baf58bb8e1219ca349c6930f761c24249866ead5b1c1cb5658b98166134c28258b78da60b6ac37c6f1245661bc01758b582b204f2c37c46f09fd1e76c37983e840f1e7410358b3ae024d720c1c5cf030562c68c88926b1530074c5457778c22135cbbb9844b15f04340a058ad8dda1d1ac55c1250106083a52dc6ff14b535de3758d76b15301bc09258a784ba4752c52c49508b5628e020803b0a0d5066a0c8966a6b34614b349358b1431dac2e9589f842a22f44568358b13b15542a98c6cb13753cc0a0589984d6546abe6c60f2f9960e65428a890dca1b84c1c8c1cb12f1eec24c954b2bfe16c279fd18d1e7d5ff63de97fcb12b1bd4405546188161c1c1329460a84f156ca1358938bee204ac48c6d505b5623e38b8826b11b1b2c151588b8dda0a82c44c22706fd621e0be84dd0bb5621637682a28cc71c0c331588389a25acac40c19f034a025c0c2587f88124f7ac3ec17f27255ed618697b49b1f0fd46c7587b8846441ac3cc3f522c961de292987581ce4cfac39d53308f612ec3a458718daa136c26e806b005d61be3649868b0db1edc3c150e5a1f24392103d81b040d0cbe1978782b0d712ec29258698ab6183c2ed586782fe45c2c32c03f007a0d22c31c6112c31555e3db9556b0af0ffcc2b577daefa408ab81c7090d1a5c0c8c258618c1631b2c2ad85516760f545fa585f860a05fc9bb585d8592109ac2dc70d0a861d223b1c7f10ec56166b809724b06f1fd48b39836b0af1c1c90955398ff61c3c8dc46b5917a1ad23b1c6af0ec64b2c94a86b592ea54e2357c6b50d5d61561e883cf16d9614e77481b7208d4976387925cb0a3445c88585731e655c863879720b09f1dac2d8584d817a0682c25c1c31dd15f062d585a90ef21df42af855d00a65f028b6c3e302fe45b2c24c611229152be04094aeb08f1fe438c91b8b08b18448fb58418dea6102c21c54b08ed61061f18808b07f183c932583d8f72209ac1dd1191dd207247d25839aae2321ac1bc75f12a160d62a986a8b0670f94c1757c1af821b5ac18c6eb0a86526a997c30507b64cbac17c2ef305b09ac92a582b8a864dd2c14c3e5060a09bcb63893b04065c22c13c4bb08f522a645488c8b04b5254b6a8184b0470f8cb5b570f84de5c3ac10c26b12754cbe20d932e872f0c0c09183970689607e388866eaed70b8cbb5494d897a11ea44bc3f1128a250c4a69167112e211cbd9581d85c61c04392581b808200fc32c54d783b60fe42224207840e535ac0cc7b70b4d605e0ed83f9088160560f382a0b0271344282555d8ff605fc13a955cb023058c092580f82fe09d499b580d8e1e109ac05c63f03f560263df930491df21ac4775807884e4fcac02c0d92b8d600e1548426929f17bc2f28c248d530f443f783ef06021eac354894f100148c691886cd0f056006258968cafff1ec43cb8305260a4cda918c30724615ff6389866eaff70f9499657f9ad9e1e0ab28c7970606))) (q (ReplayFast.packedGroup 6 0x488435e86392a2202bc8ba467d8d7a19f4af999db285a1b3c9088a2700760a82908c6cf0d7a25bc1e6829e944f19f41cc95f312c24644cf286bd0d8a1b3c4f092bf135e58549088a26b3cb679433c86bd03ee1b1433e83990e92568c84259e7b38a3092cf2c1f70d8a1af433c867d0a8e1d22a16c6790d7a07dc362867d0e9218d455f8ac3285a5c362a39084a85b15240fb4bfd897656924c1c63515862afc36286cd0efe1af41e896c717f919f6170838933b607dc38e86cd0c6a1af431b839933925c340208031130627740008abf15a20f543ee87430cfa25bca16896d14de292c4238461088e387429f8e1ab3931dc43bf863513c22b0c81a83d507da39d673a896eae1b57cc0fb867904ba1c7431a970d01021274177923525fe67943458933234267248cf8d672dde35a2cf2d9db07320e2436286cd0efe1af437087872d8e678e0fb82ef05c2678c5b78bf7256a2c82cf1c2e133ca2d0c1ea99e2b3cb0b841e899e3900225b442381db088d5c36b8681f6b3c35b141e44abd8d8a1af43a28abd01e64212cefc7710efe18dc31d83811292518aceec3e5239956deadb8d66a39b5fcc1cc87690efe0d141a1816533ba095c8e682f7011216fcb8b59dd8efe1da41a28dbf2cbe54540c981872601676e6568add15be671464e85dd18d567662ef8c9cb3af1b3c35e82a105de1092ceac6cf0d7a0a8417782f52469674ece282caaebb5d7465b55a18c6a18dcad04c938bc2671464952e78f4e1982612cc250bc24b9a612cc8f0bda3092cbbc6cd0d7a65da64bcca70bc2325ace6c4c529d5671631d8639339956865ba867b16f156567138e1909d6336a6a4c6bd0ed2200a0fbd9bd03ed326e68985731b812ac635e8769032e202a0fbd5a10c6a18dcaca8d0726721f7cce884c303ee0784acb41f7ab4218dc31a95952be64ce425f95cf097212741cc87df0cf2326c36786bd19422ac46538b6f0db61bf471f8da11c5607dc9c08cad07aa52ac7018969124a1c8c17082e7054235240cb8d869a930554219968d1c2a16041b38d48ab2b326c31a8637338a3284aca8ca6b38b568472492ed0c6a67149c08cb70bd6562ace2d5f31b4218fcaa18e22ab431dc43b499c51a0e6744cde87e5098a0784ad059d18c6a18dcce7c08100fe1a8ace6c9bf24fd672e0ed8ca6b393076c65059c78e3e3732ce2c7710ed24e04ce059c38ee21da4ce0c8350fc547363b886cf0efe1af431b863b239966fe3b8877f058e0b0c1bf4dbf9b7e35c46b684351ad557ae6c295eb1ad566f69c08834a39b4734a3159bb87d220d2cdcc7710ed21f8a64dd381197a2b6c56c863b0c7266e44df8c9ab3731b343be85d91937326c2f08caab36f0e6436786bd2b720a7acdac7e5098a4aaaafac10b2be966ce26286a2b3631c4c24c96feb0cb1b0c3658746a7831e5cc3293c0a56f130495b59af87fe0b8c86156e98d765ba2cd6c6f30d1e521acd5c6270c4a44facd4c3370745460ebda9182b34f1a7c3508088b34b1edc2ad9426902f135c40b59a38e2e133429759a180e601bc2e1527b8e1a014c02684cd24f5283e50a85eb141d667e38887b52fb56676389999b8f5e5f6acccc70d0d8214343a25997896e130429258978d225f92b26c03f2c994c2e3d283fb2615509e02780530b614dae8b8855b312e4daca1357638f2a5d8abb4d7690de61a3ca919486aec71a3cbb15239857e027220ac40d082a45a491c5995887210cc883569586a6086a9d9c103276548260299694a407482490158a38daa1b0cc515993899a13e42278528b32305fc8af598f8ab6625acc6c15d27f9662e0ed9968b3130d6c94a8437075965be382996eb30f1c1c6f7435d880a0d729d4c0c9267e4ea2c63c1a91ddd205e38b852e876318142ac98c724660ec44b986b3102d661626697e8a44749049118956b30712d424d58698f46182c40b57f98f2e1fec36684dd2ff148c63cb87fb0ab6183c3db923130d166062a987a30ec565fe3d08816b2fb135c2ec597b84565bfac4fc7a9313d4d8e2aa9362b2f3039417c59778166141a49ec62d0dc224f44b75975a7fa067ac7cd61531f25daacb9c0b70539517e3c397249bdf37bccb9875728bd65ce90987511bdd558e2039562b2e31b7440053d98dd24f62cb7c403126a085485182b6b2db3b9481f81af1f3965ae7d281af1dd165a61fc918aae230fdcb8858b3812e00babddc7fb2f751d563b0875b0eaa0f44b83c3f52e0262ccb838800b2cf452c116852105a965963cb803f007a0d1acb1c5350dbe6072bb1c7b50e225d8cc0f58f1a946110abb1d7630ce14426797857522113e6e26698f09dc73b8c7cd81af207965760fa995cb2c30124ae5558187ca5602928d251302d3f1640f8fc4a4171be4905595f9a52605acaec2e12db1656e4b0896eaae71c24ab9482f8dda20babd6d7ad084965661e88bdcb2af431c31f907c971f17bc5c7595587a20fd49ae59538e1a1492ca8c4950a49653e0b981d0961f1bfc3838b0eb29b0f445e5594b963252945d359498c060fd4a2751eda3da2052ca3c3ff0e0e180c40a5421b18a12649b69421026e4912a27c81510261acca2757518ed61d94ba885a6ae730fd4b9c59458dfe2052ca1c5530b6a214e3fa8301025a1eac42959418cf66392c9fc4972ae564f630885d4b2771e94c2c544987a25122c9cc3d11211) (q (ReplayFast.packedGroup 6 0x56a46864abf9c92388c31f8da090232afc50c86351c92388c6d0863f25da32840b58810a29b56dc6c24abf943202bc3b886c50d9e18d435e86371c92388c6d08dcd0c7e2afc65a8cb10e3e0b8c9768e37164a05ac9a6914d237e36dc16c865d0a2a38aa722c6cf0d7a0a9268ccdf71bd215cc68c4c9b9936371a71fc6cf0efe678271acdb109d6333a55ecc65042a2e8a50cc7db0c6e02bc31d826104661dc436786bd0ed2286455e8aaf156638d471f99a7074247c4ad682ef239a0a7a71fc6c50d9e1af417982d901ce1d2a71ac2611a0e2af431b86352672130c55999d124f22abc9c099d2969f18d431b84c32b792af650c86cf0d8a18dc057863b04c208cc55e8b4f0e820b64073919f0fb61f7c71f8d870c3e14647224e0b82ba5924b554b4f957a1f6c3ef959728aa2d3a55ec7db0fbe18dc05787710c6a4ce4ce8934d233e565a513c2ad1b99286650c80af084d286650c8a270fb602bc36793c329a63852513ca190fb602bc3678af527862bfc1f78e14943318e431a96730fb61f7c31b80af0c76098411986790ee21da41d191f102ce058c50c95972b6636dc7058a27157a2c4a705c7df0fb618e431a9673015e2af45d14a278c6e08546328c8107ee16d47054a1996de329c5908641176902be9c080ae8cfb33642768e1a815f02bcced41f7879e3012057ca27015e19f40fb86cf0efe38d41cc818d143250dcac38b4f051e37f41e48b4387aa0f445a1558780e600ec2a599e6a86f0e641cd816303ee1b1435e94370e9203b4b248124a86f0e6401d838905c203acce49084a56b00ec0588121244138d695a8a27015e07dc31a863907360e74b6b8b4f051e59cc71a4b4f8d8a1af45a78748a56b289c01d80af0cfa07dc36286bd143234947108e35051e1d1c3a487dd01da38f42b98a712e1938d6513803b015e19f46fe83d507a20e646d2c6c50d9a1dfc35e8b4313c25b1a50cca19015e289c01d81f70d9a1df434f8191017a02dc2ec9085153a29c42f18a4c9433289c6d280eb14313696cdb80ae9a4f1b3c35e829e957b56ac6934a2783ee02bc51395f3073250dc1c486cf0d7a0a8417082ef14322af46028b2b256a2df250cc0af03ee1b1436686bd1b4a1d0450c4abd944e02bc1cc86bd0d9e57cc0fb867d054a0a8417099d50712338cce48d9f25fe2af43ee87431c7a38d40aa81511b0a06546924e358cfa38f471a84ad01b236d40248033015e0e24cb0918f0f161b94cf14abd8d7a000455e54ff822e0692a5bcc25195950de17b94b69b4b0e743ed94fe969f1f6c3a54a2787be1b3c05786bd2be60a92057cda5144e02bcaf8877f0ed250dc1a3958700766714acd8b7d16d202f42f38b4eab3719f40578da5144e36fc0fb95f1286e561c01d863b0c72563c8e680b7016200bc09899a6ab0f02bc51394b78d9e1af415054379b7e1b3c35e8199054134ae6958ceb035e3532908c255046147363be86cf0efe1af431d8639054206640588191286d289e6d2867d03ee289c8e68d850e7e361a8e6d1cd086e377439f8dde944f0f7c0fb80af144d45d625088509b4b07dc31b863b1b4a48448ba51cd9bfa1cfc7015175815e57c40fb87710d8a1b34367877f0d7a0dfc8ba91cd084a01acb6351cd83ee0bbc6d25175832e062cb5e99d69b4b369435e80af0d9e0a7a6d2c0af192f1b3c35e94b692d705a43f240af8ee21da44b587e72b5a02bc1f28769072d02be0fb87710ed225ac3f287e70e7e1a7cad6803f2be21dfc1f28345024202ba4b5c96b007e57c40fb86c50d7a325c3a495db0512473264bc03f2be21dc436286bd0ed21a7c35087d92b4e1d2c04491f133bd25ae0fb8bd72a3225aa5ebc7710ed21f9c39e87e492d707dc33e8bd70ee21da44b587e30e86561a5ebcd8512d71d0439e8ed48cfb07dc3b886cd0efa18dc3b4867933b619f43f387e30b6645d45eb85310e8667ac6d2959b194e54646b68d6b086a25bc4b588450c5663ac64b559b83ee1da433c87710fce369401f95f133ba13043b8877f0c6a18ec10791e52b46020c1c1960b03c2566a6d2c7710cf21da43f384c103ee1f8c3a1877f0c6a67bc8f283832c1618dc6d299cab3df1dc433c876903ee1f8c3a1877f33de37661f283449b4b376421d8dc30cba36926eccda70cba3762cf7c1d5067e36facf6c03f0d9e1af4151820901da0222cf5c7710ed219e433e8bd70fce54640fb87710ed219e433e87e317ae1d0c8ba87e72a865614adb843b1b1b363431f8dc0a85b02f4cf24bd7a2ea07dc3b887690cf219f43f395f10d8a1af43a499df02be50b4b0592bd2a862f5acf4c6271c4d4af601f825725792f5e36286bd0cf207dc3a4871d0c6e18ec5eb921184a248425ebd5850cf257441a6929b17ad582e31b86390b2a126aa16c7710cf219f43b487e70d8a1af40fb874933be057c8ba871d069a18dc31d8081010e12742df84bd096e50b44a481e12c162f5cac2560bb3be1dfc3b495db05125c5c1a24bd7849a573cadb81531b160124b058d9b1b32037432e8bd6ac1718fc0f28e1b1c320374b054d8b9b1618fc6d8542d8d8a1af433c81f70e921dc43bf86370c7650b2ce9c6cd0d7a13fcce959e58bd617b460a542d86fe484617782309927328431a8abf192545d6ced8635194218d42f58c5e944f1dc43bf82ef05ea0a3c91a99d706fd204694d8810815f) (ReplayFast.packedGroup 6 0x6640c799c50a0e334c6aa894f011e5904277800510b5369669681bb19d9367e36786c50c6e364e8ce92b29a7f0c9c9c08c9307ca2df269dc2133371324e5758c929a6300f431d8639013604140174d198d8a1b3c16b89e11c2132c636786bd285a0a82649c38b042602bc5e7c4231ba92b465688aeb87be0c9a568c811015e0c9c10984211baa0e2c1f28aea93c318dc31d89af84aa08ca193c9af1bca084c6e989e1179e2b441938e3e95a302bc1098ad11ba627844ee8e3e95a31dfc6e986370ed22b425e7c0af084527860278051192526be1098635135e2f3c00e806f20ee27840928d14979f26bc9c08bcf15ba2df41e78e3f18092f3e1ea8bce99031bf43914b799a62351c32e8d3e935f02bc31b876904261dfc1a1919d10221b14367863516f201cc02689af05b24e0417792ab33852de6109877f0ed20d14cb288110d9e1af45bc83c919021ffc1e892b515fe20bc151951526020b1c41a8e14990320445bc938104261dfccb287692a2a48840578637068646741a288110d9e1af459580b126020a8c16393b31baa36bc1a98d3a96f302bc31b876904261dfc1a1919d068a659436286cf0d7a0414910809b19022de41d2880b08460b7c5954b7984261dfccb28769068a041491080af0c6e0d0c8ce8b78994f564c6b44c8184261dfccb28769068a041491080af0c6e0d0c8ce83d116f3026c05786c50d9e5b1457f8adb88460b7a568c343068a46749d98c92902302bc31b863b055208dc40884211b5e08546408ad11bca0f449c08cba95a318dc31d80af055208dc40884211b5e08541098dd507162de456883e919752b4631b80af0c760aa411b8811084236bc31a821519625ca464048118efe4e4c31b863b015e0aa411b8811055202bc31b8adb042a2b44b624c939a720d4c6d54c819796085457f4c658f521c1420188ae944f36dc5138e1498bf021404383a2980757dc6924b13957a35e2561c6cd0d7a141255ecd690cba361250cc4df08f1260e9748c5a8e8f18d4366863926ca11e2109c747042520462138dae8e8f1b3431a86392b4a11e425d93648427260c10983352b71084e4c18811143202bc36286350d7a084c5618abd1b2609743a38833192632da55ecabd0fba18d41098c5f162615b42ba8d209627346c2b88e1c8d1312ac2588e1c84272af431b8213015e32d46c589831a32364c6018abf0cba1294408871d0ee21df43ee8c651626329c70e85b519021a242d6831702ba0e8a6c9c16333511a2631b80af196a362c50c92ff18ca1f743448b131266365c8d094309a33084c0578cb51b16300c55f865d0c6e286435e88110d8a09743a38c65194e20cc2f58cba996b18dc31d957898072af44088c0300a632d416599c5155e679456e4cb58d9a1af4c7d4abf9c3218fc6cc4abd9306286435e88110d8a1d1c144874501e609740578771269a18d4976816b157e4ae24c1ca190ee21da455e87e1130656fc4c1881110661b3c35e8cb50e860a7a65ac6cd0d7a39140c68b7589fe2b4e93f82ca930720444198abd04261dfc31a876913060d245698d1916ea2c4c6cb8d1b06422df45e7c9dd07a23692589c63f16252dd665b83d516e92c4e6ce85731a1d2b4e31a8c6b18be2d6c1ea8d931bd1260e55e88111066084c50c80af0d9a1af431b919d2b720c5c5e7874305160bbcae88503130631945d18b13182a085471a8db293071b3435e850318722b4c4c18d1a95a757144c18db11c3a386c024824102a260124c1c983015e1dfc230980715a530e666c8cdf0ae633125e7c6c50d7a2864408874904b21b3c15180ed2b720e8401f8c390d9e1b1435e8a1910221d2415180ed157a2f3a61cca710a8e02225e7cd19193610e48cf91cc930718d465b8c5f13063462569cc3b182a2f3c1e88d18957b1f740b582131022286405787710d8a1af431b863b0c721da43a28747100a4d3412e80f304665924b228001005e48245698db70cba38aa109ca191c921f7450c8e21071202bc31a8e3d157a30e41098085196a0f34cd48d250ae6317c5d18c5b18d649444b74cb5957a02bc1098085074601ec0398c39143238f47108dfd196a0ce4a1b4cb5815e0e8c367877f0d7a46a495a82a4957b286403f825d1b962af46fe843919692af650c88111c7a388436786bd04ba09641508a19157a06646924abd9432094c6da804904ba372c11c807f095200e438e80af0c6e05442b98abd1146036c65ad19f1b09084e50c8e211c7a12a401c88110e3a02bc31b863b046636d40248c39278632d41e68213074666a418b83351a4a367c0a885732b9629bc065808884270124254803914320e2405786350c6e050c0b3816302ba36146928d470ae6317c6328ba318d62af410983552faa39d265ac637015e18ec1198a191b6a4f0c36786bd1bfa01ac65a8163286f34942b98c6b1c7e656265accb507454f0e05786c50d9e18dc02698dd15b532d635e86cf00d61b1404482f72dc267b414f4c3994323924601c83310212b6e5038ad3042a26ba408d3811432204441a8e48902320449c095b9066a00fc31b8adb106a300c70183d1130619ec5698e3f1795300e31a86372eb92b6e408803f2b720cd431a825927024f0cac583390d9a1b3c35e8adb196a32f471f8461180630e41d083d124aa02f42818d192ada5a5a9e1c8351c452046cde8810a39b))))) (q (q (q (ReplayFast.packedGroup 6 0x3874b3f960d1c32008c5758c978fbe3882575d5250cba33ec10e80e329bd22c61b38e07069a224401a8bcf116238845028ba3194207946cb803f2b720cd49b98de915d633ec06880cd192d2bae02786372bea356c1d38aeb17953286a7b821b19f62bae32e85211c3122c657583671c0e05741a6804911220984af98d9703ca53dc10b8cfb05520ab40648dc1002a0254b228cd9093a22c44254c9799b20a2c6e04bcf84822da47104aeb82ba013c31a863701022bac11d823d0482365c6e08e21257a4ce2575c0cb06ce381c1a680491122212c5028e212be61f7c6cb8e1d03ca12b4a7b8e1b01ce33ea23fc34d1b6201244488875006a1dc43bf87770c6e1da469e8387028a03e4097857b1786370411e8bcf1c3e3204568808101962bac987884b19f63864157847f28992b4656881e1192733ec0d78d749903051407c812f0af61dc43bf87770c6e1da4042816b261e3874a4e8e1895d71dc43bf87770c6e1da404080cb01ce4c3c575884a95a307846ba80db1096146470d852115a12f3e2bd86370c7215fc2c18e1d324638625e1cbbf19f60394163933f1ab6069c8cf8d74977f06bc5ddd4551ae92ed612e86370c7608cca15923506d60b0c7038d3d175b071c67d4ba3809209044254b958092011c6d8836b1a792da63ed8e22966b18d412c86c50c6e127459a8e210fb62d3c99c95a71c3659345684b358d12573425280f324123862004c00925360e243b88769140705a43f3400981de0024154825f1c461cfc17c48b181b2033470d8cfb009a466218dc0d91c350026004814302a64a6c6ba4009863622c4501823f00922cd41458cd90066212c41e885910aa085c00480a8966b01246cb95cf03ca4cca458c8b1069a0d4c9d98d3c940718d431b849d1c46280c5138d3d1c425744576c4a51c32144428a8e1f039233ea575ce1b15a3128470c48b187120d1445883531a7a346c6cb831f029e5714024831b1c46572c513c6350c6e12745028a031c41281624e8689094a253eb058e18868b1dfc3b48289068a576a458cd1b029e08fc6cb81e5063e085c42a88b107250c6e11f8a051b2e07945138dc115a20c6c6ba8855129e085c69e838b15d6040c0858d1b1ab6583c436888928612bae1a68353271e34f218dcad11aea220c5028d9703ca50c4a7a831b1a3606546f44ad1886e03546f4828f19b12b061639432940b28146e08a2781b6035c21a8d7519b2281e0cb8de8940b0e243bf87690512576c6f48345086e35d40b0929a9407097c39f86a2940310ec6e049dfa61e38624a7c23f06a6085a469c3fb15d9200e31b863b05520ad411b8db0864f234c9204213819e036c67941df9b4a069c0d48ce8800b00141fc80af864e02bc9c0821310062bd417781de864f4e0410983270e7e20d2193c0af0426200c5608af4842702bc31b8bbf0c6a2eec0028213129e277c1938ddd085e372a4efc00507da02bc36286cf13c20b5c4018af4929f02bc00283ed0c6e18ec4a78237144e2bd24a7c213000a0fb405787710d8a1b3c3b482d713c21f8a401c3fd000b1af43b4894f100602bc31a800517762f1450089df129e34ec33c896f12d22a34b9b81f50426380c64b8ed49403253c05780051406281c35e8769079a20145688bc493bf253c7018005015e277c5e2894f1a91277e4a782130ee21da43f1894f13be1d0433c80af0c6a00145dd87870dc20a2444682e1140228141098e151bbe36846db896f1c6e09140f2896912da2a3442386430886129c0a980dd109a224c10b82a907be10824a7c0af0c6e00145df863517762bac33c8b35079a4e045e286e112de25a4492894f05c21cfc6408bc2929f1b3c35e80af0c6a00145dd9381178a2bac33c8b35079a25bc4b48a8d2e6e07d415086cd0efa02f40c885d9129e2e8a59ac0af000a280c50386bd0ed2202c5e28e3f170e0f442118de495d702bc0028637177e18d45dd8aeb064f19ec5e18833178a0c9c5da4b258a2a4c22193c0af1406281c1934aeb815e0014575938117892bae05780050c6a2eec370878715d60f344b78969151a5cdc32181f5164a02bc31a8bbb04261dfc3b4958f22fa2cd2592c45d015e1b3435e819919c6141c2778b9495d702bc0028a03140e37f4568c3d11c7e2e1a193c5e1338a2eb2002cad1000a0c9c560c2ef13bf084c1c6c7710c6a18dc3b499b50fc50c9e19383df0719223631b863b04a208ca408c16925351a2e6538d6c871b00149c082130ee21da441a873f0fce550c1778327000a0a2440880af0c6a2c942108e111b2a18fc7034005815e2b440028d1915d6108a0efc213338500166498d3f0d8a2b4419386cd0d7a00141ed8b6f0bc255745b4400590220c9c9c08ad1192634fc05782131b3e077c002838d179d077e33c82130ee21da46aa95ce800b1dfc10989df196236bc0578d9f0cf234ec3b886350ed21a2c0028dbb049a1f9caa18d8d1b8212ac41a8ac10e3a50fc0ef8ca08d1719e410987710ed21f9caa181950cf218d48e0914d1ad6359c6ba8ac1095607fc44691a1122a212c173868a996302bc36286cf0c6e2dbc6c98cb093bf65944ee40058876036c1258213000a36ac6eb84ab1b5e277cad088a29b5f084c057877f0ed2367c1a34dab8ee219e43b48d55aa861f9a002c7710cf2084c3b487e72a861b3c36292bf04261b3435e8dd70956) (q (ReplayFast.packedGroup 6 0x34f4502927512021f7470e85710c4a16f2008c01110d2524c2b88aea815f001c6e0847f015e004442c86cd0efa1af43b4818b03123364283880b01ae02a40468cfb0a3222c62e982ca800f11fc0088869000e336401d8097051606446cb8de9064206246ba814d023203dc07c9221009e34f2003c8b1000e0044a2a8d75029a5232458c0d51775001e23f83172b72365c1908de9000e0354243c18b1ae9001e00888590152001c56884868d130b1c99f4487862e56e46cb80af169e3884123853f1c3a1a240a8857110a111fe00888591ab611fc66c8803090e3702401c0d72bb9121e5dd8d5b08fe336400888592bbd11fe6ad848708fd14fe0248b95196a36c2243c487140e03ec008886902320c5c19095b91b2d121e0b380af01da00ec00891a102a2051470e8d3d098246fc95d8db104b2121c6cb447f9aea356c5138d751ab602bc28c81ad1c3d02be23f8dc1015e36c401a8049047a200c6ba8e1b116214fc70e8ad18fba388a513c1a919f522c66538e22815b13b40564803802246840578db10636216436686bd100633640c48ab116e9200e053867d015911fe00891a1015e36c418d8859100633ec23f8cd9113f0234054447f900633ec23f81911ab6065c0d48d7488ff0a2c6cb80af1b6200448d0847e900700448d080af1b620c6c434804d113e365c4018d75029a22c401d8095244203dc1478de913bf0c8408c48b1815e36c400891a10636227c4018d7510b2336433e93cc913f01340088859007e56e4145831719b25234aee81451ab657d469e4803802246840578db11b2e121c23f8cd9002246840578db1063621640c58d5b0cfa23b2243c19708ff57946f4431b9c36037c06c80dd1b8233646ba8197051637a4af28d96815f200c70d8253246a02bc06f80d31b820b0c67d40af815e32d41b58d3d028a094c91a83651c0e2e541a680350d8a1b3c93a8877176a320416d81b12cba35d2057c253246a32d41b28e0706d634f40578dc105862eb2057ccb506ca381c31a82431b2e479419a842b1bd1004601a86c50d9e21d40088cb504a60dac1b28bb5069a2e5491a8d3d113e381c6e082db028a072c70f85190a42386c70c80df293a212c70e824b192d004608b80351b62012423f80af1a7a05145e7889f1096004470d80d913be3362008c011055236c40578d3d028a2f3c01a8049113e212c06586bd063622c466c80d701aa03346e08d7519f609740b3804d05f24e04044874300010c6e47284c1096a130c70e8e191c42160432e8486802336c40578d3d028a2f3c01a8049113e212c065847f022e0c6c66c89df0022386a4efc77f01be03746e08d7504ba0a2c0cb81672351004618d8cd9015e227c69e8db11122239445884c1096a130c70e8e191c421604a72865d00221212458c03b1b6202bc69e8145179e00d40248875113e212c08b87710efa1dfc3bb86370ed222c470e95b3261e3864a4e83551c0e2f0c6e080db01a235d467d804d012a0624af348b19b6202bc69e8145179e00d40248875113e212c0b5948502d603e40a2812f06aa381c5e18d191b81227e69e8803113e1f7c5768e20913f12743b8877f0eee18dc3b488b11c390c6e6d880af1a7a05145e78049006a1dc43bf87770c6e1da444f831b010a05ac0b38e1d1aea035442588031163128cad989de913f032c425880301ce03c464948039162386a18dcdb1015e34f40a28bcf009200d418d8dc115a2387c0d98cb0863702bc69e831b177e33ea18dc0af1a7a0c6c5e18e06863736c40578d3d028a2f3c0248891006a0d5410b81e50396365c70f803f166a146418d884a815f11fc432815d015e381c401889f1b82289c6508cd916d233ec16380c9004604e2650c89f1b8209740ae847f022e1dfc145828f23512da643280af1c0e200c44f8dc116d212740ae847f1b62012401a80cd027e16fc70e815119412da6513825d1c15289e07280eb19f6519466c489f8d8a1b3c1708a2705b203140ae8d3b1b6208f44018049113e00d469f8d75029a2da44254d3f82ba0782513ca270196035c0688cd9286633ea5b4c6350c6e12745028e2126721c741744a279b6202bc703815d08fe00d43628b691c4228145d181511c3a1f7409f84270b224992401c15d08fe36c402480350552200c6e0823d055e33ec09c80230192032c07180e71aea386c0a6884b116312b4ae887df1c39200e15480af1c0e11fcc018803103e388a401c25d1b6200d43b886c5104a49b43ed8a270fba0be47108e1d019605445d140af88fe36c44588803055a33ec6e080e504ba0aa41f683f707fe0be449680ae994f1c7c3ed8e209163388c6d888b11b8208f40ae8049006a1f6c7108a05194e212c69dc0cb1a33036c658c1e11ae9329e0a88aeb8fba3872458c3ed02ba11fc6d88049006a1dc436286cf04ba2bac002882710561f6c5138e2107461f7412088311c3a054442580cb11620be470d851905bd2bae5758e2299432f3c4254aeb84ba0fb40ae847f1b62012444880350c6e1f6c5138e2107461f741208e1d02a2212c06588b11c362bac9b98e190cba08742038bca95d712d4b24813891631dfc3b480dd01b235d466c828b234511fe6d88891069a11fc1b388b116d238841208aeb042e0794af98d9695d7381c3b886c510560ffc00248b186ce381c1a688911162018c0a681511aea) (ReplayFast.packedGroup 6 0x33aa5e1ccf9036233a25dac0cf000a2ed467e80030426217c682828b19de18fc030805f19e219743438bc312652f3e030805f12221a1a5e1d1a12de12efe028888d255e677a5dac0030426217c06780051a0a0a2c677863f000e12d42888d03000618d48b98bb5015e582c6758d010b8e15b46244bb59a0606cc67440058a2a1af4109800503221da44058003009a3a343be86cd0a32174c057803b012a488407b853f10be18d414580cf0ee218dc2d88bb5177e342c6918d0f1a22347431f865d0b0631ea5dfc05d00c2000c31a85750236219c43688e311ba2efc6248c5d0bce11aa5dfc00308ba2afcb138d8a976b351c0d98bb4976f1e9418083b0800b0254109885f0a322edc00281ad1ac50016109828b012a146428a8bb7019606b429f80030ee21b14367877f0c6e35446a78d5d2c4e07945dd865d11d220ac1e58d591796224c002840b29c92eee16380c8976f084c0658bb71ac1217e261885e976f06ac06482c71c192bb622584808427036c1098aed01ba37145db81b30a3237225dbcd33015e14646a981ad1b912ed668285191c852eb667e959d1a052e56a0988ec96eb128493a468981ca1a225b4d6a710952cd631a863716692d3e1309278966b2f5c3514b25895a14ec96085b695db036c06a8cd095d74f142114ad192123232513c0dd2bdd281e04a809b0345281618b91e893bf35cc6b3853f1ad2079407b809501c234343be877f1a5a04541aa819129c235c443389de940309848ea47478c465812001c00317fa1d1c00149e190ba5a724a7c7710ed21f9a49ec14531ed217e31a863710bd22c625196e290bf1d0495548038e3a1a8a33ec6e10f0e24fa271ce49338e38da18dc15b27f902be027810b1005002661181731799000e0018d1b0636040c0ac8009015e19f401e99c509c519f63b8877d009e014c2d640af801202bc2c8831b9a7a0c6c0018d1b0d9a1df4008c1870bb21b3435e87690021138e01e86bd24420494cbb84fb059511fea298ca518c6177464a40098006346cb8b8d3d001249fc0c3831a8013000c68d86cd0d7a1da40048d750023064c0ca80108013000c68d9717001234f218dc0091ae900462838010856301349dc42ab8982170a0fcc743299d00260018d1b034e06bc6ad800919f5045e081960c815f4e0436686bd015e141c3be88b0815f387c0578d5b0b8e1b343be85d30006346c367877f0d7a1da40c981991aea37a41e4880b0c362f9c1e88c8c815f000c68d80af031a3362057c0031a361b343be85d30d7a1da40538507031e004640582ca8013013469840078c6e18e4cc140038006001c6eb8117049209146e083451b2d000e0088e1b000e375c0a780031a7a03e40578cd903f2046443680091112037c18d8dc11b62677c44641f9800e375c18f831d1b2e0a546f440af800634f407c80470022386c0038dd7029e045c01a8cc10d8a18d435e80d90012046418b831f063a365c1a291e52b5a37046d894631c4257443a4938106a61c7c8c78bb711462f0427182b1055624f2004c0f9008e386c0038dd7029e00d431b863910ce21b44399275093a57442508e19093615ec097834d06a627846d840038022386c0038dd7029e00d4057847f10da00240018cfb008a212c8d0867d1b2e0c7c08c800d03f1200e31d8639007662ca33ec0111c36002401a80af000e375c0a7800319f60114425885908fe21b4027863b0c7200fc4018317023203dc07d802f1ab6025c66c867d2d39200e0038117068a37040228dd7029e00d431a91e52b5a36c4acc8e208007004470d800908fe21b4057804f000e375c0a780350c6a217c6e080031b2e00fcafa8d5b01f6046418b831d23ca56b46f48db11c420a545d18cd910b2200a001c47f10da004470d8009015e001c6eb814f006a0c7c08c8003001a4b0a42fc04f000e375c0a78117068a365c18f960f0232356c07b95f500ee5b7ccdf81388013001c6eb80cb01be034c06c80dd1b8233ec66c8d75001202546d882c3019111fe0088e1b111211fc06f80d30636370467d8db10a7f0944161923488ff004470d80af000e375c0a780350ee21da493a804b1c3211fc25b84b90fcd11fe01a80111c3602bc0038dd7029e49d40228cfb0096386400186370c72126cb0585210af6387470f861d2c0502be24e84ad0942253c70e4011800e045c3bf87691bb2001c6eb847f1aea280423f8d75015e356c07d80071bae053c008811910da222408b83451b2e18dc31d84311c0e2524a188db088ff001c6eb80f108fe00246d8888d33be121e0ad81e088ff02bc6ad80fb000e375c0a78011023221b442e8dc108fe200c66c447f9b82001c6eb8197086a37a2008c0af1ab6001c6eb8011029e045c01a87710efa1dfc3bb86350ed20c7c18e8d971bd200fc1a295ad20ee479414a8dc11c4236c466c80d70092577442d884f296228145928e18815f001c08b877f0ed211fc0578347090e57b2057c0af1aea11fc00381170d9e1af41a2818b0545121e057848688ff02bc0c48d74815f02bc06a80cf19b233ec01d804d0a3257d470f81b31a7902be0038dd7029e00d431b863b086e10c421d8de91c0e370414481911292365c66c8db1063e079442f9960802318d431b8239049a09247108dc10e82130c35140079c46001c6e080af1aea036c0a6853f006a1f6c710824b0022))) (q (ReplayFast.packedGroup 6 0x1e64c7649df87d622323bbc53f011217dc8a487771536180c54247778a7e02243048776911b09ac37b806a8eef17dc8a485fd155d14fe2fb9149009a014c29f919309ae2a742fe8ab28d17014402787810ee60e1a21ec43d1a52504229fc053009a17dc8c984d70c12180c5444475889601a4475948509010e9e12a84b90cd21a8a158c4b308e9084e161825132f1017ea37960e802310041f98afe800f184caa54005800a000c3be877f0c6a1da400880071a5a064c0c481971a16045469c8575056233a4068805f1a66351c1458d2f234618fcaeb405f800e034c0688d4110be34ca003c011000a032c001845d0d9a1df4367877f0d7a1da40038193031a06646a6880b0bb235c41e4805f042635ec27f80d309d233b415881210a7e2f341d38ac11ae514fe6b883d50a5b2d1c2f28b448427001400880070326017c0c68d4d03be18d4145800308ba064c42f914d0efe06343678199079235c435e8769101618dc29f82b10a2a2c4c0908bcb16e20f4c657405f8022001c00281930efe1b3c0cc86bd0ed2202c3b886350c6e35ac06880df19da35ec1588515024235e402f8d272b7e4794ad683830d16495455e8b8f1779017e36786bd053e1dc43bf86350c6e56fc8f295ad07061a2c5898b9c800f0044002805d00c2000c00381890322343407c85750236219c471805f1ad6034406f8ced1af6145428c8d792ca6360202fc0051ae23434008800308ba1dfc31a87690516017c6b383490eee33b2003c011000a1df43bf81150562277c3be877f022a001c008803b00ba032c3668769032e2ac42ec821301a6034429684c1111a0a2c42f8bbf2346000c22e863708fe0b2c26f99772442014c6018053000603e42ba94bd138237b41908d98911b06ec6a942138efa1b342ec800315620ac402e8ce719d603e42ba82cb09be52f40df8bac800f004401d80030efa1dfc31d86390ed2084c145805f111a045453c81972346001c6808ce719ee33bc2b98321138202c401740078efe0044109805f111a29e40cb87690c6a0a2c8d1800301a614b442f80071c7a34846ce8df70c7e0c84ad8452d8376357a003c0110c6a0a2c00195b3000e217c2968d0f2b7634942b68c408a5b000c22e86350ae614b47148ded1b322afcaeb452d81f214b253cc00513bf077c6a6488d8c6a0a2c001845d0ed200143bf8189032235fc6868d6719da35c41a485730eef0c840698b551af6217c8a6405f80220a2c002805d00be032c3be877f056204540c4933f058e277a109c005042635ac6bf8d0d01a2037c07c8ced1af614546bc852d8b021dda109c0110d9a1df43bf81891562176408a82b10a5a22346808581042522362bd80d301a237146e380070b02370a296c061111a084c06980d11b8a56cc296421399e633f410995d8911b1df4030877108fa16b429680d119ce03e43bb8d00856300ec31d863905611dde03080030ae616e2296c00308ba371c6898c9b01f24bac62285e11879004600880d714f22cbcad980070a5a370c6998dc70b02000c22e86cd0d7a141c3bb452d965e29e4ad980070022033400280cb0006117431a863710be2ff4296834d111a467c6968ced1afe36146b48b131af20d542c08d7318f60b1cadb933f051256fc0cd452d97fa00440668005019614b429f919f19d914b65fe8b2f10be29e4ad98007000a0174030805f0196000c61c919f1afe35a45898d7908961604242852d11d20034b044c3997fa0014065919f1a592ff6597885f14f2253a597ca790022035c06680d9000a032c001877f0ed235ec6a08cff1b8a38bc29f8db3233e376ccef835303c2058468f8345068e15cc6cd831f165d29e653c801101b200145da8d7a94f3032ca638a78976b05a45da4bd78006117431f8d8b2b0a0d4c6974a798022035c066800519da35ac28c8515000a217c29f8b131b0a35e40268d2d0982032c001845d0ee21df431a86371b0216c42c18c7b14f256dc9578257068a059495b4a038d9a1af4283477789de15b46034213ab66001a008c0051996000c22e86cd0efa00441098cdb0eee3384501800717ad280e1098cdb0eee33845018cc697af148466e80d31985280e0028ccb0006117436686bd0ed2280c664818b0a0e202c5e1d1730595280e0dd852119851dde1098cdb198e0014665806101961dc43be85f70eee21e6a6385aa8eef331407c800308ba1dc43bf87770c6e1da498784b71872337c2bf85b88427331c1098cc501f2280c5e188790392330a43cc5830006112c0028ccb00ba018406595690902072c4758cd710f20b3c0978ccf06a6467c6694bc3837e3322501c213000a332c5018cc31786337406f8cd10a7e333c5eb8cc5198e000c22e877f0ed2059c0b4834519a6677c61c8ccd068e0c7caea4bd7800a2ed46654bc399c2280c28c8cc29407001466580cb01a6034466e8cd103c2217c3b8876902ce280a5dac0cb03c1084e0028ccb019602be0b081e0800b035406780052b92330c0578213198d289e2609504842714640d98ce0815f035400282132b92217c67180cf198614fc667851519b61974513804d2bea02ba513c0030c6a18dc01f8ab70c7e3332057c0d5000a332400280d5019e330cae48519035a3382002c0dd000a084c513828f1be6032c560842d1c11001631d8213019e18dc0028bb5129233e45e180af0356) (q (ReplayFast.packedGroup 6 0x35dc51449938e12625a4c3c6ed000124fe13299868e9f2994208c74f08221e2449f8031130e0ffc3838079003208bc0208a1d12c627cc4fa86e10f4219f4caa83d51362278a49fc8bb130224fc4b091530f1200c4847924113be262c4c289a107a20bfccc0928f1325277e8a98031211e490438398570f46277c13283d12519277e50d928f142124fe0208a1d127e0f544b785eb153d24fe2f589c691771bb4442474f8bde29042f2874f1521104601884110f1201d403c82f90ad21a0c50f441188221e24018807900320d3411789631342010450e899d0dc20fec2b4893f13160f3413786ed00d510463c48041249225cc42085ef082228746bb89b90f2e00f401f8a390ad225bc50483cd23111d3e0209498882349244ba88ad0e0e104403c803100320d3411787a511761b843a78215261522ee3c483d526b91d3e0208a1d12c62ada341c3df2f2d14fe55c8a81148113968c8915332910d6e4bb892531a100c63a784e5007a00ec018803f008214fc18b898104d64bdc9c58e3913be22ec4fc89fd15aa2aec51087a52e8a1bfc36d830112ee25d44bd8a8d124a22b442383e52ade5e5c1a08a4505c20e249e492430e4a11141ac835b0d0614e40a3996093f314fc71c92f713021e5c3a784e50f122a1451e8a1f2e4a27e251ec53f09ca260471c88bb00824e2c135874f147a25848a9974513c627cc1e883e514d300f401f979706820b841c48e74947b1e2401d803f32e217bc1e683d12ade28224e5c83327b1196601f80410de219622b4c7a507a2616229fd2f7139615a401d8041147a19c429f4a3d8ad217bc3a7453f8a7e2ac42728a69148219eca558a3d12c252948a9974513cd14fe55886e10e9e1e34272807700ea01e403d85ef14d20f54400896912c224948a992f715361be4520974513ce14fca52928114792ac6370874f0f1a18f42f78a6907aa20044b48961124a454c33c84e500ee01d403c807b04d64bdc3518a9b0df2290437f974513ce14fc5b84a9ba5ee09ac272803b007e010415082e1152a2b045204a958dfe1c8a534c03b008226e4338c6f9158115a6534856925ee272c3a784e500ee01d403c807b13be2b5437f867113fa14fca528679152a25dc9aa4a958db600ec0208a8d124a490c390975b148919c63d787150e9e1e3431684e50f4a0fec17e921512ee25d44b98a8d115a5d249858a950422549c338990d148915a697b89cb0c7a01e403d86a30ad2277c56545698ad229a64ef89d88ad329a42b483cf177d15a653484e50f424bdc3a789cb0f1a277c56a8a210db619ec1fa82ff0ec61ad448985690c8529a697b89cb0e9e01dc03c8a6907462af401e804115aa27f433d838b1e5243ba534c27509ca1c0c3d089cb0e9e01dc03a803b008201e403d853f082e4a044bb8a8d125e2494c118ad50db619ec91287230e42490c10882e10a622914a7682d6939729a455789ca94d32abc54d826b14d2277c55d4a6989ca1bfc03b807500f201eca5586dd12d2258449291532e8a27cc29f9281102a2ff455b488d8f6652948a5822d0fbe522c1c1474f911a277c5348ab1130226f43c5807900ee01d403d853f09ca09ac97b8a650dfe1b74400874f12d225843d0892522a629845b8cbfd10292ac64c089bd079a0f4cb5b8a0c927b011c49e488d911a00fc0208b7114b127ae3d786910fc122364f58ab1187222345064c39957a38e453489bd07aa25ba446c4e5007600fc13592f714ca1bfc36d945f14d2223437b83e7079a0a844de82e125612ac6272896122a627ac55893e697fb0fb49444bad85820e0a597c04726512656a06830b24a608b43de8994958313342834abf8c5a4b3254dd2f715712a1636c86e10dba606c55c4a55838606ec7b74a359d9e06fc74845779faa506c7b244e5953613942bb8a51146a13845068173002e00540c2807700ea07845608a54946b13942bb8a51105a29542f08a688aef139451a857707e6283251ac4e5146a20b4534883114ca01dc03a8a5503b6078400b803f008218448a489eb027252b44de879714e6293c2ad8b2f26de1f64b0d8a290cae14d452c901120ce18fc82b4a738c02554a51ac07700ea139438c8a5503b6078400b894b307e27ac09c951d149d139638c807700ea00f4020807b150a07842728a3509c260fc50985c3157d28d64168577142617ac510457788366642272ca8509ca20b451a98490bd601dc00b8139105a20c403a81e1007e010456a81db0aee183c2ad8b2f26de1f643e7961b148a195c29a8abb08c2415a2bbc07700f6170c2bb4a3595560104a4c85ef1469139603b80750e322a140f087ad00f6252cc1f84e50b862eb45fe8aab13de29cc601c78930692ff601e8041157d2eb603b80790f260fa41d187e48aef27f42bb8a7e950b005c00a8a8509c2061403b807517592efe4ef8a20975b0784bf74a85905a2eb454285e515552eb641685dd0bd62a525cec41b22bd2a6e4ef8a9a971f1e4c9c24a9b94de2a6c56e4b718f2a4e2254dc0410bde292ca4c85e515352cbe3db94508aef04b401e80410c0216d46a28f0b1f6e15dcca14ac183b63f8255fc1db1e392af61f0888c955f1e545574a818de21e54c0d47778f7e1e5c18197ba8a7f14fc0448a810eed2abe379981a95032a04305860322e629ca540c5f722922abc300917315012ac63018a5494f3) (ReplayFast.packedGroup 6 0x5e024d8c283052e26b6291851f0dad0d1e3cb8346935316449cd49a58fa21f14a79499d81c6467a4ccc15d2c02520c09c813f0b4653ca15dc6eb12c618dc3f688492abe0aec266873a932f0004b30498f81ca4cfc26682be931b00cc5b4498b80660364426498784b20ce4ab094d8930b00cc066883c9303059425e85c30fae1f2c3ef9693067a53642ae969a919f00cc427883d10b6238cb4e848109be112423948bb8736515a45cc7b30fcd0df61be93d7070122be3e287d1292907e626081f88fd7026c3f546838d064154217903c8d0710ecc8040b58df209c405a82a08a7f00043ba8781284e6294017444782ba4d2cc82434b86ce0d2c3cb990486931e5c18483488823062c0ad810b02720c6cab4809b054b5adc8b9818484ef09dc06380a483d309d416b407b853a0a8c0f4820e80f3000404492af04be1f8a03bc00101e6466495787e280eb1b9c34c948680830e044a48382807f000402792c8807700ac24d4031804e134cc5c958d0a0d006635d86cb0549005e2a886a8800322e4018807500f20be400083e52f2d0056c9394aa8003005400088b915b200c400b807500f20be40008031135a104456e94ab12c24644b0a8683144900560188019082226a44cc88b9002a01d40648717008201ec2f089970c225264457401980320b8c00c82e1117200ec01f8447053a01dc00b88b908222b5401889a5007600fc9ef86d90dca0a84c518a40888f22e401883fd134901de1ef8a1e807b06d40e38f5e80330064208803113520ff400a8075019222e403c82f9002e01dc01e803f155607840ed8f1320463afc8d7900d03920c7c7af834b203d006638b80170062006403c83d50f5a14fc36e94ab12d225b44928847088e10fc22183890716076c4cc89ef27be5a0c50986791176233cc0f8230888f005c29f94ab12da211c1ea803100ea01e445c82f900ee00f401f81e11302076c789900d063e111a4c0c03107fa266229fc01707aa22e401889a5154e26041fe853e930322e4553803100ea01e417c801700ee00f401f81e103b63c4c18f900c8a7f39d42f6853e802f00044ee8017006201d445c89d7130a0b8c03c82f900ee271c0f081db235e17f430089c522e6270a00bc031130a0ff400a8075019222e44eb82e300f20be400089dd00ee005c76c88d502763e0c0d781e12045233e03b8017083255941859643070122ee3dc841919c9229617f9615114a4f9245cc411000222ec45c8adc91770104000803b117629bc2f78953149522ee20888b99062261a457c4d70a9e14aa32cc26532dd1046018807500f20facbcb874f05f10f9eb2787830652474a000c03100ea01e400082f90cb222e4000803100ea00fc03c83e705f222bc83e43e78822000456a82e307cd22e6208800115aa0f9c17188af0822000456a83e7006201d401e803f008201e417c83ff1e4622e44ec8321063e10fc55788cf1576249436d9957152922e6018807500f2000417c83e708222b54cd7880d130238e421048af8002203441a488589da4312035c2ff28c1000644284110e9e5e5c37682e1000201ac39f8743115e09bc51048af8e9e0f9c3838411006200f400c803f00f2102c45c89d913020d0411789fd0712258c3d288af159522e61f3826508161c1c20882ff079e5854a3088bf0f3e1e848f788b915951d3e37487930e9d22161f3870708220f341f5888504ca47e44fe898113b20bfca3087a30f4229fc9478aca910b104497843e7882200c44d4888507ce22ec37487970e9f20cc40243e7910a00c420889a9006201d403c83e70e9d221620880311352261444289a50dd226341e6803100d609bc1e7898a931b00c444289a5082226a453c899d008222ec4c7883322161184988898c917700c420883eb13512216018807500f21c7417c8411135219661f597968823104438e8885136222142668411110a19644dc83cd32e225a449286dd11761be401d80410a0614c4c0e49b98df200ec01f80412f3a141a4dac3d3127d22ee01889b5117626044c248bb8062262c20896af12c2464417f83d3110a1be438e8075007600fc03c89b90756098c45d49b98062423a4dac885006201044da898f0bca52644cb49b59372104436e89b51342278a4dac9b5082126e644284110e3a26c24dac2e3136919663c287890f0e196452c49b5910a104436e86ff007601049248977124a5d6c39249b1806201d401d803f00f21be413788bb85f20a82442c8bb07fe26c471c89b51372104438e8a2913ce1e244428a5a937310444c089bd1372274c4b99945242a1e8c516860922e628c24e9c411108252aa4dec981136b10444da8973108217bca5589bc936b1044ca2921524821e8c4da85ef149d26d64d885f70c1217bc5308a510c6e4daa45dc031117526c601888bb08221b744e989a187a224fe205893e917726342f7898e910b0f34018807500f21d3e17c979688231d3c01e803f110a1e5c986888500824e2c37689a10dca104401888bb1362262c50b870707fe1e1c9ae87a51302278a4d8c9a10dca00c484783e500824e2c018806b14d2098ccc3899c91770f44506488593421b942088885136227cca2486ed11760f34035826f07aa26d245dc41113e626c44d086e51002258445d89de93e71e2c4de49b1882200c44c7488587ea1bb401883ff110a262a4d0c4110e9e)))) (q (q (ReplayFast.packedGroup 6 0x47bc8c8884708112a8e8fd8528951f1b9c34c874894bf13e40598ce294771f0c39249d18f5a1f924cfc259074525fe1f8952e8e4b041cbaf43af8e4a0ebc8bc8ac88e4b0ebc1f58ac8875f1c941d78ac50a86340a1d7c3af0e4b28ec2f78a5e875f1c945e58cff075e0f4c67e89d0875f00e40018725179633fc54787fb0dba1334a78899f0df225fc49f8acf0e2e184436b826d04e2297c4b8878902da65c44b09191075d1c9601c80030ffa1c94a78899e8e4b1c944bb84cd0072000c90c8717159e651c55147259a02249454684cd0dba00e400180370c8e2ad43788a6f133e1c049d186dd0e4a14c4681ca5f0bca4d7c5474d018f12297a67fc5e1154533f654797d332992cde1ea83d1166d0d2e0ae834a99f75794190888919f321b4504400180024ada67bc001338933ce00099a699e300049184cef80025fe2675c001241133a6000918299cf0004a104bf180022fc2672c0012779338e000986e830700040c14ce180025ed266fc0013011336600097c099af0004bff4cd3800260a2668c0012f7d333e0009176999b00048124cc980025cd2663c0012e5d331600092ba99870004b844cc180025b2265ac0012ae132c600096ce994f00049574ca180024a8a64dc00124ed26fe00089be992f00048cc4c93800255fa640c001229d31ee000951098830004a894c39800248b25fec001283d2efe000943c97770004a004b7580024c0a5b8c00124512da60009304966b00046dc4aed80024c0256ec001244d2b6600090849517000454549418002250256ac00125412b2e0009160957b00049224abb800248ba55cc00124552ade000922092e300044b84ab1800246fa557c001238d2aae00091b4805f0004017408980020222417c187105d22162778884905f062c55580e927ee2abc4178426955f4fdc5548aab01e220c4ad34aab8f2e062c5558aaf10621eb48cf87e2955f062c9fb8427031220ba555c0010f2e4fdc55599a7074205a48e88a510eea108c41887e4955701bc0f04aa98e166032553c7f930d92a7e000877b06260c4413793bc953b3dec40f8f7695371df43b987790ed6626a548d1ed32e12a1600084c1252d2a0697c81c7036a3dca53fc08709f2082c23d49d78096275a53dc7f326c526f64de95229163012c4584a79860a4f021d8c7a3076129d601b996094631b4c51846fd8db61bf20c0c0a103012606aa1898094df1ff497e4a6d89862cd2534c6e128bd299e306998e8807100cc4f4a658f2e4692504c1451411298e07d95e894c3127c576427789b209da52ec0e51775265620b899494b308ecb4c4a538aba629240bc611102d0e5e3cb839694a31e5c9ca4a4f8f2e4dea525c7972a2929163cb952c86871e5c1a14a418c1e6692437c79710dd28fe3b387690ed61d9419e440988125eca51ec4a529c528e61ed985e94631b0c9a346fd8dfa49f2517c70d2d8528b606a964a945756948e24a2985fe4f92512c6c130e128863739702943f0f947b34a1b87f65cea051c6cd0145285e02895d294231e5ca9d48438f4a210a505c001098a097c5454a0981f20462152c10502b204ec9d9818f054927e6229967293df19a498749e7ac0252024eec36b2675275e06e8b74937726ec82a9073039a3b4a4ddc9bb226206d478149bb837206dc779495fa08e10c487049599082459c17f95070d5a0eaa3ccc41d0e324f3a3a8c7a32e0d1a2e1c3837f021e5d0227dc04d00a6149c4f789f90c2a135c294870d09f62aa43458a0915ad1a2e2f58a6689f7279c4fc8053009a149c30a84d70a521c4c37d86cb2dce27bc037806d00e201cc3a884fb14ea266c552895912ee25cc546892510821a2c55686dd10020f343cc92c70cf61914cae8a948f331b743cc8a1530fe546c4e4468b94ea25644bb8a8d0f461a2c55089d7139a27241e6806b142d1a2e33d950f08ba13fc51b924314ad13ee029804d0a4e27e430a935f009a014c4f789e70a4e27e430a84d70a521b2c37d87510d1617dc940897712be24943d0862f004201cc23984fb0a6a1b7c39085e90cf219ec536932514b913ee5178a49145663a427d855314164d0c4dd495f8bd617b44ee479982fe257a345c9f900a60134293861509ae14a4389868b14222b32345c9e700a6013429389f90c2a135c294871314f649c44bb89252dce268c4f7802100e6658c51f84ff0d161e6423b4a118bd6298a3a8c9e713f2014c02685270c2a135c29486cb2dce27bc508899b0ea22ab43c48a568ea31d5c3a8878510160f34a308a17b1d22852508d3751422284e2f585ed145528463c29385141b29242f48a6c93b34d7c30a468b80a6013429389f90c2a135c4f7850513ce5b9cc4a804d009e45b40c88197084a176434589d903b615da4fcc9f926ea2834026805313de45cc5198a090bda2a62506c9f926ea177c2ee8a2a94130fac4f949fd8f26485a4fcd37522e62a2451b85e314ad27d64fa85e10bba29b24faca530bd62a624f3c9e7149a27d4364936493cf279c55949f5956601340298529099a135c52685df153927ce3c9880a93df1aec360852893cf17a453849e3836a071c7b549df8aea03e40a294bc93bb4d7c51549d9882610344f249d78dde13ea4e9c1b503623a924e3c06f00da07824e2c62320c9060600082790301270e15f96ea937b46743488e2c86e70dcc3c149b98216) (q (ReplayFast.packedGroup 6 0x3a167428eca9c9f03640698e4e9df739a40668eca9ca7035406e80cf1ca53a36855843121753a2e7f08ed303763dca744d30f0a5134863d98d209d0b278c8264e7d835e06cc76d4e75a15e10c48604e599df606bc7e04e1d9cb2387474281b31d15384602680e1011137a67088de91d09397675f8f5f039240aa728c0d5019e3942394c9ab13fe5ab456f47278e521a943934e5b8c4e433a724d0b1205e10c48614ac19582153a721c6bf0da2141271fc71727d938ee1708e3a9c7b400c83481a71f8138ee97d8439086a40f270cc14d1c3138e60f182169c6f014c25980889c6b090c8c74e1f80a2387a719c94b273538c606880d71c9d38be07c812e9c573f2c0d78f049c4702346db4e21836e06bc7e34e1f996200bc0f391a69c3b06dc0d78f0c9c3706bc72d4e1982a205147b64e15828e05547854e11835e06d47844e0d83623a9a705c1af036a3eba704c0e71b39381e21a90409bef042c09e4df3859e548a6f6d681027537a60d88e889bcb039c0644ddf81da153a6c1c5a1028135f637598fc98832ae46204d438de631c63ca918490f31fec3fc8c711aa635f443c4c7190f231c46a18d7d8c4e38ca6a1c61f0c4238c42ca81b31a8521e643c8d830c3235f2638c6d10d8e149243ccc710ff61fe46a98c7110f2377c6ed86231c75377e3fd86d10d7e1fdcb3a4ddb82d2599a6ecc7f90d8e1afc3fb88350fb21d22638cc710ef21dbc0ad81690b5531c636886c72cba14aa43cce330ff61fe436886c70a56038c63884870ef21dbc43c4dd7894e4b8a583c4a708962c1a1b9d1e90f2e0dca6eac79706661e0a6e9c0e9090d372e8d6834a9b9337246e5824b047a42426e5cdc9210e09048574dc9847e093412490889b8f424c11e90b09b8b057c6754dc3849a5faa66fc30b19bd370626491509b773d3c7ea81af1d6136e66dc81c1035606f47484db98aee06a40d38e9a86e7162c1b94a55946a29540d381ad1d4928d66dc8a55146936e67558f4903923f724b5d19f12d607826dbd91f015136ce0a788509b5f36bc27684e91cf936c676e8feb03763e2a6d7d13509de39fa6d5c82d230d3696122824920f9368638b861332a1367e92189130d69367625d854e9b3705cc48391912732455a5f8c83117e1366620f929c9b2f1e5c31b87bd2a5521263d788489b2b2ae490c4bb782e62eda4cbc16701e2265a6c9c635262d0cbe3cb832e9b1b4ebc9244d8b8f4617fc4094001809a00026c2c6cd0d8a14a216dc0230191028604d80a105b5360601a95c69ad701440f78d6b045e0bb434a80889aff127c2259625090623ac4304d7783ce0b1402884bf0c9e630455c963e9aeb53ccaac4d7382d2170a3a8c2ff079e1e2c3a8492787e20f3c4934a55835229526b8cead1f9e06bc7a54d61804a35826b5c1ef046535a682b84ef1cd134fe9878d3f09352e963d287a10f462e926b3c0e50111354e6388d5318f2181c6474d63899a1c4c2944d6180460c526afc67b1851357602882550111356e2c583829ab31ebc3f24d55856261ac23d4d538c1261826a8c78d0c89353e7f590030e3e402a638c6030c0217f46384d4d83963d6a6a3c6210c3e44fa57fc8d315fd35163d283589a8340cc807831f1e2934fe015802d062934f67ab81af1d6d33fe4ba8cfe9a7718fc255943e9a730b3497746e389921b8a699c70d2af934c637a89fc9a5f1e2c1e9993a9a53180cca24d27a9765042691d4231f6134863cb83990fc5347e17f83cf075533be26d8cee9a3b5ae4ab14d1b80fa0e8a3f9c3f905fa1fcc2ac812d12a222ac9fc4d1986060e641a34d138f220bfccc04d11810a4e5a687cfc109d63972686c25b04c20d1a685c6df0a6a6392682c0c505da630a681c5ff0bf631ba680c3f5242645a4a084c6188a611da60cc25d04b20a725fec0f92bd12f8e06695dc970700cc06b9274962f011cb7a84a3264d2c3e1fd8f4727cd299e1e494e70efe0c4c672495987a625622d3c55b22e218342d38a66960f588c27594d095f701440f38cc895e318d43ca878292bb1bcca43491b86060d0a468c035029a036c41e475d82ca599a3adc40b28391ac62fd8979102617ec4bc88150f461e943ae85fb12f265142f086b119fe318446086b30e0e1d6c2ef8b91132a494c57d8c8318320eac3c983cd31291d6e2fd897919fe65142f086b118c21ebc37d97db0e0e1acc3d187a50eba18dc4608b29162e2bc43fb8793093265ec4ae8afb1a025514587855f0bc62ff437a8b068d631ac492f89790bf62e0a358cbe31a06497c2fd897919fe23445938bcb1026205448d875b0f3e1ac45de96b7281a105c18583cd02da076c2e48441121e0e24440950a9707204c40a891b0f462e0a681c5fb12f223049f14be38bf625e49ee48498f261a44424955f2fb64bcc3f084c102d601da3b0c76107592e0e3838691251e652a57dcafb1706494c5f14d0184f209ec3fe8b1715e21e4c5ba93ea99ff1c0ccbf4cfd84ca0f4438082e30dba4e9c45f896931c2339e3ab997099c7093cbe74927888634a44934acf8986153a564c7bd0e265f6ccd8849927d208ac12a85a716ea13649b6852f0986039c84d80888b4f4fa4cd88255045612643de87132fb6339c2d398c5026e057c55e80010a5d296602497c314b12b161ec942904de0c149e386f3041a5e1a333c66723392ad64b4896112da) (ReplayFast.packedGroup 6 0x1a5c044517da36640ba85bc1b1036a3a6285ad57d014614aa855c6690705424638f8e8c9f273e4c7fe81a71f5d3dae8268f6b037a3f62753d023037a3f3a734c50929b6133425e8a2b089e1492710ce211cd23a9a820d5431d2d408685b902103663e0274bc6bd0d9a13fa269c42f2041026626980bd01311df63bf877d21212cd665891d095a73dc483881bf1fbd045608198b48133134c08a87f90e3a4654a66961b33422b4c8be8b35103a059467587cf0f86149429386c10d9a026426a95c11476041c9b8802e966b20b40c6928705952b4ecd0871d232a586ca6687cf0f861f743ec84d3022a1fe48be9619103a2b4c6a191611d2e42d43fc8dbf292a410499f82cf24b65e9c59a50418a5642ac36094a1157a5e9c9b891e49d2f04548ca94c7033d35ee99f852a966b4614c4099232a812b4e4a68f0128cd140e8e883410efe44e2269c1150ff21f0c3e78ad302ca1d742e1807309822cd437c85030d9a5e7426984cf1476041c101802e966b1c7408a8b35232a5334820990715a605942e18073105a35ec8448e97020a0494b988cc905953a5e5698165232a2cd438e94cd1af60be40f091492736045482099072b821f7474b4d7b822a2cd456981650b8601cc41687cf0fba1fe46bd8ced1476331c1655183a2c20692857c4bd2d513a5e74b8a34a1130b0417c50418e320be46654b35a32a1c74569875d215e45f2569d195022a0cbea6381a4822b0cbc08a9381017a06445694115865e1b143b88115105618dc31c99230d9a1c748ca94cd07ca2cd417c8a17858e464a08ac32f2702550c36686bd022a05942e180730982140c367ccf705950456a66832f022a057cb1883e5166a4a6c0ce41158fba53348ca881f065e4e04aa186c50d9a1b3c35e871d2b5e0f9459a8a1705f20b7c08a85190a05045631c863b022a2ade4df82ca822b1b3c36282df0efa1dfc08a80c7156d3bfe8a48efe9e0312f4bb24e6983663c02197ce6903220cba80ac4bd08a65a6a197c7f91cd253343e787c30fb2465438e9183202a1c6413593cb22da586c8208d43065e422414897b1304942263e1871910564f2c8a4826b0f9e1f6487199970a5664a416783e5211145b638c87f90df2611cc125015a3061fe473491950fb21c748b686f90e2e133499f828333462574aba9014a2db1c74a66919505f2460c3e787c30ff239a4a4a87d92c361c5c820933f1a8614acabe916ca30b5ccc877432f852e0a0c19785d1304937de0af8df6a307206c3e787c30ff239a4a4a917d0df25b54308923d030945f641691778c220b2a8b6d0e32ea60cba734c7171cd20a1c3fc829b0dae20b405e84d705953de67bc8fc70e3e41de83b81b3034e3fa28b0d195298d42d617c82c1058e5e9c85550af8df2405283cc0292ea5405685a850891370a4444d4f999f32405483c8247215d39a68ca87cf0ff20f9451d94c703390cbe1978e68a08312f44a6847312ba1144141500384be359a7c9c1ab03623d626c2d59d1b09381e8018e069aff41047c9429385020a4c36b4d7b8d7a1b3c1514d7986ee08ca676c6c1273d332e35d988c85070a0c9c84b1380062c4c6768d7b1af235fc66551578df2141289dd13b303d4546b2496450309453e55e8528a29b1c649985143969a14d45b6452d8a5a2d3289dc58d29a942367c690d906aa423289cc2992cf9438e36097d88c871e3c32198b11241436e1718926a0834104871842d21b53a36aaa8e8d087610cc87141ef83de08da89ac19d051e067a873c6dd2a9e424e3c59970a01b00948494e69acde523c8064e539ca639a2820c431086e43fa81bc1b1035e3baa805d00b03565fb2805cfe303623d2a73ace75086610ec8734f93a09a40dc21490409eff3dfc7c94f99a02a402a7bfc14702a63dfc38f8f989ca7036c7294e699ca6037c06b8e68a1df009cbc650c5877a1e0a803d7a7235607bc1b883149f8f401c0d381ad1f8d401e7ac81b3200d43060df8f6aa16b130456050ab8a4e12dc83d4dbb9da236ec7b8509b899a14a26ddc1c720a515de6dd8576a12700a40c24f93828e054c7c95091822a2ada72bc6391cad423e8a495e0a1131fe416b97a7103234fa843c1bd1fa53de67bc81a7035a3efa749c0471d2542160db8e8ea007400c86d8439215541fe0f7802e9c0f409c703903693c73a844f18fa8a0f71c5c800c52b0a4e135424d4f79a00206cc7a94db9808e3de22bbc5771b723aac0e38f48a0ef3d2c0d68f88a0cf069c0d881b31ff5415e750871f1d4d409605b8088a02b092c12182490cd641fa805c66b20154046b6a802ea01b18ec3c1466b8cd63722805c245049a41ea801c437087642d27fcc17b005d3ede4c2886328c93de602580491ef13a4e02480451d25357e6af8c269f0746840fe4f7b848a093480a4f09808e3c22793c05104a2022274bcf271d2d3dde07184869ecf3d9c7f181c71e953d9e0e081bb1f053d568178edd035e3e2a7a3d02f034e3e2a794c6210c52434278eca811de641540d78fb09e1712fc15894ea9e1301147484f058e2e6092781cf5503623fe277dc4a708cd359e0268d669b7736e46dd81b503623a3a57ac40515e93b2e81790b9086e42c2738d1bd2db6107a731ce632286129489c4e63895e128489d4e539ca6035406e8e709ca7398c06c90269ca3394475f80cd1cc5393e7298e4f1df5))) (q (q (ReplayFast.packedGroup 6 0x63c3e7857b2bd6394c1f491e90cd63dfc7bc858d2b6a20f44718a611c4e5654cf4968e83bf0eec3d885bf0e3a06547068ddf0a9e01b407391730596063c3fb91a915da040c0ef4e0d877606641dd871d0f9e48848a688350ff20f9451d43bba2e60eec0c883eb05960eec0cb9096877745cc1dd4cc1985e17bc62d46f58a4e3e64295805319810eee85f83bb0dea1be4c0946f5877653042df86f52cbe133428085288deb0eec28494db1c86530482085bf0e3a1334734949b145636842c385910dea20d40ce90ef076e0ee4a7c917d1cea47321ddc5bf0e3a47048b68bc30b82545c0ce8e0d229a45cc2a2921d0ece1e548c1817702f60eec1db922b0002146428a961d01925d441118fdea45726ec2c88f1ca30743bc8c1521d9c1a15148b9914d0b82545c0ce87b10b7e1f8c6ae921d02f642441dd83b70b165d5c0648f1ca43b151438e915121de4874bb6922aa2db461c706c5bf0e3a47047069543140645cc85fc3eb059538361f58bc307be1704a8b871d0f620fac41a9883033a1c743e788350ff252540c2809b0e3a20d40ce916d0df21fe4c12881b103a383485f83fd2359383617191ac9b7736ec7058e0ca17f48b485f401187fa0042916d7792045324e35f86d3192548ae338961a8b631f7c3e58671041616c28d6d1ad161a2c442f08b0a866312f4ad287d90f9e28ec19f83313376405455352258fa64892914c6c70da214ba913c3e523d14896a7c83310e4948863fb87b1229a46a290ec7950d3a1f8a2d8d76d2aea15742d8521793ea295c544caad0bca2a22724c765309d1a0e3418e489f33149c27386c58d9a1b14295466b8cd63e62848c7fd277d368e37c8da29ceb424473a51ada35a17742f58b1ca35b2c6c2f28b1e9cd3526ca6086bf1cd1451e8c39141817a0b2a5cac0d91729340e6818c9ca0ff45048a390d4a0e31b540f98abc89fb1c6cc4896e685a7117400182d3059a13f27efc6bb0d860b5a733d07120561c7c8324d699cce35a27eccfcf1fbe1c7c7ec4d6385da0bac044495d82fe185211bd523046e0c1c1a1432f9ac60cba105c20b12b92a8e0299635092e41fa197c4cd29822a8c284409981320cbc8fe50a3a1463f847b981bf20e5428e85181a7035a3f224c6d1ad131a5d7c0158476a413063c71d4fc7836e06cc7544fbb832238ea710ce212f4139f67b9907303923b4a69ccd3901392b4e7e38ad29a1f343c7dd4e5d8dba4874cb84e519cfa3972718ce311ca139f673e977f1f11428e7ad81b3201141de8519434871b41dcbc2432f871a0cbc0c69209065e05943ae85c309821422904c38d065e041404c920901361844c8d919509c20322904c32f071a04140b281250f2e1eb404c87f90e3a1c5c30894cd232a170cb0d8ceb098a3614294975322ed399e27684e91ccd47b6cb5904686670ccc12d948ea3a70ac4b1f8528a39b3e2c0d890c29043208486244e395e25db2197c32f0e3a138c26091c1817a377a197c71d09c64654b0d832f0ff253c48a6d5430ce10cbe3d680990e3a138c8ca8717104e1844b0d84c10b860e343fc832f083e4ec487784c10b8605ac8e087d3229947063f1879523075db4338432f8f5a209c1db832e9f9717b42ef8b1c960b2c7c58d85e716090cbeb66832e9cff09946e04d078b9a5d2a271c6110f5a138c3e9838d0ff21c7426285c31a0e1c5c73f8fcb229b1be4c124fcb8e2e48f2771d7150ac939fe04c8e71a30e0b2a271ce71017a138a738c61109c602641c68191100e0b2a6e4c7ad311d138e27184cd22ad138e8c1861109c50f9e1f387e289c737241c683b701321eb48ca94cd10461fe42718e638f260b2a271c7e3014605ac67585290d12646c27194949cb339648344dc98f5a0264c474db980fe0e8a6a7c4530ac926363ca86f1290e041ca6c87e28efb4a744a5914c871b3f2c05e80990e3a46541c684c10b8605946b9819b33421464b178fcb099a05aca66877d1ae10e367e580bd01323f2c3d691c10e32209c4a5939b232a531ca66838d0fbe05ac67591c7058e38f21c6cfcb232a531c04c87ad23821c64413894b27361384a6684df0e3a0e347718e53233214841678e711b721bc4ce6917d1a9e39fc6e48f7f1cc626328e3c4cd2dcd0e363fc838d29e1470604c8fcb299a1c748ca82f91dc61fe438b91c10df202728e0c4cd232a5334a6385291b8a4662695d1c121ad077e0ef8d2a9c63036c71851c58df20a8a8e0d08b0cba43228dfc71f2265468e0cc8508a12f02f40ce4eeb8d76634a52cc1e514b13ad611f90969d433a847a98eb5038e3fda750d1a31dd63a828d1c1c103763ea2768ced11fbe06ec7b851778fc6041c19e4fcba3460264403917695333b2c52485df15313b2e51b8aad0bce2a2271dce3b1d9538f68be8d4f034e38f47a3871f1f953a0e8da8fe11ee606f482a4e7f9ce63a0c38f8e7ea36b46d47ff81b11eb546d60d59352a367147c91c51af83523bca8d6c797066e1f8a8d5c17311ed46a63c983e90e4946967918575218d466674591991d7606bc7ad4e718e2e1fe428f809d129639c28d1c3eb01325ddc165477d8ff20be4148827f12961c64052939b0efa1b5a771c71d0c6e18d4cd984e29ae335c4745843b1dc546660d481a71d5135c66b891990352069c74a51999d7e06ec7af518981ca01e27a3cf471fd53bae0de8eeaa30b) (ReplayFast.packedGroup 6 0x117405e8a029eb72fcc1fa8caa9d3f1cdc36b4e29a01a43bc08590109a133f2c58185e116112b4626284c10e91088616a870f045208849984ac1800612ac24f8e2895430fcc4ac88cb32d12a265688cac8deb295c5508461146d0a3e14793810de90a3e37a86cd15120f7c56085bf0b823a7c40882f505ee0f9414791512c92342274fce9f15831bd456086cd151318349374a558c1e49b237ad1730de926eeb6085288deb0f7c4dd925f14aa184c37a83cd1ed21bd45448f5a9ecf4a54b5d4a5594aa20447b38f5a9ed3311c62d890917a53d9e027804d003600740c28a349eb716fc2e08a551dae26ea7a8c04d00a6149a773c22b005d26ee37a807907d6322c62b85e51951138641684e08deb0f7c4dd8ec90de929068a891988deb0fac4dd87f914aa17042df86f50ab6183c520926f310e1b2426d8d632aae60fc20f87cf19d11bd603c81df8dea077a4ddc9bb14aa17042df917310220bd417782f71dae359c2129151009e15da178c2f105e6022276bc2f505ee02224ddc3eb14aa0b8403c83cd137631a45ec8ed588023b524ddc07922e626ea76ac1db09ca49620efc1df18cd3b2641892f49d871074a8446f58bd61bd252ad17314a93ace5cb8c4b132a2c2a754c909188d295652a83eb1d3f38cc1654e698f162d4a724c7f10f424d049404e33a02e1f6471540b98dd61a64679854d0172133a715c6eb30b537861f898e09acb0e7c0444bc387162c3a52ac07907d645cc52a4ac180f2295652a89bb03be315a4ddc9bb14ab32a437a8c66937717942f58c8a8eb745a43ad46f58bba32620efc5e1189901e603c938103be01e44dd86cd0d7a000c22e84ff0dea5acc16546f58e3a20d43b887690b7e170437a86c49377077c07984c100f21c74001845d0d7a0a3c56045058592109203cc3eb00f1133e26785048f371e6c0da8a548f37631c7fd46f5809a462203cc79b0c1a01e44dd851f0dea06448ab82ca8deb077c4dd88110dea1c7446a88350f36148c28f8591113635946c449bb8f36164437a88d50e3a20d40ef88111e391e6e03c879b032239a45e1479b8dea235438e883503be204485191710f36077c03c859513761c6c29284cd059526ee40895e107ca47a40ce479b8dea23540ef88110e3a20d44dd46f583be01e437a858d0c26183475482c7238e0b2a37ac07903be1c746f08835103a1bd414894448deb1c7403c8de1106a1edc3fc881d0f9e077c40886f52afa14ac7cc828f0e4a0ecc3cd819c9bc3077c40892f51d520b1c29385951c5d1bd63cb8835103a1fe437a4d4b88463c72267c4cf2f5d3426baf819c94ab06ac75b407987d601e223fc2bd05921b5a03cd5190e3a01e446a88351bc211fc28c8f1c88ff1c740ef951900f2235441a8de108fe013428a8e490f62170403b447f91aa1c7441a8f1c80f3378438e81df0982533c23f8079010605a4a0795c329e2352c6c481af1a1111fe38e81df0982533c2668ec3106901e66f095190e3a077c26092f522e603cc5db923f00f2163428c83bb08fe0edc8a880711d3d11fe7198a55242e11fc64b865d1c5501e671787b101e6130402680789bc30faca8c871d03be13042c88eb311aa20d402780f3052209fc6f0961d137537866538d8925be3782759c5950b221c740ef84c1299e13347598ec38ff24bd440e889a9d67285c754c3df08493a7e6b1842480f3145472480788567070c76242ada4020ab41598ed69d173a2c74f81bd03823aa274fcebb038e3d6a745cef31f6206ec7ff498d9ece263273ec0e72c3539d6225849f0909399e74882af1eb934f652a8ec91ed206ec7eb4a5594aa3acc0d78f5094ab06a40d38e9e946b295451a8d3d03664212729c3e523c938ce85185191d15196617186589c5f39f47e399188de31bc4a4d4e27a1d642841a98fb4953f3f64733871f21812a463bf8a9e81671bfc5484031816600c2345c7810d1538567738ec2815b03640564237a50608da6e5d31b1c652ede128908894ab05b452a4407880e2eda424c3671b951ba63748848930b01144c24e0d847651b26c2c3d12e711b166c286c49bb305147174da189aa36826b8c14d1c29352611d96ee99e31c347cd4cd382b64a6a34eca4119e1082e34e820a94a7135452948cf819a233a5b8c3bd16e101de2608076998f0f946634ca18de6328221ec3cf087933463cb8cd099871be46694c938daa330a576c1b11f09263676c8e95037a3ab2335cbcb0cf62fea1ddd01d1efa06bc76b403daefa00f474a81b11d7d077e0ef83bb22e64dd416545b1a37e44aa0efc5c10b7e1c74a8b81df1bbe06640c8909683bf45cc1dd81df229a0b2a0efc3bb03be1f5c3d885bf0b620cdcc5487250596151464945b187760b2c33585c12a2e0eec0ce85bf0a8a077c90b8ad92bfe16c4044466b8776077c2e095170fae1f7c3d885bf0b0e0b2c2a292170112067412c909121de5a6c6d143bb83be1f748c341dfa2e60eec0cc83bb03be065476a83bb03be2bb40ca818f1a92428c3d8866b0b7e161c16591a31c8648944c64aed9a920eec0ef8195031e2bb48514d49a44e0eea576c3bb032a077c0c785910a3235c2335c7f71a9246a20efc3bb032a063c38e866b106a077c198c55b0c1e17520efc71d0776065433581df1bb206641988509059519ae1dd81df1bb21ec48d4800300720664aa187d92ba2)) (q (ReplayFast.packedGroup 6 0xba7fdc0f1233d3dee7818f7a9ddf3bbc7fd81bb1f59284e8968fc3037a4012506ca1314194246a07871b21212eb640787b317594246a0793231a2142263d98d4aa10b1ecc3f2876d070541b625f8d5ca0c7439487c904f087642f2830c47f0849410e3a1940ea08327cc41a4f039e06419c7ab81b91e9d40e60798741159d1f263ea87c90f0540ce66596e0a03f1b0c3658748a02706fc0e28f649fc33f8476981c120a93f465ac85b516bd3f2e7e881c12065134e7e5903f09a640c27ebc7c50fa20574b2b4fa9b32a42e421690c29ea73d4c0d581a71f513d4e7fb81b11ea53f1e3a188349e0706ac0d38fac9cd74e947814e55a26206c47e44e1b9cd6386c72a4f319dde3eb40d790509b1f0824ac04b81a22a15c479845019b1e2e045fb432f8a020cba796d1090ada15c47964f379e6e44727bdcfdd037a3dba3b7c76f0ef60e0257fd0d10c4a40aa3b3c7670ede1f9a2b7caff0add384e25d85069bdf37bc7094f3f8e364c62766c7cd0f821e0a1adc35b3289384e9d58b909bdf104c5c84d7f8f161e245ad4d658f660df2639cc730c4618948264d4b8f2e54aa69dc30d07052bfe30b861b209d2bd657a8afe9a076794c738c6a99832e9c2da8ba0974b2e944094b558f121e1c3c58b5498f312ec25a845a840308041a14c73a24e189c8274b8798c630d4a0a8cae95031b0c16c480b94060b2a05cc0b9140602e43b486bd10160b2c67b80b8938b1bfc79f85c892a30bfc1e79836817345e405c475b87e62e1a2b7d0510c4a44b21d8d9cf159d0a060ed903e84fb5c5ca8440b98172326c140827d01720ec441a87fb0eb6254463c8be118ea100436e86ff0ade441c6f78d85084a098c63984d70e36364a4a8d11712a202f49af81a52e2e3e942bf85812232144488849518ade330430598791a0515be2b790468eb761541e88be117ee34ec305984d26be4f547eb8519249a352a1d8c83518ee2fd46568ca90c160fd4ca2897322ce0ec45fa985516da411ca08856f82da069c0cf97171f490ec65fa87f5195a1e8c62c855327aa108c5d9912f1c260c042b78950850302e464d827d106a02e43fd875b13060f441d88fc70a3217ac2f68bc729e202f421281a505025c5c540475b906a1fec3ad94f1084a5e2c140475b906a3f1c1d885111a221d6c0ed9061183617a4622475bae2e65d213ec0b9193609f220ac20500e909f605c89c50dda105413e80b90ff617dc26b870d1f325c84565826302da1d6c6b2982b1a05359637684d70e1a2b2cc15816d00224594660475b98ee2fd46568b1f0f461d6cbdc441584fa615405c89c50e1a135c2fb87fb0dda5c84565816d0b9a1e5cc1584151a770f44681cbd30bde2f2220acc7717ea32b458f87a3082a0bec18087830f662eca1d4c3a925952b561d08d6495130e841cf854a94635f8c1a1495d8ed61dcc3f0461999e61f822fcc61912b9153668185f88a9715342a5808884fb02e464d827c891709b401742b1849649d213ec27d01721fec26b9721084a076c008903e84fb02e43fd84d72e42109413e8011050344bc312905484fb02e454484d70dda1c3456587fb1f3209b44df81790b9a5c84212982b2e423e6438e8281034a5c5c56a87430e7e0bd417b96df04fa28c403a848b056247546bf90410c4634ea56ac29d29b22b52140cf990e1a1bb489c828100ea407cc39851108b534ee7848f6d20c63b3481c901320b241b40a480d31ef600dc69d50418c4a189c21b90f4a03f5b843ed8ad595aa3f2e7e5842b0852407a7e5d0a9086a408a7e3d9ab20de188c8344ad58c4a10e421b90ac951302e44e2ccc904da263a4aec95d138a41aa4c7c7fb24d50ec67e383b08c33185c30d861920c52576312862722791ceea079334817302e439d883505961ff492b80bd0df206940d0895d2e2e263c717473b859602e43fe925704de60bc05e893b034a5c5c39d8c9315aa08140f39807130e1ecc1c1473b8e764d921d8d0730c4a451205cca8901720ec45f685dd17b5340e30b861b20850ec605c83b12082260a2fcd0450c4a44521d8c0b915123f2c1d885f91a050ec61d89041a02220d21d8c0b915123f2c1e783b1193a2d9c1fa87a327aa204c5d5897511ea313cc67924a8763177463585dd07ea41049ea914707622e82820c3cf16b13f2e63785dd18893f1e30b861b20dd2a2605c85e10bd62f442f585e118a217ac2f08c3d07a217fc8424983a22e189482340b99f8e3f2c05c8a8917e902e64c1901d1f9641046368755188e0b2c3c486a917525fcc9ea8397106a1a7c05c508587ea45940b69141034141062f28c3f0bca0fd4302926312e621044b79041106a5bec629504187ea4f54c3d4fc79f963f1c80e8bf49f8f3f1c63b8b6d191a32b43d1855905fe0fd43b1879118b13f1e7e385e50bce41048428605187d42161fa916502da30fc3a8984d16913f1e7e38b60a083179462d501d97ce17945e94fcbb0aa3f2c1e8901118ee3234656883507ea4f545d9914707630c040d0816d07613f2e5fa8be70bca3f2a808d82b05953f5e9ea9073085a108c8984fcb87a22f4a7e3cc6d0ea2323a7cdcecf038e3dba74fc72f1d3d3e6637692469f0b3e142f585ed18213e1661b85e918cd26ee38685431376405a279c4f30e951eee3dd95729eff63fc7cc4f7d8e5e5dc27b4c00309de13a466e4a038006) (ReplayFast.packedGroup 6 0xe0a5bcc78b0f0e2d2a58bc2e308892c4e70f9730960b50a439d4aff87f245ea569c60931952b065608ac3a1da06dc0d98ea295833bf48354ab789ae5fa254fcad3146a570c1c68f79153d2a8e7bd81ad03663d324e7cf03139e3d248338f4e8f3706e47a442b385661e6c0e281b9039a3aaa3cdc2b30f363f740e08ece85672a8c55b82b31fa92ade0d681b71d612a8e3cd905095231db48a64a6d87da3aea4e2c07f2351181630289c488171c1c2054a678b662bfa52cc04d200928de0b68ea49467320493046c586c21b12501c7fb194127ce3a09188939f06b480949b3860263ba4a7c3d130f111d63808474919f18049d0485f8dda2a42345c7730d15202e3b59014900b13c487247f3808a233a3bfc7b91dfd1dc63d68e3e8ed300d46eb46cf8f561fca362c2511ad51af63fe8a668c73052c58b46379a122c1231ac775154511d61f891f2887300dc52c434782b6545a1a2cc0d0cfa303a021c0f30982329a002cecb15324b842f68a328007000c4e380048007010c00295190005010e002800301e2010c4a794b314d9010e0028ffb00074e04001845d1d2e1b3a002c00300721dfc31c8dcd0872280c36287d90d7a01cc027804300a2014c03780051a5a1da4560834506860a2c1a381f909be463c23a8cda868f10e4501877f1b9a0d141a1828b0c721b143ec86bd00a21da40298ac1000600e4021804f000a34b44258859009a2b0c5898f69279a28dc3138cdc868b373421c8a030c721b143ec86bd00a21da40298ac1000600e4021804f000a34b44258869315257c40298051009e1dfc31a8637068a0d1c68a89b3139e27545eb8b791bba37f45fe8d248ed31da412682411b4d1da66ee823f1b691af66e686bd13e633dc40546c588721dc43b48a030fc6217c31c8805009a1b12402c4390ee21da450187e310be3734001845d1d2e1af43b488050d9d1bd68d386cd8516069221cc639087237343ee8dbe8873373421c8d868c77076c62b46398006117431a86bd0c7618e4501894f1c061b346e68e4514da27cc74b95910dea2ada722c77f0106096c1a197a49b9b1b340c78e0294071b34adf8e03031e3912366ce030d9a069435e8e030d9a27cc501927d24ed1b369c081910006117436686bd0a0e373493eca0d0d9d373600186350dea1b3a21cc4391b99380e9c0927f101510e621c8e02a4ef000c31a86f519ee1af40c889f3059549c62d0813e9c8b063472252698ada4b928ddc25b3365398612d83429adb01cc036854e9a6b00cc7304d2d9a6a35b40a48d2c9a6b051c0a98d348e97147c38685192d821d2a7f0d12b0c5244ba7afcdad1ebd3f6e3fd91ba9b8f3f6c6e34ebb9fc206d40d58eba89e71c2c279500b99960a74676920d041d3d7e93486149d4f402c7538f5ea4d71c3436b92598a1a1d2a928c7fd04de1ce436b5087a4a249648438f62a0a71cc444d4e0b9de2382c8295265a22e188c88952638eda0474b1c5259836206ac7a65251a07e3e740d38ff0a4971d64a4052479f3a06ec7f852458dd6604a87cd84321f148e603c8098a423254c26691fb137542ae3df8382a11b332c6768528935b0b344d64f758e3e446a404c7b10f26202414787e4869f0d3c8468f9d06a6425275ac6c3260d0d461268eb4869f42341a8834f1ee93cbe0f698149c3319a49084d7182ae053c797429b9ae23862143c28705361b5a45cd0ab117142fe0178b7532692efe2d48053177d164e17198f089cf164c2734f078c3a40a270cce19217e052c783523581f22cba918c4ad0a764b0490e4bb785162edc0f9522f84966002916c5c10b7e0222915c68f18e1489e23794eca44b0fec3d292cf2a7d461634a9184a4034e0490048d387ea234a910c25323d5487625685baa40309bc37b8ccb19da1b5a88ad1150b023e8a68dc07f1a3501ee37c807aa38f0b8cbc44f67a2ce347a374c8330e121ba2205c40b1ece6382238c7950d3611c27d0c57d0b063e82685c67b1a1527162ac89c4a38300b424d4ee78f7a5ff4b1a84971dcd46fe38a97e49c9318bc72451a9976e097cbd351a39c964b4a8bec79722f94626a078c96a3070c0c1a344918e26124434a97e48d2f043cba942258f5e1a5c1124d55aede35528becad50fc9234e1ff88d2a21f0844a53510d8f2a1f827cfd10f221a15fc7cf516d841a66b28b4c7890f0e2f5267ec3f119f945964a3976aa2af0e2cb8846598cb231528a8c7132ecd45363ba87e4a28f445c7d2857f223145162a989508d47673c3518aab0986149a734c7891cd145063d787952a6125463c88950a25b1eac18092caa23b1c3c1778e24a2130fd4ac4881492bf257c88350f989a257ea13cc279062207ca87aca1b071652e27dbc0451f6d089611296348d931b043648744a1bf1dd43f145b18b62430a7bdcfd3037e3d8a781cf7b1e0641427a4d0131faa072c7a44aff8c2e2bfa85fcd711c323c62531c035271a298a7edc23f0492422a6d9c24901a236ca640cc810bb1341e68895168227044c6834f6b8492092c86f4db998be34446dc854e9ea73d4c7b54e6b9cd63f6c82781bd1ed93f2e52890ef16693a9685f8eef037a3a9243dd31904d6560a0bac87b02e93b067e58ec0a1d712ec9b450e589765d92860c04f02ba2b6409f50bf83823bba378c4770de24da2856cab12d45428636086c90e91401604a95e1044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e42c4858b27a642acc0f8ce289331fbc62d88310fde316c97a89b5064a2d4c24c8b991a3b34849fb93d50d3e541224ccc3f09320f444da832516a60d34096924b1f4934660b28ce31a3126d619283e516a524fe418894a8fdf12643cec3d10ca624fc58687ef1d5112661928b5313963162192cd1d0f3a316c192918718b10c961928c570ca652ac4da896109322c323cec32518ae0f3c68e82ff1b563164a55896712c222b48c88de1161a252c98f8b990bee0fbc9ce94070d4e05b461f879d188d0c9692f8c59062e39a438e83cf05fe194ca83896712c225b44539191108e37847738b9907de0e2c8c5939d28b20c946cd843e9dcf0bfc1e791911bc22c3468e894b0932316a6cdc24301b60ba4a4896329a3b194c5c78c592a0e2584c3f8b0d0932316c6cd82ff07e6256446583cf062e39a447b87ad002e618c0d6841d1a39366e62381730ca60f3c1f989092822316c94a896d2a0e20b462c4d1da3162e6250dc7b120251fbe20687fb0932250c4b087ef252a25ecba39173187d1fbe1e88653100239a43ab896f18a60eac13596fd0d661fba24cc3d1081a454c50d92412e8e2e6424c8c548fdf0f94a8d8c56802f0f44329801718b624fc4a78909161a05b462391710ff6135c61f974712e621044b786a59e7e314a00bc3f307a2295c00b8c570f5a20c45f892f5308a314c61f8c470f0e4a844b086a4802f005c1e887ff14ae184462386a712c20b2c352896f1cd232d4629401787e60f4432987ef22922e641808d1d18a61e1c47b816d02e6311c8b885d5002e30fa68ecb9906020fcc1e88cfd8e2e1fe4329826b1d963cfcbb984d71cd246ac62347ef8e2e1eb441583d1074a194c586841f30fe225cb418cfd16a619e462a830307325fcc33d8099051e4cb4629476187a2295c35287871cd2314c65a92da8d4f46440b983f30ec2366a352c653100119665868b992ec6196224cd14b093230fa2b5c78732e1155617f83cf07ea1bfc1c58a1b1a3a489446497b6882705cc2aa860924650796bfe80531dcd04ae20987a50fde1e2c17e83d507164abc958896f10021a943539213244a25d44bd812b114e22b4965884728b20c94985918b048607940fd856b28de5c6a958c4130f4a259c4b0896d115a454c42393f927ce06cc8c552af87160f543c592b1087e1a94aa488caa4970504086924a9837180c20683d309ca25644b0897322d5305e60d8c1699cf459c4208ce71bc14ab641698cc98372e3c60d85eb180d4a8e1019114a54315646cd51db860e476a57ad4d315e94a5e39886d6855b0ab4861528f85fe1e2c1e994192d5d409676b86ed04de0f7cb9682a304b64092946c7bd2c694a0e4ba93e695eb234c57a448b84e2122a278c4f709e21b5a879c5810afe43ca93fc70d0a5549f61299756a4ef3e9488c926b8366411a930d13120aa06cc7d8525da94e338c9e952518eda0dfa781c7b30f2e443ca8449cfa6d22bc23cdcf030f36273a927c9991e39492e9d9955123a148f63768d24a43318b43c786cea4234474752850f255947ce42f9806a3b7080c1a151cb8f2a1a3c3799358a3930f6c5284b3f87a20f5459f51b987ca546a13bc0b104ed44563d88b75149d3e861fa83cf1a253e7e7cf8fa1222946de58e82e319313f6ec3a8e2e8007000c7ed49ad800626b23a5c0030e9513ce00184f2a367000c9084f5f80063d7a8d4c0032495414e0019052a313000c928517b800649aa273c00309cd0a1e0018286a123000c84847c980061f228bbc0032ca9418600190609faf000c7eb4dd580063752844c0032111453600199109d9b000c76649bb800626ea149c00305253a7e0018e9e931f000c4c74f9980063e626a5c0031a9544e6001956a9c53000c714447f800611fa887c0032cad34e60018d389137000c44d50ed800646ca1f3c00307cd43960019176a18b000c89c428380060a0a782c0031e090dce00183729b2b000c6ca4ded800637b2424c003109135d60018d749aef000c6bb434b80060d2a392c0030e4928ee0018a3a93cf000c4f344478006111a4ccc003133126c600189b0915f000c45749a5800626924e1c003138529be0018a6ea0d7000cc98506780066302828c00329052a9e0018aa68eef000c3bb501580065b02674c00319d1404e00197baa00b000cc824fdd80065baa7eac00330493dee00191da99cb000c6724f79800648f27b4c00324b93d3600195389e93000cb6a4eff800646e277ec003308d3b3e00196be9d97000ca784ebb80065ec2755c003236d3a9600197209d47000c9274e9780065b2a517c003145d293e0018a4e9c8b000cb0e42bf80060afa71fc0032929380e00196808677000c19d4dfd8006593a19ec0030679377600196928b4b000c2d24dd7800653ca508c0031421373600194ca9b7f000c9914a45800629126dac0032a8d369e00194fa9b0f000ca804d6b8006472a5b8c00316e10276001809c820f000c083466580061992696c0032431166600185988b1f000c2c74d258006472236bc0030dad1e0e00187829a2b04dc5df4d09a482255c1f6910e99ef112c2424cdd80061ff49b994f1084d1d1636186cb0e89206600187f91032431266dc70f31b5329e4be820d0fb60d02640c8e72d152b4e5698c809943135cbd5482180061fe441046bd8dda09bc35e4c81990a181c64e4bd78606) (q (ReplayFast.packedGroup 6 0x3c8c0a080591dba033c0da90c306ee371c0ed8682909f128c28890c88d0700d451f857123cd09ceb8b8a19027605740a0800b21a628fc0ea84ad04e6009c016868300b23b740d481b51fd6430c1bb8dc714c51a0e869862901ba0574b8b8f23006a01f40418a3f03aa147c064871b0a42452c4278d790d05213e864804b22960aa486984ad069a373c8458dc7109a465c449871d043a34ac98c8a6a84e7286409d807d0282013c42790c3035606d47f58edd01365bcc99f8273005d213e00590d3095a037450c813b02ba5c5c791803500fa05041a6804f147e07541bb908b1b8e0124426884f1126216c5158edd03523fac531cfbb01ba3c8c01a884f10b65a847394a2b9456025404d8e732bba3faa515c0c9005e0aa471c4a198016434c51f802b004603dc081810b1fd606a40d58edd21862e6429185190a42433c864862900962864a208a2b027e0de45314a2b9e46434c6e7808500fa032416782cd1b8e58a4515905c94c7040c0158dcf1bae005c82e87952ce61fa250cd0d3095a040c79180f70056373c2bd85a325d6375c82e92310f2a2862005ca3f16a62dc400590c3216258c4b0689a91fd6040c1bb81a91e46422c6e38edd00922e6401a8dcf0a461464290851f219e432425089d714c621b485c960f050641f25ccc0dd0a32433a005cb5321862dc40af90d5036e06b476e8feb02164aa49fe948b0b16002caf09173082e646a005d0c90af643540db8edd035a3fac04d81d51ce638ec0ed83b7030a174c287800b219d2dc65a990c3288240ec2c88feb035a43525a9c1ab03723facb1890d4947f373c0aa8153028e053486990b11f163c8c9d981032e2e0dbc1b18a3f0b161e0a586c5191cb52aee1308aaa956b43cc87842f581e62a1417a961a88df4aacbf142c99ef20f7c2379257078609bc49d8205005a02f416494ed2dda11da164d25705920f7c137893b04ae03cc39982f888df11bc52bc31302ee4e4a237c0bd07be09bca2d8c93241a24ec92b82570df21ff452b915f272611fc1858aa908dd295e05e83df04de516c649920d1276495c12b86f90ffa3b2c0bb817b08de00bc399922688df324ca0782f9024a03bcab6819b08de3fe24fec42715520b624dac609039d1cb63968292935f0ff4c874995935e55e43f349078fae37f2412c5710b6d20268ce81e723d65f923f7cd4b0606356a3cec705042a481a3b0cfbf21ee0d4c85246f7b3463442352c8f5119d19666eb91f48ca762042e7819e8c8f0bbc3fc8ea5106249b438592588bb747c4887458987a22ad4cb844f381f215d408d44e1a7aa34841f1d1bb27a50f666eb8140864b14bc704852483070fc483b8de0802f0f8c62d801717a6500c1928b0d002e2f4c62c818326e62d4c1ec8c5707fa642c9fa8b9887b30f8c62d892d03070f8c62d8325161a060c17082e318ae1c2c1ec98ad103e49b21ecc01717a60f8c62d8a57064a060c1708b0d05c6315c1ec8b5308322e6433c86410d2231521ecc7fd0e1609bc37686d70f2e0f64a14937105462aec5b884f30595060e1f18c5b0f5a005c5e9841917320fb462c84e112d225844b68907108e162462b870b0dda49b40c18b5307aa5f7a0c1c01717a61ff413786d7098e17dc52b9429149e05b40c185510b92311a2c4c925125e0f8c62d87ad002e2f4c20c8b9907da31641928b0d0ffa642cb418b530cf21e5ca148ac5149e38fc629971d18aa5f4c9f48ee289c331641f18c5b002e2f4c52b84e107b2326c165871719851386329858887c70f8c62c8325161a1c1c406801717a6194c8ae817f188e5d0c4bb897305962a3442084e118a62b142c4cb531cd252a2270c01717a609bc1ef893b03ea02f43298a570f0e25bc32383d508ba2d4c7758cc287c71bdc00b89fd17a50c9600b8bd3064a31649ff832518b21bdc00b8bd309320f8c8209186864b126462d8325002e2f4c3298e6909c22e64b5b8995079a3d0462a44e18932316c192812b16a5126600b8bd30932138462c4499802e2f4c2c4817f0932311a2c4c017173a2f4a24cc32516a60f54734849917320fe41c5801717a6194c2f38c0b100225b442393a3087d126600b8bd308364fd2192c01717a6295cbe98c47064a302c2f3970a864b0c141ec937d305a0b246614017802e2e642c48c5b0932315c329974512ee47bc4928325161a11d4bb58211042a19e48a88c54864b0c942ed8c58864b005c5cc858918b6126462b974504d625dc49286ff064a2d4c3298a692372314a2edc32525ba2d4a2c4c01717321fe424c8c57064a2d4c3cb83a50f5a1fbc3b08c3f013204b42c4882913a226641f28fa48b1319640b98c4702da1d8461f87ad0ff2005c1d2986309ae184420f85db0aa216243524659905a316400b8b990932315c3f784050602194c47b878718a633f432c47618fde005c5cc840506021e741d6929512da4bd44168c5922e61d8462347ef864a2d4c1e892ad18b11e761928b5302da05cc34e8c468b13005c5cc882d18b21e1c3544017864a2d4c00b84990b124b7441a4589802e316c1928b530f3a633462c40178932315c1928b53148a162439185f727aa20b400b8c588e47161c04c45898932315c1928b530b1231643dc882d07324f5441280990d7620222c4d149161a126462b82e30e020c945a98a450606194c1e888970e4619e41cc97f30132) (ReplayFast.packedGroup 6 0xf3c6298b4c988f207c89f48f391e6111259fc70730d10d6e62d844526be0d6c59f88f3123d2cfe1e79142923f0f3c5bd4919a91e3b321adc44511e6316c2bc84450c06100426b87fb106a44ac211842504d63aec79f86d9079e2cfc5b9835b0cf619e4a528b7691e70f3c623457983ee2df2222cc5b16821fecc2a81db1a322f34a4c935f305645cc765845d0a6230045ed8be515fa5e2c3c886010aa616d4171862b1232247c47988470af20c742224d19b0aa316c67ec5e917b5324e30897f498b70f441ea98550bd62ce262cc61124d9315e6d0849530ea205a5a1c4250ff6134437c9061305907de5a181f698ab2d0c5be4c47b056311c59bcb37169926de4ed83d1136d311e623985518a717a45ac4c478bda615261fc64d0f05302e9d981a2967f2cfc5bd4807879a201cc2a4be38c06253a5e9c8bf12ee513a1bcd05b1dea06bc7dc437386f20dccb8b49e39d0a40dc4f14b9da07a3fbc0d690fa97333ebc0dd8ef096e3413440f906896a73f8482a4b0da0aa46bc7ff4a63833e068c4efc0e903c124a68118ed903523f8a483cfa3034e411246ec7b71bad196632c8597273522163cb87ad0ff224b4936841f07320c0c69093d50d3e361c2c783831a32170a302c4c90c091a0e085938e8b5f16942d7465b8c9e27e46ea45f1820604f4b7c88dc8b73128cb0143e7886a002a1a5c2f9001509ce76582f8843b0c845044119aaf6066a005c119001640bc10e834b1b6202be07180ae843b002c817834b023236c47c58feb037a430c4ce90b1037e4354791821d1ce6065c29095e1217243241678bfd2116219c1a988732dea597c869421d9e46002c817834b1f1604647f581bf21aa36c407194c721a6511c436851910ba59948674119801640bc1a58f8b023243540e48edd01c609cc791821d0ae2531c869421d801640bc1a58f8b023243540e48edd04e63c8c07c81cb218626748589569059e422c1a981491b8e0aa40c48e730236219c438887310aa231c6ec821d0af6160c30086070cb643242f891fb0a2a221208cc68307ce4324005902f06963e2c0c38f230b72433c25081191dba597c86985810ae2188c975411987ce4324005902f06963e2c0c38f23031239cc2dc90cf09da277c863818b217205143418dcf038e13ccb5090c30ae2216c869886b298e24a408c95e9062e42c44838d1a8b73002c81781871e461a0c1f390c906963e2ca8c90d3094616042b885b88d07002c341902e87cf002c8178683001640bc1f3800b205e148476e81871e462c342b890d30b1a298a586c00b205e0d2c7c5814509e614448674a63801640bc6ed91a4947f03a4a634a2d82ca5c5c9d9810323d2477c2c58d4a945740ec71d48ef8972386433491c08d070d2c7c580ff01f21a0c7f54429a8f223921a5c8ef1e4600d40ad8dcf1eee016476e8429090e5a7ca8b80cb01d20d2c8678e732162053c5158feb25520ddcb508dc710b628b46e190d31b0e435a515cf77090e3b740748e731456216c5f14a2b91de3c8c6e784292d3e0d2c858814f090e056ca8b90cf01963ddc02c803510d6370cb07947b2f92435c83e8317234a193cb0344299eee3b7421490c302b64aa45154429a186056c0f09517019603a48678e73085228ae0e08fea88530234861818b21725a8421488572162218c1b5908b056a030a50cc29d199633b443d48ef91de42c46e7810302b62864aac93b323be064c1b983771ce6434c8458dc702ae01245154a2d819a00cc96c4a2b8066056c24395170196038c86792d91db9286686188ef2162065421490b891df373c0c38feb0206056cb5590c32e2e477c0e290d50b360cf246ec58b0679213e2618d5c8d07061c791453b89da14ec477811a89e751fcb5043e7831239ca139c1bf030e3faa005c1db143239cc42781d500163d1c7aa8f8b0366435428c90cf04e62e6402391cd147e0f9c276918f0472058c08294d9024a41f43cb823b21160d94a2582cf046a64b46cc86131dc620821f3c3e703b6286473981d500163d1c7aa86831f1606cc86a8519219e09cc5cc8047147e13b4b4743e78472002c7c58f2301f2076c50c8e73109e07547aa81b321aa3d1c28c90cf239a373c0d284f311ba15c486989290fbe1f5c3e583e691bb5c6c436885d015913ce79181d500163d547c581b321aa14648678273147e431c8d284f310da217446e8a2c9433002c7c581b321aa07547aa91cd1b9e585caf0851f059e422c50c823b218a41f250cc00b1f1607547a38f551b9e063479180f90366435428f95e12c2e1a0c28c90cf04e62e640238a3f31ea5a3c2b891a509be434c25e931908f5213e0ea800b1e8e38ec42781911ce5213e0058f8b036643540ea8f551e8e213c71d818f1e4642c428c90cf04e62e640238a3f09da463c1c794770a75213e0ea800b1eaa3e2c0d98b0d21a91a0e01a80331e460634739427389421484864400b83aa002c13990d5035a06e47f590c302165aac90490d321aa187c79185a38ae2005a139c1db0016434c139857b0b36168c2d090c90d063c8c01a8a190946012c51f884f2d19286606e80cf219e146476e484f801609cc2d1884f2162371c1268da521ae19343f2484f84e6166c50c8dcf267627741b1908b04821f2486b46839b9e4ecc6a591e884e709cc86785190016434c13990cf109e5c5c50c813b02ba))) (q (ReplayFast.packedGroup 6 0x2b5205cc0050171152e002854a94bf001471442f1800a0bc2526c0051dad28960028d6294470014ba64a15800a41c2507c005166928360028d94941700146204a03800a297a500c005169d217e002885e830300140c049ff800a2a124fdc0052c3d27de0028a0a80ef001403b49f5800a28024f8c00519e527b60028cee93d3001467449e5800a2fc24edc00519c927560028ce0840f001410349c9800a28924e3c00519bd27060028cd6937f001466149b7800a33424d5c005199d269e0028ccc93470014664499b800a331a4c8c005196926260028a02854f00141534971800a326a4a7c005137d25060028c9691a7001453c47bb800a31ea3cfc00518711d7e00292788e6700145dd4729800a2dd2372c00516d119de0028adc89f7001456c43bb800a2a2a1a5c005128109ce0028aca8113001455e4073800a2ae2037c00512e101b600291d4805f00140174053800a0222028cf292195013e79490cc809b00143858cc2804340ac3af9026803f071c7ab401d83663b1200dc6db328100165c7999d000a2ab41a5806f159a545c02840058042007c002801b139204ac4f8401b80de0d2ca8b80530042001400d880d06960134027812b2332014441a801d13ed014e037834b2a2e007c002801b101a0134027919900a220d400e89d4804300141a58053004201b400d880d00de545c0288a1500e350348ae4051800a006c406834b00a2013402791991a7a076c41a873d1da219747ae8ebd03763f32036c01b2d7a2f2a010c053003e0e944db800500da1e2c17f80210f425c1a029c05300a21c4cb7f406d939217ac4e0401f93ea19dc00f834b00e20f94036925480e31c346b6406d8d8e01b403880730e6609cc2a7401f8cee13ec002880d00a2013456d867709f6001400f86e50f4a0c041dd89ab133617ac4c843bb84ca51841e883ba8dcb27fc4f889890bc226844f686dd0dca27ec75589e88cef13ec002880d0696014402682630d960f9413588d308420eec33b89e513120f4488390951dca3f1c15790b28cef00143d284fb04c61b2c13583bb3336007c1e8830123f2518438189a28777234c0298051144626ac4ff83010f4a4924a30897712ea47bc45682b7276a0eea15bc707056e10d46a244fb80360f6c002880d060a27d49bb401b971e006c0bf92168037006c00fca0f1445006e0b68005069601b40298051009a01cc1fa801b171e271ca08929512f6490427d801f0a9e133438986770a5e1e7cc49401f901a014c00f894f1b42269c39487bb1b0a1d4453b49c782da00144e48be313b5253e13582ef0e1e4afa27dc005159a2754010cc1b1549006e00d83e5000a05b41a5806f009a013c4a783d10bee545c70a401b874a4b7455683e5000a20341a58021009a013c03989c7141a485c37c9499168611dc78e897d0e7a4102002c01b000a13ec4198adf156649ec2f68a4c89f70d2c00d8ab300da01cc2a784fb15be1e4c9c144fb803613ea00ec05300a21cf4c5d401b94e20014418806f00da014c00e801b009a013c6ad8817103e06140f0857694e329c40024ac7831a621254cc565149d29c6418806d069601cc2a78a498e2e3de24dbc9b714920f3c5114a4987aa26da520c70b247927d63d98bd6934f014c0288a48800b269c1a5806d00a601340398a71102e00142a78a4113ea2ab2520c06f00da0134027807100e66104520400580a6013440b834b0a86497c0024a4183c22902538c7ff00a6013440b921694931a34c5d49a7934e2acc27dc5eb14e10d2e1a584fa934f461c56f43bb877626aa1a5ca99149201bc03681e10696007400d804d009e3d44308818523310eee566821513fd0d2e6e48ad7333e106c1a58ac7134e0854037806d00a2013402781e107750d2e036807108360be456b806f009a013c1a5899b03c247f40ed8e591ee614d4096861324ae305a56bcad713f6372420d834b13112b5e3dc841915ad2f5e028804f17ad2a6693d804d00a62a643ff98d909ae001254cc04d00a6636426b927b24be2a62524ca4909f536962f7801695af0c2c81a4a4980a6013440b8a490ffe485a524ca49105a13ea524cda51ea22b5c5568835103e206c524806f00da013402781e113c52926029804d0a6a426c5244da590662ab493d8a0c97af0e645eb4da180a6014438496fe9a7b014c026804f1a790d2e38e806d00e20aa4171834a91bb0d9caa8933b11ba108a6cdcced0a5536662ad87fb0f622bc26c3c1a1317a069268cc58b2351299e76381b703663a7245fc237069d186e53390d10c3640a2192d1fb06491d7e3108f068eaf5e6c9c542b985c60ae23a9c4cd1a310ae61e886dd0fea1c0413283f1057220043a987570306378405f88bf124a24e4c0e84c7243d0ae613287010fea25a44b091ef124a464415c981d0ebe02fc29897909a5702fc69549c5938a0be2658c79719621e0a6bcc6f904da1b5a100c02519622b541004d5b809a014c7a899a31ad934ae29891549a331be436b4c53860e0f94b988203068608dc3ed93e88f3b1ea41718e410f3a48143569164923f5c74bac86fc91e71eb49f480990fcd15e6b578ae4888b1e44bd4435bb0aa316c22283cf11e6247c1f981db18a615e41ad86030dfe20542988979108a18ac8b98fd098a7184462d8445079e276c629949926be1504b998717140611da629cc5b088a) (q (ReplayFast.packedGroup 6 0x354a5a8c7652d610ace2bb82b32c0241425a7c71b1a092d161369782961f1c4cc9f47bb804e008c05887ba96170d9448d4b019ca23b8421a8e14958b294c0174a69af2a068252ac1071c7e066a4f5c1a103460584a8b49cb8e52250a4dfc5f71aa61efc5df49a78a161b5a4b7c3030f2e5c5c887836f23a1259670390630c52134a08cca5f02310e561ca82091235250e3df8d4a923f041c09247f78d9620748f04793921201323a7c7af23951bbe3fb8343868a1bbc60a86ff0dba0d0c5e3874f168a52ac1ea878b12d2258449291532a7e2e243c98b0104ea105c9448f41181d1e4e1a2874f168a52ac4b6884712c2454c4b4892507aa1b743778c1505c60ffcc0e93e10886188400b474f8dde30541a18bc72fa61e4a377c6ef1b56304a377c017068a1eb43a78bc707e22c0448f87ad0e9e2f1c1a283f11602076c3778b45154261245c446ef8f2e0d143d6874f178e0fc4580871907a20fcc0ed86ef180e180436e80990ff20f940e78c0d0ad61e1c4b4896d151a211c221844105c20e243f386790c8a07d43088341053a064c822474f8f261d3c5a2893f87b605fc44cc6112ef51d3e1a286ef180e52ac4b388ad280e2e2420c98628ddf005c3778b0103b6527c3098bc722922e24c8a8c13154217845a2804d0f2e1a742ad8a1b1ef60c1c24a894e8ddf4bd41a282a911aa20b460983f1178e10645c49157168a27040bd8c53159919d60738d3887c34a9c1654345928630541a283e087d31a7c56543e198260d0c5e383df0dd10d166088675160230541a28c0f0f421d3c1f083e916890f863a783cd00d60f845e346758fee304433a826b131d19d644c8b45127e2e243c586ef180e0d14607862f0ce924fe49f8c1506865f845e3493f927e304244cc899178e2e3c6098343182a250e4198c5918212266c078833971e0b2a3fbcb8f18251e4e3ff82ca8ddf304437789cb0596272c609879714aa286c60a830506862f1a377c6ef182a3b2460846ef968a30443778b890256304c9ff8b890256304c3fb880d084620cc90846ef88020d146078c110e1e005c30181db248225e443f8793178e0d0c377479388025adca0683cd02da0c9c0e882e1017e4b521a2c34518211ba64b882ca8ceb1b3c02643eb9f563f147e14345868a305449683ed24da20c43748c13132659a450e8c0d0d220fac5e38451168a1b849ef8e2d160111464c987af0d221e5c4f587e30b1a53348ca83a119d50fae1a28c1524da20c43488709333248f21a2c0170dd2304c1a28bc70bc23a8c02643458dd2304c1a1c3f5068625cc9208c0f068a30441f5879318190d161fa834312e649046078945068a5a0c90a974516021e8c5c49253182d0d0e1e883f522ce21044ac896512de2d140b68c0d0eae5e4c9c584510bb20d0a1a2c3f50cf219d460787a1068a304433d9215181a25cc3ca884112fa2d14a55938518250d1633a83eb068a1bbe92f8c12868b0fd41e883448ceb19d460686ef18221ba4609879394d21b844d0879317111bbe33a8c0d0cf21b6c5c78c1314d226844a18b888ceb1ebc33c83eb0f2a30444d38c130dde4c949ac9669294a19d4580821108ea22648b3961512fa2d124d3c3eb18221ebc36e89a12396250ea528b008f27227458043eb87d625cc1fa9241181e1ebc3ca8a2087d70fd4b828c1312b25bec5a24343b27201361f5834318a201344df4343868631341f5804d0f262d446278bd1106224b44f283ed18921b849ef8b0b1296191a1a1c3eb009a005c6278bd107e20d0a3c9c3e50f2522164a588848c8f24b43768647083d0fae1f587938f2645e462747938f2631343ff90108f2701345e8801707e22c2c3ff891f169e31421f8c6dd07a20fc4171879311962514221862730391e4e1e88ce68687247c58541cf84d6269a026c3df009a1d3c02681cf280631420e7c1cf161631341718701009a0f7c3c98017312a3024c6b894322a6651a026c3df189e01341a18b96809b0d3402682ca86875c3c5b48c5085033ad44cb9864839f0f7c8bc81cf189e0f545a8932f16ea31420e7c28118a20f7cb5b8b9704ea005c1fc860303b65c645e18979161e2d4443f8389060a4cdc528834302da05ec0c3951f039e30f41a98acd03ce4062140c3df2d6e2e5c1fc841b265e2d441c590d91a36467c1408016937f2d3c5e8491f8ffe09ac3fc87190ea60b2a026cb9717760b249b98ac5009a106c6248c4d1616247c6258711137d2eee6288d3116ea0b225b4c7ff17762d441ea8b6897771ffc5dd83d116ea2f425ddc7ff16d12dd66278ac518921b843c3826f16d20f345ba8977151a0b2c05e89bf12764c4c7754b6996d225848a98b75802e2d3c30193e12e322f449408eb296d3313c165896f189226445a89093305631325a7cc4f002e306c5a88b69169e31244c882ca96d30f446274b4f89ca656a59ac8cb08812b7e36586c301ce027256ec15f13fd2b6e0af8dec95b30bfc1e7840a95af01cc6df4ad5820e6042002c00519610806002820085eb001417a42c9800a0b22245c00509152b360029114959700148124abd800a4a8a55cc00523e51af600286bc808700140214ab3800a45f24cbc005132d2ab6002914e954b00148c24a8b800a48b2544c005217d27ce00289f2946700145194a85800a3f2a53cc005314d29de0028a888c33001430c4a71800a) (ReplayFast.packedGroup 6 0x12cc25d8deb1be2012c4c5414d8c6218b42b98466826b0ddc6f1836b1ba217c41628137026a25046f8814d0b3a15746f5815301a6036467a8a5919a9053602e8df5058a04d44a08df1095a15ec0a6825506ee378c1b58dd106f60dd465f86330c6218bc31689430f0647a43268d171b220c7c0fe888311c612146f58431155603bc6b742c5829a0dac6e8837b06ea0d3402b8cbf0c6618b416287831a9619348f48d911a2e0c7c0fe91a111660e4a162c37b06ea32fc3b5810f058a054c6f584b913dd0b161bd8cbf058a37c406e8d751add0b1612a84c3198a35bc06a80cf19aa33d416195e082a701746fa84a3009605341b58dd100ae32fc319862d02a6379c6bb891b1b2247a401b8d1710960c7c7c1415380ba37d4251804b069a015c318862d007257e403488b511c2119c2b98393140a345a0a6c36b1ba209146c88153021e32fc1248dbd03ce0b141bb8de320ce053433b859b1aae07146fc414da0ce2724ba9405d997e057c02e814d155e36a41b58dd127b6054c126824504921dac0878dfb1b2236f42628d5d23ca079c6bb82ed0c9648ac91b4aaf829a08fc1208dd10fbe37ea129c1b71bf10536129814d00ba58840cf4253869a18cc31782531b52086c44a88eb0c622aba0a6c34d0c6618bc1298da9043622544758631029a2abe2bd8595117712246f5414d869a18cc31782531b52086c44888690092017468b803502be32fc318831b1aae03ec41c808b0122023c67a8cd501c60324baa814d00560c3c2ba8de7097a5e8c70882d31175094e1bb8de304a635bc557831b1aae3ddc0e08cf48b8f171c0264aaf84a635bc1bb8de306d6374402e8d170c6218bc2bd85951bd62abc6f3849f090a239444780658aea0192557c4bd08d217c62178dbc88d309441dd436f8b2a37ac025805701561294b44425386ee378c1b584311ba1054e65f823f049a09146d48dfb1b220dd41bd8c3e829b015ca3d4149a8f6355a055c6310c5e15ec2ca8deb094a1212032c15f0c6218b423384691df6127425584df1be237ec031c0f113e25b4202eccbf1459016e2188de280af18cc317806300ae35bc0a68153028e345c6e88d3700b60d341b591e91b5251cc1b7405b80ae35bc0a38d37029a345c0a98dd102aa37d40a18cbf0be1015e05580570d0634dc0a281871a2d015e05580571ba2053c0a48d17276634da02bcd5700ba345c0a28d3702a237d407d805b00ae018c0a186330c622aec66a80e900ca24c442a8837012233d41298aaf1b5101963ef8dfb00ca018c609c62f0c5a1a1a55dcd5700ba345c0a88df50fbe37ec07d805b00ae019403186330c6218bc316808f107224cc343405d8156017402d8057197e18cc318819319aa023c9d98d37029603fc6fa883710ae59044c08de686df18cc3168c128157017403186330c5e0d3455d8df502a2052c0ab8d171a6e37440c3810306d60dbc6ab8da90436224442c80aa98270c5c19c8c12815732fc0c98cd5011e02acb2084df09da379c6f890eb06792aee1a6805b00ae018c31986310c5e2aec69b81451a2e31046d4821b1122061c61e4c41957634dc0a48dd1028a345c1b28de3030e06f46ab4c3d9aae03fc41c808f1873064c66a4c15830e355a609c1fd1b212aee1a6805b00ae018c31986310c5e2aec67a8c1301ee042c0818d571a2e02440a788391ba222441b5821b1b51304e1a6806500c6050c65f86330c6218bcaac948b23be15ec2c58deb1a96121447488930436304a55dc06500c6050c65f86310c5e038c55d95592916477c2bd858b1bd6352c24288e911262abc609cda906d637448f4814f1a2d2aee0328063028618cc318862f005604dc16d81030552345c0a78dd106d60dbc6d48219112a23ac2418deb096e2aec8564aaf8c6618bc10c821b05520d34064802323e9094e071825306d653bc5578ceb284655e4910953698233ce478881bd1e19303e6f48f14981b0b0cb6f4c099dde301e60381c3037e3a6a603ceb103923d3a280c7fd0ede14025f8cec1035606d47574beba2ee107a5f1d4692d3902ee512826b0df2471414f80bb0412014a2d6c55b2a9a26642d64be1872207742204bdf8f6267025eec57129252efe2b1802e83ef07dc62a4b5b96b62e3c2f285dd19592d6e5e88bbf17ba2d6c1e986e105fe1e3c0b99378977f0b245df4bd78026578a5e8cb8f18d52efe5df8c15171e179461d4bc78c0e4a4a5dfc5e3171e179c6354bbb87be5cb25cbcb8f1875254e394833a84f709ec0bd83c6905b3004936861117ea2fb441692f518021c2c3fc85df179a64244a9449989322e5c5a98cfc905b20c44168c00893320b424c4b9796a612644168bf496ff156cc43800496a717b46d24afdb10238fc0cf44998e324c7430892f516a62bf438c931d0c22252c26f849916fe2f9c09681db1cc64bd43d6894b0e321fe426f83d91ee625ac0748081018a03c48e98d0e9567152453844998bc6177c24c46199566021430c4afd8e324c7430892f512961eb43fc879507b22bf45a9cbdf0bbe2f8257ec9e509be2bf45bf8be717d604b40ed85351ee6341c7e04afd8bbe179c9908bf495f305b40ea81a9236a06ac779939b0a322d4a57bcb8f15fa2bdc57c4953899a26ec80b927328d60a4c4a94af78bd62bda339c083010a53ac3394b898ae23c525bac425002241525b4c5f71592)))) (q (q (ReplayFast.packedGroup 6 0x188409a8df4807f017c6ab805d2766345c01f8dbd197e508c9c7802b0052008c08681ed1bf6094c15a8dd1141e2224b72886d04bd07b602e94230af6056c05593b31a2e00d401f8dbd008a37c406f86310c5e18b412584af0e3e0dbc3428df5126218744718df9090a49c46f540ab80ba4ecc0228df1007e36f4317862d0156508c9c7810d03da239c44482b51bf6092c257871f0d090ad601180290056345c65f82531ba2283c12481fd2dca36420f6c05d01564e3c0868023005200aca11805f1aae4ecc68b8cbf10da07b46fd82531ba2283cb72825fac1e3642129c55f0f9107b6480805d0156508c2bd93b31a2e00d401f8dbd008a37c406f8057049612bc1b785bb1be902ae01f8dbd197e35bc219843b1bc6374470089a52d55017e02e93b31a2e00d401f8dbd008a37c406f80570d064cf4aff924d1ade37446fa857b0c520924256825312062404445891113ae49d40fe81531bd601246c88dfb1b52079cb3b404580ba01146fa805f1ade1a0c8fa93b300565a1c0d1405f808a37d402e81d52bfe47d49d9802b2d0e066a022c4bb007e36f40558d6f008a07b40ae805e83db01749d98053255203b40cd413d889e144c324967703da269a02fc43b1ba1011611c808300fe02ac6b784bb007e36f402e86330c624aa409c813f2766355c01180f70af6345c02280351ba228045588dfb1b5212c4024805f11a233d40488836815712ec01f8dbd00ba015c319863102b6331434180f10472355ca11938f276615ec01180f71a2e00d40228dd114022ac46fd8da90962012402f8cf501a202448ec405f8c66145451e8dea808b345c011862f0c5a01146fd825b109e36446d4831f292e0aa415780c919e9011668b8d5702a624cc4349446807f017402284bb007e374402f8d6f02b633144a0823904ae37ec6c880ab1bea054c49991a103fa04ce9d98d168157056c02e8cbf015604f408ace031c01017e022803f1ba2017409981151a2e097c6fa8add1bee08e412b8d5700be364212fc05d0266045468b86250b45087e9268d568293145467a4133808a00fc6e880ab1bea189409940ab82be2b744a0823904ae37ec0558d90807f097401f4133808a15ec0a48253096237ec4a08133043d094e02b85ba843f011402e8cbf094637ac6c1844f0a2637e432481b7100a405467a41498b66011425d81491a2e15ec65f8903111624440a98dfb12821d04099821f00ce128c0fe8deb1b22113c289962d2c7613c210fc1d504bd05262bd80f300ae056453c894100a637446fd823904ae36440558df500b712c46408152808b37c40a48dd1043e35bc0228df5095a18a402d857b04a635bc6f88df50c5212b402e93b304bf37d46b7805d00ae18c4317825f0b76240c47d891111c64aa40a98485010637ec6f58e010862360c39f8de31bf2570c0db8cf484bf35bc6ab819b035606a46f18cf5012b025452e42538af637d408581031aae581468b405b843e35bc02d8cf504a6042c0d48d5684a701740a0405b84a6335410f8d6f0292374404a8a5d00b5094e02e8115043e05040539684808b087c6b781491ba237c402e8cbf02be12f40228dfb200633d41298da70279094e2c88252808b057c06e805d00ae18cc318824d095e097c6c8825700a6359c0758cf519aa011401994dd011a0dbc41b80f70279097e126805d006e0dbc6fb81151aae345c02fc05f03f9087e0a48dd100ba087c6fa84bd13ee0eec2348dfb06a2095c6c8939b015700dc317862d01560dbc5e788e8843f03bc0ad81491ba237c402b86330c5e12b410f8f2700a636a411c825f04ae01246fd8d9102a600dc4988915122201a442a898b01a6086466a8cf5055250ca10fc4ad02b60174318862f097e12cc6fd8deb02a659ac498414980ba32fc12e8446826b26a46fc405d826a36a41bd815d06ce378c0a48de700ba08e4120823d1bf636f43af80ef01ca35bc0da8cf480bb087c68b80350292379c1bd815d026a36a4024805d1bea0d3402b86330c6218bc10d8895112623ac15a825905da36f401f8df1095a21340658e37090637aa01fc4bb01e600fa176c37b056a09641a686330c5e04d46d4821b10aa087c68b80350292379c1b38de3009201746fa80572dee37c425d8cc5086635ba15ac34d0c6618bc09a8da9043622448d0862d1a92364211dc6871bf5087e1bd81351b520d34319862f0c5a040c8f494d9062e364411d947482930dec09a8da90292345c08182ed047653646c8414980ba37d4254837b06ce378c09a8da9069a015c319862f0ae6053446f88e1112621c410d821f047a0aa415a8dbd19ea039499f814886f704d46d4805d1bea0d34319862f1ba208fc10d8891111e0dec68b83931bce119e254814c8727374409a8da9047e0d34319862f043622448d0837b1a2e07f46c893db00ba37d444a891502a637ec25f864f2dca00b423b41fd8c6618b418f81fc86f701746fa8dd1069a18cc31781351b5208fc10d8895122a054c6fd8cbf05da379c8f4837592361ecc32d42ed869a18cc31781351b52086c448888f00ba37d4318862d058b12a42b6846682a718bc316824d09621a1a09ac3771bc60dac6e8805d1bea0d3402b862f0c5a04d46fd824d09621a1c49989151222223c45b8393086210bc18b8d6f1b7a47a40ad80ef04a2345c029831f1b220a2c66a814d1bce) (q (ReplayFast.packedGroup 6 0x16c0b2805d1bce019425d86330c5a029c029813304b607b444840a78156019202fc06300b601b402e8de700ca12ec01f8d37008e015c053885500be36f406b884d1222036c6fd8133015703c405540db80c6304a02fc05b02ca01746f38065097600fc69b862f008603cc4ff8f2704ae017a053c06300b601b401f8d37008e015c317862d126220f406a80d71ade36f44fb823a80c701746f3805b02ca019411c89ff1b7a092412582431ba237ec6c8864f130d016e6fa806300b63352031c03f1a6e064c0c680db1add016e032805d1bce029c07f8d9100b6096408a405b814e03fc6c881fd00ba379c01f8d37197e18cc3178dd1043e016c6fd947d0c9e00b4229844f066662ac4378deb0f060dd425180630cce23a46d488932d29016e0a6806d00ae016c0a98625126201146b7421f80da01746f3803f1a6e011c3198631005603dc082947d1aae37ec04798e302a507f6032805d1bce32fc11c81151ba20934124823f1bf636f46d481f9a8fa00ac6bb411582c65364082966d034103fe02e8de700ca12ec07f8243048a36f46e880f314f103fe07f86251ade061c08a8d5681ff053402b80ff1bf612c402d8dd12d1601b402e8de700ca12ec01f8d37008e015c93a8b83019629e46de40ff80da019402e8de7007e34dc02386330c6218bc0fc8dd103fa35bc0788161030e41b46ab8da901fe023cbe18e0c83fb04d403241f980ca265c055411580ca00fc69b81bf037604520a6c065007e34dc2bf85811bf214446f5406d80ba379c03280351a2e00dc6c8803319aa038407684f90c5e0ebc25d8a7f08f601b48a040e181da12ec0b28a7f00a501960a681fd03f235bc01f8d370362378c3448dbd00ca37d402e8de701c232fc10f8d17087626046e8421f83f253fa070c1fd029a026c0fc8d6f00ca37d402e8de7007e34dc65f80e1036206cc0648de31bf20b4c4d686f3129905360fc8d6f007e053469b41fd83f235bc01f80db1a6d07e602e8de700ca37d425e8df1007e34dc02380570c6618c40b481f91aae03fc0fe8cd5006603640478839106e215c10f8cf501c6014c11c884b094223b4b698dea843f00fc0dd8d36812300fc69b804700ae18cc07f80350c622f5c0488cf50236219c471862f037e37e429088ba83fb01746f380651bea12f40fc81fd1e0225349b489cd0bb20b2a0fec05d1bce13d49b241f980ca37d40c38d17006a37c401f8d37008e015c317862d0312335470080d90fba1f6410f8dd080cb00fc69b80651ade07e407c80ff182a345a0fccdf100ca35bc0fc82531aae07f468b80570312335406c84ad0c4615c429d425383fa345c256874683fb07f425680570c46011447d85ba83fb00d40198c391a2d07e60328d6f1be200fc69b81f919ea06ec6ab8057030e345c2b884f3031233520fcc03f1a6e15fc0fe8df880cb37c4256803f1a6e18a40fc8d1700ca06cc6fc4065807e34dc01a8065035e33d40fe8057120a16ea0fccdf1007e34dc0d381af0366355c67a8df9031a33540fc81fd807e34dc2c085211bd507e631484ad00ae00cc03289052439018e318862f0b02121202ec0631bea18b4318805d058902ae09a8d6e80c70174318862d00c6345cb3c81f91be213041298d6f02d203c4029823900c6345c255849f015637ec6f58891132e59348d08dd103fa3642129c1f9026a37c210fcdfb049a5d820fcc6310c5a01740318d170aea3bea06dc1a71aad018e02e80390c6218b40318dfb0956119410f8d6f03f23744129803f1a6e011c02b862f0c5a010c6de824b01b65a920fcc21f1ade18c4316805d00c637ec255846509be10ec6de84e91be207e4700425f8f62170a10fc62d0c6201740318dfb095611940c984ef19a9018e0b2805d0c6218b4262821f08ca137c12f8df1128236f43ef8dd10876018c6b7425f8c5a18c402e821f09d21192129c4e91be1087e0b286330c5a019c253849f1be237ac09a8d6f015603c4448964d03db46840fd8d90826b00fc69b81af0366045667a85191bf1017602e8d6f022a129c24f8df1026a37aa0a6c1af19e904d601f8d37035e0522099c03f1a6e18cc317816513ea35746e896951b51045602e8d6f11c200e4032c03f1a6e011c02b81a7035e06c46ab8cf51bc61a246de80db00d2092411e824b048637446d48dfb1b22079c1b282cf26a1017646b803900ba01946fa8573008a345a032c8db10b601946f894c701c603a467a962519a901960b488df112602ac46b88e3122200fc69b862f0c5a03c426080531ae608e42bd86871cea37ec6f589971aba0192055c03f1a6e18bc25484a70956127c6fa8df11bf637ac0b480f1109e265c032d64d00bf36a46e88e0d1b2101764708871007e34dc02e94931a2d017646b8039008b00fc69b80470c6618c40c9818719aa355c04780ff106d00fe02e813300ba01143418d5701f600fc6f380570c5e508c2bd805f11ca39d46f585951bea15cca64846680bf011401f8de7111e119c0328df4808b35bc02e80451bea57fc4d48d57035a37e2022c04500ba4ecc68b803f1bce015c2548573029a223c47088fd10e216dcb19857b043d011602e93b31a2e00fc6f3862f008a37d4254861f0ae605346fc88d711c2238c43896332e36355c07b924d1b0615ec67b8dea808b017465f811523e900fe02e80451be202ac01f8d6f0c52) (ReplayFast.packedGroup 6 0x69c7fa818d1b0e1e5c21d90e5015642e2036c16500b600347d290471c0a13042e1825f0b0e034c036975f020a017a036c16500d901a60b2805b208e381431391130982170c12f858700d2034e6ee833c80d3059482386272226130412f80691b0e01b63cb80771c7501a60068fa5208e063402fc1a71fe9016e006927680ab06cc88c404b9bba5362007d1fb22b251acabb9150801b003c823800d2232614c0dc81ad220e3fd43448a2a801f012c0c38ff5001e445c1a39113095a003488c861d032639dc27696908097003c88b8f3302a20d1c88984ad001a446430e80550af616ec47e885900963fd40c484111cee5a84774404b82da3ccc7fa9117223205b48ad804a80ab003c88b800d22320c6c7fa95592e2e043c79985d5009715c42e3400faa32003c2ca91112226128402a804b0b16165c2bd8e0523ea19649d9802b021a3ccc669800b01be138c8858a6111d600d47028da70fae3dac870814f00d1015651f8e7700aa068c02a8f33001e04dc2ca91110b16003488c8e0508223ba40e691072d560ddc8bb8cd321c242640058dc7029e0abc7db84a50fa6446a02ace051459003e0ad813b06363fd40069119021e612c07182db1b964c546a9400d801e0034870814d1fea01542c881172c1a3ccc0a7967f2222012cb17911300be016c51f8e7680bf438411f8249049a091407090992172446c840805f2215016e3b48ddb22150156007805b00aa39dc06c806c80ab016c06980552221034e2908ee9011f034c08a405580aa442c007800d21c205340c98ff51e66445c0ab961100db0d1c8894055801e0034870814d00b6064c7fa8f3301f6445c2b880552172511c438890502b60d1c889926501a6118c774911b097e400a02acf3300aa01846d980df00d9016e88b800f00b639dc0c98f330ae205347fa8f3301f600348708157011e444402584a310a2092412290b905164202047c14d1fea03ec00780e9001a43840ab815b0a4204cc02c885104720934555911a80b70034870911702ae05347fa800f02b6023c88885a10266590cb8b80f71e661444889813500b613ac88580db01c2214209ac03321c2445c0ab985101b6148407096691dd2212c26f96dc811f05347fa8033001a438488b808f1162216caee4103ae2e05249d9408f829a3fd4047800d21c2003c0ad8249049a04d407090b92236040c4a09112829b0034870800f063658c40c3857b222e35c479981891cee104477480cd0ae20d1c88b911324ca13b4592400d801e05340069106829b5a7c424400d829a3ba400681c11fe900360a68ee900b2003c702899906361a0cb188187031216841a6836b222e3ccc73b9111213205442b884a3001a09043ea911a801b03344c2885110aa0034a7b414d9eee003a081d10b30a22c1a007d047001e040c3129116820758c40818117029a43848238e050336585c28f843b052642e2081d6312e7d003e007904702a60554888852102aa44440f691170266411c007809100b25c5c08141ed82aa4444b188ff5208e06a40acc5211dd1055682381552c623fd40ac90e1035206acb068ee9220e008c52e843b001505660aa814dac623fd4823800f029905560079717222e128c823804b001e02440818153b31a3fd40a6c1ab2882441a081cf33222e15c408140e1a1c209140704103a08e00d4870843b217205548f390e1047e091484c908103ce58ac4af40e181c24202007c1031e66164488b85a12222128c82381550af605342b8882525d623ec007967a829b16444c1410382b2040c2cd8e05027205264a191e8826b05640818e05047e093412290992236420432689e6826712b408ac5112225042616089492336338c0148b0b2ebd03fe1a683531be64262070d0e11c0a08fc124824d213242e40fc911a81b7012c02c85212221033e0fa834b03120a72055d00323d9029e79981f521c20c641c28cf881230374067806da2261464774406593e63b2c81c4063894612a4888844f2215017e0f3864d1c0a018c02f90e123c6441c0328e3f1bae3fd40de8fa480cb0db433340638c9a095c7028103020a04243ac82c305823a2a02fc9f7222e055c1c484a901ee008c01581e708ba095c7998a0f30a2083c145863d1cee13bca64846a80bb0374250968e80b72e54a3d40578986151402940458e3a344201fc065008a345c02d8df5029a04d46b78571007e33540c480911aad00fe02d8df5008a345c2b88065029a00fc69b80f900da011c02b86330c6218bc5ee8bd710ce02344718cf50a2a22ea02dc06500be33d407380631bd6016c66a803f1a6e011468b80f900da01746f384bb008e18cc318862f0a3237e42c1848911ca23a441c8893011e06cc6ab81cb1ade61d46f1816905520b3c02998f31b51017e0318deb00b6335401f8d37008a345c07c806d00ca01746f380470c6618c4317808d107e20e444988e50912017c2418135025a37ec0338d6f043605a4078906d1b51018e03285111bf200fc69b80650a2a072467a405f8c6218bc252848280b701746f3806509f212ec23d81351ade082c4fd404580ba379c03284bb0c6618b402d8063008a335427c80ed01c25a1c23d8d9100565d7c4be81fb28e204ca022c05f00ba379c0368065007e34dc0538dfb094a37acb34851109be37e40558857008a06cc6b740ab80ca5a740a440a780c6))) (q (ReplayFast.packedGroup 6 0xc4c08a80b1005e2e3c185876d0eea03a414c94c70fce03a40f0883514d6496c09942998eea1db44b541fb83f60d0ca14826f07920c2c153811529ce0c4c058802f0eda1dd43c08299010605a4a4787e70c9e135422d429993be04520fdc343285209bc1e4830b054e045414c94e7062602c401783330ffa11548628aa903f6207482042a782ce267a0fdc26f06860f2408a8a91054e07ea1a1c18902290cce1998114854f096c153433383125092197c02d1ded0c7e5af860b16f90c6e3d7919c8633096c3fe8a4f12310bb60bd8acd01710b4e34193b3034904561378115238a1ba2162c1632f490ad6a5b8c2533b230ea001c17902fe644c00142b18c5a18bc61842afa20215c4795425f9dda3eaa129ca4d3159093e01180290f7e3452126cb8f18dd092616795fc848b14c46ff424380ea419c5474241a09e3d942c0904a847f1eb4886423bae2e4ff40cd42398bca0d0a10fc46108be510a10dc543304d0276386809c8417116c0174201a39e09c44ea838283fb158422d41fb8eda437a034c16700d1019e05e806683f31fec2d641ed8f2e18620d8c7f5225905663fd8b7e82af315c8b84155805a08020a9c3f70f390536206841282931efc3f74145824e2ad209ec3a52345036629180d8826f0f943dd41358ffe316a099c02d161d045e1278808822b1ff4900410f8da62b7a07fc7af117103ee266832e81ef1fe478240eba1f24912072c0eb176d038653586a281bf419c43d40db8b1e3dfa06cc0e521d9034e1438502819f022429f40af8ef60a0a055c7cf1475029e8188f6306a64062048c17b005d023e65b8b5b193901b637584fe80d305a489b40678df201cc709936480c72a443b6877513ee1f8a030c76524a1017e7d88fff037e44c202dc139027e157c0868aa680ab114c378404b8a3619d2007c7f90a36039c6ce84f70ce900360068fa5001e012c823809100a9012e02e9117001a3e9402591470b0244440ac805d222e00347d2804b0b0244448a3808f001d012e007800d1f4a012c77480cd0376016c73b404b801e018402e9117001a3e940258f3301f2017c0c48e7701b215c488992eb0a32019a02fc00f00c2017488b804b1e6600347d28ff5037e446428c92652c09003e02e800f24ca017488b804b1e6615c4031800d00ba445c7d28069222216040258f3300da47b407880f9028a011c428805f221610a4530406980c60034034406d80c6017488b800d09464444034c5113075018e02e9117001e018c033c6172231017e25d805e80c7003c02e851924c9017e11c80e102ce014a007c00f0096017402f91170ae23cca02fc05d222e00347d2804b1e6603e40a28e0525d6046c25684a90962128c03188672226442c88d91110c9221cc2898dd9069a04f484c835506a6441c8708675132e47b2007c05d222e00347d2804b1e6603e402391470b024444007805f2c52045202fc00d1f4a012c79980f9028a003c08d8871120a017488b80670b79003e02e9117001a3e942c091110af6012c007985080bb017488c800d1f4a01a4935405d80be0174889800d1f4a012c79980f9028a01b405380ab2ad2062477484f31ced02ae053806d00be0174889800d1f4a012c79980f9028a00d482391ed03625b7c883800b0a42046c888886d13ae08f412482432132438484083652a45029e0068fa51fea029c0d39046814f3fd4036805f00ba444c0b4800d1f4a012c79980f9028a011c0dd8ee92bc24a6c4ce8e770a42002c87080d9222209248ba406d814e01a402e9113018a01b2053c0a700d301a4b2f8ee900be012c799800d1f4a531c0748e231ced029e00691ec80d3017488980dd176a411a02fc05d222600347d2804b1e66051401a805f208e47b40d380dd036606c47fa9119220e1a24005806d232a15ec2c69111094201a44eb923510da0d3450483171a3638ea034c24b049201a488d406d801a3e9482381b1220e47b40d38ff50d12002c99f82cf213208f40d991190a42444406e804b1e66051401a81db1c76465c3ef8f7480d31f7c870405f80d22ed402f4069801a597cc1d405f80963ccc2ba910b097a35cc2bd805d222600347d280f9028a00d4b3f9111094201a46ec8b2f10ee017c070406980ba444cb3f91110942012c7998575221612f46b985870af605a412f800d1f4a01a40c48e7700da420406780a680db128403683f9220d01b61a684bd1c0a01b43ef87d704b20cec8d8406d801a3e940258f33028a438407080ff0fe63ba2034c1690096298a02fc00d1f4a012c7998145006a011c1a587df0016446c06f84af05610176a8c9047001a3e948f681b30a324462025c04b030e3fd40068fa503763ba4057804a80b706247fa404b801a3e94823805f0096445c02d800d1f4a411c0a38047020a063473b80d5036247b488385190d12444c00584ad09da10ec87094d91c6a4202025c16500b600347d29047028e011c702806d2226037402e876b0ee6161c2e1875d093a12dc262910b2222446c3f18039089613a40259081048e4d24bf8405d9c0a01748708ddd0f960cf202ed04700da444c06e806902ca00347d28147008e017412f87c7093a12f488d910b049a00e4274968e80bb01b4889806902ca00347d29047028e011c05585c30eba12dc262910b2222446c01c84e9049a0172055d04702ca00347d28e050b7e) (q (ReplayFast.packedGroup 6 0x4443ed87d10f8a317c3fd913906c6498c178933509ae174c2ec8e3f0322122cc45818087830c344d1436385e21fecb4d84732c8e38fc8c0433f9e6e15b42b88f34862b414cc45423d8a9e17e2058c99f2cb607ca052c5610ac6122c4a7833f005e02c40ce899d014907c6189802e83d7092c11e909c822307ac08881672536277c14e4111971e0c54b9987d10f8a1fec56a81f103d625c41ad81110fba1f6c2a680171e5a5a6c62f84b322925f345c787dd07123f5c7cf8b1518ee2d74be38c74862b18440f842f18ff6158472b41f1971e044441a41eb971e044441a87c50ff61f440f88e3f29b218443e881f10ff61f143ed89a315f607acbd39139202617441788ffb233e2674040907a85e3069438b90c483e31f143e881f1033e059c53141f18ff6041ca6c41ab971e20d20c0cb8f0c2220d2088cb8f022207c441887fb0fa21f74a2a83c103020d6c0d587d10fba20c4398873907820604a2a839d0ff61f142c1831506c6275417884db20290bc6a2a996d00220bc405c81f9891a07e218ac7d10fba0c520c0c30b1b6a54d41e2856103010f06a2a835f062b117c05c41aba10e26640d5411183e204443ed839d062a277c819431590621f748b980b883e304443ed81f1062a05fc80f83c715525b8218ac73109ae46220f8c11110621fec3e287d10fb607c471f8dd7171e0d6c62f83150696637c84343158ac642842ec41f182221f6c66d81110fb607c438696e083e32e3c418842106b61f7457a9101022243fc0f88c5f1a361fec99a87310e7229e41a5815d0dae3cac81f8f9d139203e431484152a421ae487e41f1862a09b40f84315971e04443ed901f266a057462f834b06b620c43fd87c50fa238fc18a8421210d0c5636a86c308fe421a0f8c7fb062a44e42b0848a82231f7408888311ff602e2088c5970e6e1fec39784d70dae20c43e287d10fba286c0fc81f10782145469284f9062a108c7728111021a491a1e0cb8f06b60f048b845978b2e152427d459790622e3c2a38834835706ac2cb81b9038a3f4a2cbd03f035a3fc20d5d1031fe606ac8224459884a1c3c13582d906ca108a1d7c7bd06064f6cb8b97ad23b90b461cc82d107ca4f6a19fc4590ac60eba168c3990b2e0cfc1cb820304121bb4181859b232a170c67589932e2e1ecc40783830082338c1688ad08b370e642cb833f14960e5c68e88310f661bb418187970fce02e434f873f159655640c9880f27a210922cbc39907ca246a2cac30d2fa116461f2982c820b06840d281130209160e39887391e9112563cb8159092a3dea2bfcfd51469089e1138d3a8aeb2e3c29f8cad0c02321229fcb8f0c06182c63b453ba2b21f9a165cb8f305a0b2a291c1870bb1134e0bd9392848b1bfc1228720886748e44e8405186ce0574802404f8f4a4fe2010c021009e187c02844318c2a41ca209c4d3082610cc218843b2165146e2298bc885474a5c15145038e2e1d4a27fcd1b233d13e61fc84010eb513de2138a6f084513d63ba87cb23a106c62a9878d0361112e307844a89e718049f744eb86020854382920289c7076c23443458bda17ac1a244dd8f5e04ca25bc7b30ff61e5c3bb85db2a11128e0af84a2895718d433743ad85fe10341d644a98cf6490c491801a894f10e433043fd87fa2c5a252c3cf02e60fcc69340ed80fa03b424444a3a7361ecc887406982ce3564034439183ae0e4422044a1879a242224fc3031b2e452c11685af0d1512269fe97170339119e23390590ae23c5a242c029004638fc0374483926e4a7cab344778f224d0a235d18d30d111a618083f90ab2181c0b9923310fa2bfa169c2d31815119e2b685751e3111961fc8b9088c7118c72a907288c7072c0dc8f7288bf1efc8094455a1ba207c86c445389322bda225c7b72e660562219c389079a10dc269401f946e302400f8eb6885b1c6490744299d822fc47f681a91dbd05160a290f11f2e15f47c8441389a642a42168433214d06d60da81ab1d59104638e94ae86531e5c194878287ef063c05c404f809e40aa082c10506790fa63bb896e87bb3ff47fb871f1fc50f264bb921487771b1cc5b43af89ba00ba1c9cb8f07262ee21d4c4011a510e4e5d785eb17350bce9b280bd21c507b6043807f1a1a014c4fa8e60821301dc0848e2500ee042475a91e103da4f5455441ed80ee1d3434f87df14a2048c5654109860a45bc1c9812307d204240bf83dd00ee1d143648d2123c2109c83582ca82130e4c084817f020a1e5c385931d125a20842b284592479042697a87b111a61e5c18287fd024607b42df84e705e2264c2138109073205220f6d3d50f62109c17981ec87270c1437a438581a2227a176c7fd0a1e039c7b4809c84b3146428a85a880ef01dc0aac3a10246294203bc259073e01dc35097f30fd220c4182808700fe05549bb8a51030e0bb212cc5490a8e014a03bc305098201dc8e891a702d609642a4805280ef01dc3d88a2680ef05943cb83850e8601da1c2c305272609bc56343219e7a0c84841437b94da2c321bac62f0e061e841d4893886df188c2d1436d91fe570c16386ed1fb90dae186988886ab301c0e581cd038a3a3a1a9c9cf08f50d4635d8a8086873c3c7f385731fc90cce1e1900a85ab0b54b0b82d6853309ac15186bf143107ee08a80e9233e07ecb9586f317760d0ca73826f0792) (ReplayFast.packedGroup 6 0x18b40d8484f801a3e7440f8fa2909b15ec0968d2287a725644b983d3289e4a2c8b5484b8c224a1a0eecd1f0882099c0ee8bd690934cf4c81933a8e231c4494e87db2ecd0cce1ef937318320cca0e0ce871e2506d649481b51f9e24a40da81c11d7d20fe3e88998906f3f6c851483586f6508c745410987b60422416c7890ddd0dbe5e4882106dd209626b96b2904317ac37747ff81de5312368c7e700221f82151c6ed060a134c52b826f28524dcc1ed87fd0f2e4fdc6da93d3105e063455e81092ea60a8a280c583191e10c62f5804c87bb0bf4bee42db9aa610c2111c2d10355043609d813f2182043416d822328ad07e61f688790a01027e0fc809f32a507e606492670daa654a0e3c2b507fe18da083c75f185e3694310401d8392007205bd755221e00ac3689924814b1d741fb40199d42263438f8019014a3ae40de9056814b071c0e08f5880332634750871f17320f72008c7d10f8a004400c80a50fba18441f280b9020e286c0d2819f060e02dc4a781f914e100660528011104220c400c4379848e3602072ca6706f100661cf83a12fa60f944d187ff29d209b41019731234e00640d080e5250d00660c691c30032641a410c0a500221f143ee83e52e66056405c4809884641ac21348018a8e2aca19bcaa3120e3fca083c7fb066e041c19e855b01710cd619a98be8fff268ca7482032942469c50f85d6800b1fec5df8004832b00940148b12814b004405283a113be4a6c1cf94e9040629943ff819505391ffe1f281a28fe714244d58c60814b00441d087c50ff6277c94d83e5053a0ce4052833a8b97172c4f647ef971e2cda18fcb8f063d1f4e5c78bde811f2e3c04743e1971e0f823e3cb8f105907de5c781f686b72e3c1ad47bf971e46da3decb8f15a504f65c7813c8f772e3c7e341df971e077a3cecb8f2eb91da65c78f848ecb2e3c5c3475f971e340a3adcb8f19811d665c798548cd72e3c3354753971e46b231bcb8f0c6d0ad65c782b48a5b2e3c2964747971e450a004cb8f00111d065c7994a8e632e3cc674721971e5e3a385cb8f1ec11c165c7978a8deb2e3c94846f1971e48ea374cb8f25a11b665c78e4a8d8f2e3c64f46c3971e2a5a35fcb8f15251aee5c78a468d472e3c5de468b971e2e12343cb8f17551a165c78ba68d072e3c58e4675971e2c9a336cb8f15d1199e5c78b188cc32e3c53e465b971e32a2326cb8f1919192e5c78be48c932e3c5a0463d971e2fb231acb8f192918ce5c78b7a8c632e3c5884629971e2eca313cb8f16d918965c78ca48c432e3c656461f971e2bca30ecb8f178918665c78bf48c2f2e3c63b45f3971e30b22f8cb8f163d176e5c78b2a8b8f2e3c63f45bd971e32122ddcb8f180916de5c78cba8b5f2e3c64145ad971e2f022d1cb8f196516865c78b288b372e3c65e4597971e30022c1cb8f193915be5c78c988adb2e3c65c454d971e2cca259cb8f16f912365c78b5e88ff2e3c5b34473971e2dda22fcb8f186d10865c78b08878f2e3c61143c5971e2e4a1c3cb8f16990dbe5c78bcc86c72e3c61a4361971e290a19fcb8f19210c8e5c78b22862b2e3c61942f1971e2dca14bcb8f18f9097e5c78bfa847b2e3c65741eb971e2e820f3cb8f18b9078e5c78c6683032e3c631411b971e3112088cb8f16b103f65c78bda802300441ef8110802304443fd87c50fa203f41ce839b023600444d194e904da44e4809868b15f65fd40c885d1062a1f14c3181aa80231f443fd899902361f140888ad50022065c0c8836280232e3c3e887fb023603f43e2811115aa00441b091390ac615842e580a50916079c18a9863106900460c087c50236078cc31801083c71f443e287fb0fba044456a80fd023626641c3878103d61f6cc3181e283d7062ccbe41e3971e1fec0ce85cf106a1c7482981e30a32407c4c741e38536303c705803d1c6207ac12f80351d2612c42b888a3002e24f40ed8e668303046cc64818082bb42ec5769026823703f43e887c50ff6044456a83650236057440f8b4f084905765c780fd06ca04443e8835f0ff637f42b0856309165fd44a785d103e60a0c40e84251d4a20d208dc7d10ff637f41af8365073a07842b0856309161fec05281f3052e0a540ce85d10506207475d842481fb1f443e287fb15aa0bc40ae87810ac6122c07e80b1014903f63e887c505e204440ae856309161fec2ad8fd70f02317c68d87dd15aa0f342e287db0712050c0b3836f0322253c2e885cd03c60f141e3933f131e58647658f3f229a13e49b4823d0db20a5c19f86ef01fa046c7d390490366447a08dc4ef24d239e207ec90311fa222c43488d90be62d544008967114e03f478f8f3508423cea07ec11b023e524c07e83231f4e3ebc210c24730150f1e3e287dd158238742b8986309f215bc00b43c58846207420f88311af20a0c11e81f3002e0b3c56085711c390dbe0b387fb02ba156c7eb87d10f8a0bc40888c5f15aa1f6c1b18423083e20c440f8efd1b7228d416796a319410d8e3fd85770f36147c0ce9617050d057608887dd0fa21f143fd87db22720f140b3815d06c60dbc2bb879b0a3e17621b7d93d08450d8e62f836324c6358417887fb15aa38fc336848b06de0f1cc908422878f5d5c1488eba86df06440ae81671a36107c06483c721c6173c8218ac11c3a0dbc4f143c78ff6174c18a8180878b))))) (q (q (q (ReplayFast.packedGroup 6 0x217446380ad0bea44ac26f84ef00ca31e4b68912112fa086a0cac18701ae0f340a7c02d0329035e0fc818700c6053c06b41f9a0aa10dc87481f9058a035a0fcc3cd0786053e1ad900c81af3cf401983cd01ae0c8418e8257051a083c874814f06960a9c3d99344829f0f3401980d70d9a0c8206bc06306b6001423f80d7017a07e421a40d780c63cf41e68e7b034a035c87494550065035e1ad800508fe00cc70b8437029e415406b84df0df2189c2ee811f10da2174b4e80ad1de644acab4850f057d035e1ad80050559018e01983cd01ae43a421b905500c64df206bc3cd00664dcc1d28f3d000a09bcb9188491f62035c841832107ae087206bd33502ce1b32019c00b07ce39ec1dd83cd1f524154019912f233e3fec071912b1de60e1442b886110c623c4256800b01ae519417184ed0a790f9e1dd83cd1f5241540b389de87770f9c874435f879e2bda19dd24d15361752156c38708fe07e62ef8626837b1034ac48812825340240de8fc881b707e47074033aa3200ca02ec6151aa641fa019c03322c101660638ac480671f7c3ee816925361d3406d89df03c25a7cb2f80cb06761e5c005805900ba0aa4a0b83bb0efa0e6427c8659225644cc73d8fb1095e092c01985b1172204a4451405d82d24a6c3ee833b0f2e0c5c3ef80db06be0a3c0b4929b0016597cb4f89df00ba10ac00581691c2e44cc73d8ef3011a0e14a9e885b055a21ac68c8e8b1f62061c5048f3c86bf002c03c85b10856017219dd65f02d207844ef87dd2536036c68d87d7051e0d7c19d8ccb30790d7e4e39534867701740fb8759199633b430184012262163429442d9800a17ca074c59b07fe168206dc0db0fba03a208bc49127d2170a074c05d051e458206dc7dd02d2078406d839901de03a43e587df022e0b6441487f9079a0d7c19d829c86bf161c8b042d9879a045208bc0ef01d21e5c1e6899d0846109c3fe8a4f278a0c1413a81871c7e05ec532835f05b2045c22b8e1e86bf0f3466540db8fba036ca6380ef0015036e17087df133a531c04080f101d2346c3eb87cb06be0d9423187fd01b64582231c3cd199633b4c619767084a1fe498e858f1d11114600888af323510d63f783cf06dd0cd619a841303420b140d2433588260cd414e42af8316061c15743f789ae3da21f4c00500190c86190800c87bb17dc2ea87bc87ab1fc42ff844519fd0f460c383f6865b1eb420f986286130014cb842178cfe1a0424082170cc507761c581dd07b90a8e231926084072e2482741938f2a1b443f2869903550016002820281bb14b42f385ed16c1001600283cd01ba064c15181ab06560c24419432b82aa1ff43d9839927ee4f4c9ea8d21145a13142ca85c3138205ec5664309800a064c66e42a38406037400282a3000a080c0c987fd079a0c2413a93c502ee1bb4177937113b50c260028203060a064cc0342f796c20b762f28016848f0bdc59e4237859220ca10fc21f16c107eea5a81fa843f179c5a44203800a0b2406e883283ff22042794193800a037438b81759ef220ca0a5c69b08da31c209ac8211691037600283cd12e100161e880050117205c80e404793221be405e803114d100162288135079a00141f687fb22e613e4021c3971e050016021800507a260ac2f7836e808700141e880173056216201bc7fb072e0fa2002c451026a0f340028037002245cc52589b713365ad41cb924a806f1fec16e839f0732111a002c451026a133c16e8399084604d422883d1099e0b741cc87fb07aa0f347d88005006e44bc0a5804302420cb419c833d0f92420c3d7897d22662f2c25880472af208dc016982108f20dbc890863f0bde2f52023c7fb065a1f24899833921060484b98909f139229d432e85230196449482a8a7101ba12d48954043a25e052c1cc87fb0f2e3cf401a8a0901f221a4021832b0676286c3e487af22662f2c8ce84b1213e19745d19125019647ec5389499224212d41b786b90a6e44aa021cf3d07320e843cb83cd234e420c3ba830719f61f8484f95790d8a65cc552403787320e7c3cb87df0f9625f487291330f060cec79e8309060e420c5048cfb048e21b484f8889244208bc0ff8ad70c7e45fc8904005808e04d422883d105ba0f541e6855b0ac2158c24580050672064c49d908322c25e8c3ef836f0eae00dc82a912122663ea40a382470c7e010c5fc8bd5225614e410f40058ac21dcc3c085c5234e3cf41018a0901f2253c00288671ffe022c0ba41938ee604d43cb87e107420f441e6833912760dbc3ab92d72242064c82a8fa9128213a48954193932e064c6d742dd8f2e0f3452589b710de43a421b843520aa002c0318a1b23a2148c8b082dc90df108c181877727a64f5469083af2ff646ea267c1ab08a3133c09a883124da11444428646899f133c1e88bf30bd62f6242cc5ed06dd205e2f585078bc20132267c4cf0a620f445a9836f26be21bc1e88b5306de133c29885eb26be4072267c13507a22d4c1b7899122d20f445a9836f026a1b7438e83cd13221be405e885910f62bdcc0e8947122617ac28394af099e19c480e89eb2dbe55d440b4507817a1be44c8958119da07d428398d517dd21ee3fc8eca90e73b2c57b4859826a0f445a9836f079a1be405e8b4510b221be02685e1002d216630889a290a300dc69a44778aa61e8c30584768363) (q (ReplayFast.packedGroup 6 0x47c49f87ad149e1e5c9fd82a90ffa207c0aa900501ea3e241a5815503c2277ca8b808101c63b6c0dd832b1fd103d63fe879702aa401407a81c903c2277ca8b808101c63a540e18f4b065705ec0bb8187065507263fe879702aa40141a540f58ffa1e5c0aa9005039206fc07a834b9ca20e34af0933f30ea0156040883300aa142207ac15503c2277ca8b808101c63ab407a817b02ee0cae8e487db0fe620ca08fd1fd00c60aa408f82e300164bd46e48419160a018c04c8a912725047e154832b25ea37243cb80630f5a293c39189d1073e0e843f085cd08321ff471f8823023e1594a048d4f005a20cc5058057339e4cfc556432b859205fc419416987b60caa052c187014903c666e82c881db03c4076406982d201a21a4c77509550c663e083188673097493e41df879e077a0dec4cd03790c860028e5c839700147a040dd81ba0ab200ec1cb00390c763cb849e862f1fec2424221ae9e0882162c0050cf905561ed8154857f1fe428142b787be25c2153c41b08590a964068d52854700142b541fd89b607f2146c3ff056d08764b88b4283f31bac8d941df87f643d20dec6eb137503dec3180f682c760e4326406380c617140b181df002d018e0b1828d03f206f410e8c4302c60a9400b8063000a058c00683db05450a960b18063002e06ac49f82a396ae501c454998a83db12fc0f693b6851b058c5ec81bd069a119414687ad03f21fec10e816300c6310c002812d002e18ec3008aa116ae1e5c1ec83e5109d0a360de834d1bde058c2118017035608740de81631886095e1a6812d0c0221347d8913120aa493457c8ffe837b06f410ed17303f106f60de81f883ff1c6444d879883f3058c02641bd82c62e7c0fc816318d2005c3fd87170c22135c0de876883f320340d58063000a00341ef8163188620340318bd90ea207e45ab416380c617ac0b141f98ff60f9425b908903de13845a1875683df0e641d741e3a1460d9c5ce416587be00320b1c0630bca17bc6458c2b032a05940b180630bde30ac2f28c8b17e6078c63a98830845078e031816518062ec20b2c0630bde30ac2f28c8b02ca2fcc0cad7d3059105960f18165194607bc65587030c5e018c2f28c8b0bde30ac0b183ed032a31d423b8b6b27aa34844c883e507c507be0f180630bca64b464541e382c6018c2f28c8b0bde30ac26887fb0356207440f81bd9af2268a0b2c0630bca322c2f78c2b02c60fb40ca952702c906562688063310649bca818777195617dc5f983d316d505961f684d100c631d4c9687131956182c0b28b6b07a634b45f94165afa610920b1c0630bca322c0b280630bca322c2f78c2b09a2058c5f9880d03563d6c002800d07ca2dac68983d318ea17dc9374165a54e32aa0b1c17f1465054601b800c80c7196c03181650add03061e788c280c745cc03185af0c02196a031c16302a216b4060806309ae1fec1cc90890b9a266a060c5af032a166c3d180630182165c0b6863306b60bfc0de41958182165c03183f309ae05b40a885ad0b5e1ee4c2286110022078c32d85b503b6266c31994111182211431597cb0ed1030603180c102fe15ba060c1510b5a4fec2cd84010b5e181c2e2806302da196c0d5861503b61ac42ee82db2262243443f81870312105cab389b503a23d1474085a1099603046db40638cb6018c2cd8165192615ba0b2c5dd03c5018e2d7880d0cb617fc0d580630ade18540b2900880c7196c0ed85af0f4617fc031881312f221140f185b50c564a643b4416582a216b40b996bd0b2d018e406815107ea018a0b1c1df0cb505461a685af032a166c32d81510b2e05940b181f882a30d340ca859b0b5e04b40a8841b03fe196c1fc81db03dd07fec57924d281507be1a68f65282e18cc1c584ff1f1d05460ca859b0f5a05442d7834d0cb6180409685a1081e07fc2b6821503b6095c10e8a9d103e07bc9f94257832a166c3fc834d0b5e0f649268a9b0f2e1e54c9e86330b4648642b741ff832a166c12b861103fd095e1a685af025a06542cd81510f5a196c30087f903b608747eb833b07b24e6c8a0856f0f2e168c90c8632843b3dbc0fdc3df03f505460ca859b069a05443d6984503ff15bc38b865b1ef2177c22f41f9919e078a0cac5af0c160d3494188f51722078c2d788cf0cb505960b9856f0cb6059438c8eff0ed105961d28173065a15ba0b1c40503fe23e20a8c5af0f5a165c5c8865b308a138c2b7414787262e4433d80050d45047e3d784dd153103a63108b3f0c2d03562f18386815b059467540a986e64eca031c5ad01d250342cb403780660f3406b80ad20aa10dc87480a9031a018c01b988105160d2201bc18d1c2e05e401b8f1d0546585c3298292815302b41e680a9034900de01b933a815302b482a8e7b01aa10dc87480d70f2e0c5c01981210672420c08f849d02a205f40548c0d2dbe427c1528a75028e3ec20a8c0d7024200cc0a896df282e646a0a8c0d7015a415421b90e91cf60ce4841812101aa0c5c054cef3011a02a442d88872862427c4ee8f1c823f058c12e90551c2e359c77981b7249e44c2056c0ad030e018c79e81891cf600cc07780d7079a467c669883321d2292c7d884df17fa646c43689e11de502b60ca803301ae061c79e81891cf603bc18b80051c2e17144d185cf129e531c2e6912f02a215c408f886d10e2) (ReplayFast.packedGroup 6 0x113e227963d0a7519ce1e2838b070d198e23f838b0d0d008638e802082731c7409c465d8e3a52d20f6c71d03d90fde38e87fe80c70fdc03141478e3a051a04fc09f00c5196e400806280db01b403146599012018a084c10900c5091e12380628ca72904031445988b2018a323c71d32f10b4616880628c7f336c03142138e3a084a034c71d00d118ee38e94c285030a04031407780ee018a31bc9fd00c50bb6176806284a7094c031463398b2018a10dc21b00c5027604e8062801f1c74007461b8e3a1f4a2fac74500c5090e12180628bcf191c03145cd8e3a19ca2e2d23d00c516c638e89c4864b1c7419245af8e5a018a270c71d09c116b690880628b4b499c03145a3b2a6018a2d0d27f00c5167e55c80628b371c743df45978d7a018a2c7d11d00c5163638e8a9e8b0f1d2c031456fa48a018a075c0eb00c507e60fc80628adb2a3c031456b9ebe018a2a7d05300c5152e8c480628a9345ec03145479d6a018a2a1c6c900c5038638e80e08a7b1c7484845399a66018a29bd8d900c514b638e8db88a4f1c746834415882a018a1d8c71d0761142653b8062837b06f403145039d3e018a27fc98f00c513ce7cc806289db152c03144e9b15a018a110c22100c513767be806289b75bec03144cf949a018a265ce3300c513167158062897f1c7473e44b78e3a377a257cd7d00c512b638e99ce89571c74535449f8e3a2b3a24eccf100c512164de806285770aec031448190be018a237c71d23fd01d603a806288db20bc03143a78e3a0e9a232c69300c5118e4f8806288bf264c031445bb332018a21bd27300c510b64f280628837276c0314419b192018a207d87300c510367a6806287cf288403143e3b062018a1ebd82b00c50f0ec19806287771c7438543b99d4a018a1dacea300c50ece9368062875f3a5c03143a3945e018a1c2d6e100c50de6aaf806286e71c746e6434b8e3a53f21a4c71d299d0d0e38e940e8673227403143339e42018a195ca1d00c50c664968062862739bc031431192c6018a17cd16300c50bd680b806285df1fb403142eb8d1a018a153c69900c506ae38e81aa85331a44031427b9062018a13cc73f00c508de39e8062846b1ce4031421f8e6e018a105c73500c507ee397806283e31cac03141e98e1e018a0e4c70d00c50706384806283771bb403141ad8dd6018a0d4c6e700c505ee350806282ef1a7c03141758e3a153a0a1c71d05f10506177806282671d0c031411f8a92018a07ac54700c5037e2a1806281431d24031409b95ce2b842da8ae2807f0c440f84021804205fc1ef8898804300fc0108a490c6d00fe20d83df007e03d40318021284a4dccb8799910ffa1eb438b811f104e20ac31b937d06261e043b6826f0786184c0448f3f0132493406f80a105c20bac149809b0fce0e8ca2a934f028605d40ed81330282475c1fc82c3205a403c7328f151e12393c1bc4175843e189a0a0c1db02660fe4807903f1eca3c5467d901a82672cc42f0854c814304cc153403f81ea0084a12970f33221eb438b811f104e18dc9be83130eda0f0c01f81410fb61f740ba80a103d20d244ca4175ae1e4df418983c3284a4dcc3fe802133221c5c08f863701ea00fc0a08d1b233e02241378339269e0a4c0dd4141823e1eb4415937d06261e043b6970f26e609bc1e187fd00c6184c0448f3f01321f9c04d896503120a6204dc08905d6050416f8f0b0136148410541418586167cb7340f580424dccb8799910f5a1c5c08f882b0c6e09bc28c8db91a220a9c16f82f501e904e681f8d0721fd00fe3d6970f33221c5c413882b0bee018c01f864d17522a0c543800521260fe41c5845512ce25b4a5687db0fba22b442381d703b244148809407245e10fa01fc0212e1e66443fe87ad0e2e047c415863726fa0c4c1e1803f0c52184c0448f3f0c2e4864363403f800a1e2c01f85e7171a1b3c46a8c1682674df43c0827b0a420f0c189802f0112116c3b6970f04de1eb409995e105aa2654a99981e82674df43c0876d053a0ccc18c87e6823f0f0c9be8313141903d61e1937d0eda5f8c4ca869526a2357451280c5279d008609c87ad2c320aa408f813900420f7c9fd813301ea206c9b9873b07864fcc52b94af00c6184c0448099241a11ba09cc133023e05fc40e817482670084154940f27f6295c09c811f296a0f7c3d687fd28524e4c8af881f146a1db404a891f033504566dd8e0a81eb05dc1e1817b005e1eb4099402180c60b8c010402b8f9e1962010c2a9023e03d440f81fb023e03d440f82a900420e3472883b72bc20452010d3fb05524ecc01095e113720f7c0cd4021a7f64ecc08f80f5103a207c3d687fd00c607241d99239076e0ed401581410042149c00b85a522b20d0c0d481c1205106a60d481ad1db505069d98141096a37340ce41418dee4a92015c2a907b204fc0a087cd010a020c0158029045e5a8c37b852683934fec9d9819f27f64ecc08f80f5103e0aa40bd924d2bfe4aa481d8085010608dc394950d06561a3c11a82790c9e0722195d03b18c2072211bd3fb01ea40ecaff924d2766047c40f8819303245640e4c61b002e3cb423384371e4906ee1dc81a481eb664411b93fb023e0aa43d68797149e0c141ed893f0fee03d49d68733078620ac0bb924d281206ecab481552a2e2ab20ddc03d2752578428c805481eb))) (q (ReplayFast.packedGroup 6 0x3b2c1b7405f82c20084314805f065a04a202fc1610c521fe40db868709ae3b2c79f805f0c520f1429a85a70161017e3fc81610c5206dc34384d7038a18447658f3f0e2e017c342860107260f140f58d550eb62ffa0dbc5df036d071631487ad308a04a60948686836f3b2c1e24161863209ec04fc3b30ff206ec04f854904de5f5a04fc27b076618cc0a087710ca6143404f81a104f606ec18984cf02821dc41d98319085a06dc329919b090207140aa845b0cf218cc158816117162c0c5a38641184105860db83b30c26305c0aa827b0ca6116c33c81bb0bee10b40e383c502c21b3c1c341c7898e15640aa83df28ba2de4bce816d03ea17244858a8d2e6e0e4c3678b4a838b0a2c52b8a14836f0ecc309827b0ff20aec21b82f5099a16bc0fc41618f5a058421698450f8e068452483150f1a1bba0d0c4df106505861d285e6825317740f540f98be61d646e040e38282630a050c8c51c3606cc0db8e4c808f5154140401d803a011a04fc1bb06f1027640f838080db124c9ad405f813206aa00fc01f0f3604a4071805f298e07848cf81ab010a028413c87cd0f820a9c14c81f1041601b43bc8781013a203c04f85a90a3a336204fc7810ef2038c987809f0a4a328483c899480db1754bba80f91066133403640f9a3f6149424e963e8143038c0f08161010a017c0d5919f0252531ca8697e30baa5dd44078d531822028422780f9034213e2050c0e3233e531ca8685d50ece5a7c41981ad099a5dc44e180a081f35434bba85d51aa644a47d68a13089e03e4891412981c6017ca63850f233e06ac11b821f0ece0ee404e405f80be04a40e28d4d1ffd06e610f82ec821f1b2c36a810e83430f2c36586d504ea043e0878524803b06e400e8e9b036e3d9200fc355003d047e17185da823b00140594097812e0452023c0471e61045613787fd02fe0ebc419410b83761ff404e82ed0b1d02a64b882b4807b278c01e871f0229011e4e98f9a807f02648b980990c2602643db923900421fe446a80a90216385451a8047317a1e5c01f410ba4721fe4010809911aa1edc04a991b0f9e38fa04ac1a1012a0b2caf040a98152067c07ac10b3101011e78d8832807f1fe401f883315fa011c392403f88960d6a01ccffb001f003c01c803f01ea38bc28780e7093e25742e9883281eb00fc00785450a8213ec8fe8e2f214609649bf80b8807f003c8fe80390f961f5c260803f0a8a13ec53884c10846109c85187fd076e0efc38d8e3f2ebe0dcc0d2403f801e00e425f8e2e8073003c7fd8e2f0072003c8fe842305de109c13a850f09e500e60e4800f07120da48fb8ffb106e078c7178417018e0b34344850f09fe13cc274900d1c8e1f7c4df400f801e1ff43fc8423035603d408f84fa801f00fc01c800f035600847fd87d11bfa004408e8a350096051e37c8832823b0044457974a81971c5ca50829d211e02f477c84b6801f00fc0078097804206aa007c0cb007200fc00881ab0e2e3fec20f8097146a0b1c00782cd028e047462f852d06e6368a0a3ca3501ce29c42a08832812f107c7fd87c50fa20044457845121de06140518097232612d424d81470aca0ca419e81a4828f06ac3e880110fb61594803411d9ff63bdc13682bf004a40342968a35083a3792065c039007e1f143e880110fb606ac01087171ff6032c08e8717001e19442bf40cb8caa66b432b94890d820c9201cc03f0fba16a428a851300721f143e88011035600847fd8a350de63f5201cc1c70fba16a43e2803f2aea144c24785152eea157c3ed93e90af61f4400881ab00423fec51a8e21158203947ea900d096200e40a38365073a5fcc27d8e93024a0e34065829b1c3a092c2b99404828f107c0a395790d020b841a841c78fba16a4289850b091e14543e2803f0fb64fa4008834d035600847fd841f146a3364806957906a214f45124167901a06aa058c3930d460f1425481ea807f09ec07a811f007e13ec211403f84de1f443ee87c503f6087c16f811f01ea13ec32d813301be09ec0088e450dae136426a803f0f0602c40b38d53146a02e433b937f0442071c79840b189aa136401f84fb04f62ac405886770c6e0f2a16fd4390b521b944d3425d8482145c286851904ba207c0d585c508b1097628685170a321f143e880110aee09740d5821f0b8a3f5212ec7c50fa20c64010868d01ed09063e285170fb61444337850d0a321f7400882e10f7603cc099825d0ff2008440f86130286226c7fd883f0aee188c1358ecb05be4034abc8ec30c7610d424c81db07e60f3c00282410919188ecb690b70c451a3637c83e08c7706ac7fd80210eb21c5c3fc87c50fa21f743ed86811fae0e3428c850d103e14442bb803d022a03dcc0f80f304ba226c37986f9028665b46af83f309310e360d58ffb00421fe43e296190c763944228838c8c771fe4079863b083a3b2c29646819ff61c5c01087f911aa184c46e85a90a2a142c728889b1c29188eaad8f62839b332c14e8d93041d06e600e81b9039a3a422dcc6210bfa160a2c0c7a116d2322207cc0f90b02188c2dc467fb0ee14ba031c17f0376018c8ae467d88a62bdc77e836e8a771ddc11140438ff61ddc1f2804288af09ac27f430584220c42114d1710c1a05f454440918ffa1ebc3cb8e3f060a1e0c38a91bf2ece115c114809085ab09ac7ef82d527a1) (q (ReplayFast.packedGroup 6 0x3a9c7a982b31cd60b9c172871f0a42147c4d88f93050e21447ec8f710c72417a014c89b28aa147c0518576804b003c40f80210046184c04c80c70e2e1eb43fc97e32a1a0e0408180250522334c52f9134804b008c3d6800f0c260264bf1881f070200947bb8487068e065c04080fb07c1009606380230f5a003c30980992fc60dfc3f387951ca60e043fc950d02060084013871720c600941f08ecb0df2297c014808700fe020c0868429036a10ec171842f1a82026a014d0e30e2e1fe401481311d9635e405a81e5046100a63098488804b02f41f04023801e184c04c87ad00460094bf1809d0fd10096011800f004e031c01087ad0ff20e6c1ce8025103e1f4401c8041007600a2020cffb133a277c00c8ced21de403471f848b039900ee010875903b6207c3fc833504ba02f421a853502ba10ac5b840398fa2207c01087ad0ff2515412080290eb200e42bb89e301ee14d437c84348073036422886f91ea614d421a4029a10e11443114025873a0e6c00786130132009c06380210f5a1fe46e4894b047e0d9494680250cba11bc0824025804a041405e8832804b3fec8cf899d13be4234040829d065e126a011c00f0c261fe40119441107e3722011c00f0c26026401380c700421eb43f487e7103e01843ca91e5004600942098dd3053900961a1865d04a211bc11d4023ae2e08b40118cd301ea44d2011c4131eee121c1a39559010200ec27e400f804e031c01180410f5a47dc0108717001e1b0437c80250eda1f443e7838323d200a401c908f1eee281c53440398a5e14ac25a80ed02e900a64aa824f14c66204c8e83470a5500968a487ad2c3200843fc802506ce2fac3f3858b0131009600786f30df21eb48fb961900421c5c3fc80250fce0e0c04c85c101562534186830f019e62045318a072a3242d2012c39b007200a4b74400f8f5a47dcb0c80210e2e1fe4012805500fa1f9c7ea805107360e7400780390052277c6cd407d8eda1f441c18a5f23d2067c0ad8a6280ab1c5c3fc87ad23ee008404c85c10f9e02ac7ea8a62804b45243d691f70cba00fc8a487f90e2e3b3c32e84110f5a008402a834901e602f427d87e702320092020c023251a452438b87f924720104208889b05220a2426684d509b23b3c1a489d520f6093c50a40418042009c91c80230f5a47dcb0c80c70e2e1fe402091e900fa423c7bb991d033901f63fc87ad0e2e0084063961923ee008c91c8027008201f4042814714bd02168f49097106501f61a38055a2aa20ca020c0250fa237f41ce8039073600a485a8041146a0a5402a919e808314ac85a90e313be28d2014c451133a003e007858c804b5f8c1c14023a2921eb4b0c8027018e1c5c3fc836506ee008c2488ac911e6607c112822b01321e54227820f004a00a40168041211e19c441940419ca20b8c3a9402d913613344194029a2921c5c01485b108de0db4079979e804b452432e802500531c5c14e80cb2942423c29540258cba065c6d1883280471eb4b0c837706ca0dc48fb8027018e1fe401487830f9e16ac01180412d3e00b4012877e80834524671961906ee0d941b880210e2e01f451a90ef201a06443bf804121c6021cc8b407da292338c109807d019202d4419407d86ee0d941b8802100fe039c3bf900d0b19008e8a48ce32c320ddc1b283710042008c016807d201a1dfc020807f267e2c02016d1490e2e5a7c3bf802d325e0214a8b81e101024002042c085093641eccd1804480fb28d484782130539008eb0c837706ca0dc438b802500461dfc020808701065a7c58087eb024a423c0cd40298f5a58641bb836506e245248fb80210e2e1fe43b5950d01320a3c05584e70052009426c877f0a5e19fcb4f80948053157c2e0828f030a298a013c7f90f2e0e6452280272fe623cc04c828f0e4605249e9914919c5009e52280c70e2e1fe401388d525ea184c2ae855f0fb200a41bb85a9091635ac4194029804e235420e8a450abe15743098ac9060600a436084cd09b22854103825b095a03240704029948a009c1cc87ad06060e0c2ce88d5083a184c38b852f0a4a043c26182bf0695009e1818a450732031c3cb87170f5a1fe409d9149004e0e0c8878dd70d2e01f4a048565265614ba013d1490f5a5864522871706ee23bc01485652ea6009c2978de50a4900a612a8303073200a40908a4b0efe460c3478e52827702649ea8303148a0e643fc881f101e3c0cb28869705060e5a063c6112292031c09d91730f5a611400884d70c221c5c04c950d327a4dbc9fe807d008a35ea09dc13b0c2245243d698450ff2156cbba8157310e1f3c4f4413b8f5a611400886110132543498a40c789ae18443d698450f9a0c5c3ec801122921c5c3fc85d3078249bc2b080c70a4a14ac25c930f01fe04ec03e933f0bad04a631385f131f21862063c4c309ae18443d698450f9a0c5c3ec80110e2e1fe424582bf1b2601141a583b1221e03fa02fc7170f5a1fe40b0802100be04a4196861109ae61140db81c50fb21f340638ecb1e7e17e4261849f07620d2c3348b4e818f135c18b867922e64c543c085611d963cfc2938393156e328415180c709724c3c4b4802f151a5cf4bcc41c58252184426b98a10f5a058409486d122e602620dbc01702c2017c0948021065a3bf42f78b8c8253017c09482dd175104a640b805e8163) (ReplayFast.packedGroup 6 0x10041d4897b108e02d41b780a700e2105c06b8442816b004c2f984010c061bfc0558387074a0bfc1e786af221205b400486ef08ee45c460b401381560e1c1a685f30d760d8430181db0802018c1b7843515b21abc2728ed50842232419c8be108820d8c1c792410e061e844b989791a02459c43f816f02e2347c13386ef08ee25442ab883b0026228443b82e9025e03440e940638be6203403180b1878e177437740ab90660f9440687770a765f4c168800d013a0dba053c2e32fc21082050c31106c502761e683a5000a10d404e80a1078a029c379820d2f2645b40a5836302a61084c4c8a2502460e841a040a7878a5d144b989750f4a0c0437783150c5a1e340d89749182e45cc1e340a1800a02741e2974512f6211c4bc884512e625d43d28301074a10d437787970cf225f418a862d0f1a06c4ba48c17078e1ec436885b3014102761d284350f2e0fd400283cd101a4f4c1cc81f5041a1c8418a809d0dde35444909153123a3424ca2921506c617dc3d18ac9182d028633c8797101a001416c81ab03b6180c69087e30c560f141c4871f29ad027633c867b0c3607bc1b1409b81aa044204ac23501b1021e3fc87191b7d0216261880281071f9c18d8a3081031b4c138826d139500be92681ab005e131203fc4d10df209ca030d29900c101f61a6800e80c3648431985310c22018402f97f50c22135c9b380111336184426b99290ed61ed431985a701321c5c3688669092e253c2b187810ff601f4141848b03e501f631980210c224d9c38b957d0f6a169c1ad809909ae64a4b348497002201f42fc876b0da219a4a6a86890f020fb47969717031a03fc810807f08763e340d9845480ff35a40538b8c80fb05f40c58187141e0d6c7964061b2421dac29886110c66135cc9487730ab6158404c96710da1017e00b85350ddd015e354800e80ab187434386850c0a0f12028c6f50b7101060d5800c80730644050402f884e00b6b6f801c805310041fc861c804f1824305868722e61a12007c00f003318cc1eb8832802b18cc419400f80be1c5c0638027001e19e400c8dc9320e1f642fb8015005a00bc014803908fe567c57240398bc20102014c3f303b60f3c86d80390bc200a201cc3cf0d060154849402f8cf200646e487d9005a0fcc0ed8717320e235401380c70ff200bc00285e11d9609ac06e909312b22584465892b2322110c68f82e10d66659c16b85ed184208449738c16805f009c063802f008211fa017c0190f5a1fe46e487db0f9a19941b580890cf21f6401683f303b61c5cc8385f7018e0f3c0178ecb1e7e0f1c29a8139113607fccb38519018a12ac0f08e8c805f0f3c1f981730d4e5f1446488c1088621fc17081d1017e5c7a016c8d5018e00843fc802f0c7a192c2ef836f1d96076c57b870505c600b4827865d217900be0ed8021000a00bc57b9683294626ba017c0210ff21264058401580be003c00c87ad0ff237243ed87cd0cca1c5cc8385f711aa19e401380c7004200bc59d861900ae0054765851a805f1d641f980230dba00bcc998038805f0dac17b808905521b741f9878b26ae541c4ac816d02e605bc0b8896912c224ac4a28c6d151a464468f82630d663cfc13b9289190e00bc644864508921e9c253402387e6189c32686172f8a1564460890d178e1adc35580f91d9604a200cc679004e031c010871707da107400c8023103e01443ac805700c217c431381290e020b8c44b82ff0dbe1c9c0c18d2b0be5018636e82b90071015e57b8b3b002a1862028c0c7004e19e41f6841d0032008c40f802103b60144002805715ee164cb4140578dba1c5c15c85e115ca541c02ac9612322347c13182bf0bda2c0a028c1db018e009c33c83ed083a006401187cd103e008438b87ad0ff2014401285fd0bbe177402a842121b60e1a02ac02502e60444be290db118221fc37c80bd03a23f545f18e5e80a3031c010803d8c7a177407e402d8b6a03f2011c0210e2e1fe497a91fd013217dc4e887850f2a008c1f4803d03b600b4028864b01fa2bdc2da82e320de0fdc005405183b60f3c01280418bba044201ec759002e17c431386190c9a1b1cc4e82650db6190c07c845d007702f43384023879a00b400b989d00460c244b489252d06179458d4023879a17c4313861900461b1c26680bd0db6190c44d828308ba368a016c1db102e00a412f8af70db6164cbb5402983b6009435388c9135e177431840258b361a0c493847e803310741f68027018e00843fc83890faa0d9c13087db073a37f48fe85510bee006401483cd005a076c01284410016232c17188410bc215e457b402d805a1b7400582e315ee00e65738b1b02e61e2c9ab402d8046133402b936480530fa401285f10c4e1864326870105c60bfc0b9843d0eb23e040d78182804b076c00582e30b362bdc252866c80331f6c8fe92f504c21f543ef80210e2e1eb43fc83f708de00b400c4023900e17c430c864d1cfe17ca00ccad50226066a007c05f004e031c01087170ff2003c3098099004600646e487e9047e009444d84cd1ce10096a208025005220cc2a2854109f500a671e900d1dee0bcc41940259ff6467c4ce8197010203ec41940198042017c011800f0c26026406387170f5a1fe440f8025107e1f4401480391ff626740c5801880731f441ce883f04ba00e4228803c8073)))) (q (q (ReplayFast.packedGroup 6 0x65c44b688471676076c8e38872816300141fc878b2956455c1c5896712da2bdc453884704d65fda055c00f08a6455c2f68b3a8143025c05084b30b76015c31086f903b6436c2ed826b17a23aec054c5dd0a01028604b81f716a6002437c8d7f32e225848c880a1002e2dbc5fb85e505fe16241f983ab0a022c84053c2631d75028604b81f71afe65c44b489250356002405e86dd0082076c40b935f293214c425d809d18c246049b78519031660747698be31cd9027605e86f926be262429886cb0df60c8417082a1040a145c4d1406f800a01ba04bc2c907be0084054408d817a1be43cb83e5168a295456b408396a6002203cc0bd1cf64d7ca4c84bb0df213441f28991168a0b4c63089a31f62146478e8ef30a46546404680cd1e7a44bc2b88db680c71be405e879707ca04dcac08b4512a65962030d39327e605b41f6846b2acd015e022875f0c42011603e80450c52015c30b812d00c6018404c87f90e2e184426b833b065a47f4c83801100f2025c293808308fa15f40a28a171f1210ec7b740978e2e184400b84d700c21fe400499292cd23ed423093190d8d020e2938f3f002e00243638d5508c2039428a8fb280f33f0c7de8f950a4e2b0c7b682c708763e1a022c06300c2015c3fc807909ae0114293813f0e2e1844196800f0012076c539811b26320a5c6aa84a908c2171c0728491018a05d203cc7ad00c6018402b87f900124a9c20f91bd308a184426b957d001e004419d8ca1059e59a43b0860102364c6414b84611c4d018e02b80630c7a1934343824d0e6210140418045027e01e4126860101320faa041c687080a19341268601001214d404c8083227a311c8934083849a01e62da804c80c7015c03186070bfa185a031c05700c601de00485df0c2d018e007800900c6114c18087ab0ab2002426483ef025a05cc5e384692466243c455998880c7002403184c90bbe18640b9848280c7177c3144057904a20ca00ac6f31d75004e2ad860f0f6e1252004c01300ae2e5c3fc8063182e1edc007834d002a0dbc03b84210e32002403c86728013015c2f9801506de004c5cb800f01060fe40318c17302e232c8b3939d02da0cc400440158026015c5cb80210029020e02b8013172e018c60b808306de008413d92f48107015c0098b9700c6305c3db87f9074a10d403b84210e3201e60e786131aaa294c0ac883280ef0e9402b8013172e003c1a68063182e0aa4c9540638026015c5cb806300420dbc2bd85f3001e076c300812d069a138c1e3806100ee01e47b79065008a04fa03cc0770026015c5cb806300420dbc2f9800f09c60f1c030834d025a18042bd852728463efa03bc01300ae2e5c031802106de17cc00784e30c220f1a031c0570be6004c5cb8633078e003c271836f085a0c6413d831524320e1c1ed810902aa01dc94d806280df0f7c020405780ae004c4108c2e80af003c02b834d0bce001402b827b02c9015e007834d00420dbc02b841f047201bc0b6884b183a0fc4581406f80420dbc007830107e61b74002882d11ed015e11c882d00420dbc007830107e61b74002928511ee232c0b6827700de01e4412993d182e154402b4079983a662c5a3406f800a0f94006806f0c2220ca037c16d10660f9426b801123b601ba031c46d0a8e4cda009c01300c60f7c40680790106025c2cb408382820f7c3fe83b929425adc13782470b5a042c242863680f320340318013022a4572009c079002620b42008013000a1b740e580b30c06182c61485a7182d01e603c8013101a00142008083183e1e1c16280b314b630845b48b8a80f31004377801300c61e2403c85f70bca182c60b809d00261b7400281cb14b630845648b8a813b05fc3cf8d9880f3004c3c4811c80c70dbc1fa806300f2305c04e877710650276009836f013a0f4c09a409d8c0601e460b836f00260284614924112e6256404e8b48814317dc5648062813b018c3bb8609183901e6305801300c61bbc3d1881312ee2a341b783d300f217ac5a440798dde15ec009830307320b441f297fb0bd60e5c9e98c2703ea5cdc33c8d5f022e5fca031c06306de004c03c8d2f0269020e11c801280f3018c1b78b2d171a004c3a88c170bc245cc5c5406386de004c40683e500c62e3400285e1008200345c587fb0022292c26d89b707260ee437089a115dd018e1b78013105a15a2009c01307ca018a009c07900262034031808300ee09bca1497e7012e163a041c07900c6004c1e283fb0f4a20341b784db062a02844098975013a10840418c1703621bba041c26b0376050414f820926e2091c54580830466108c20c40838f2e1194188829914e2020a04ec013078a0fec3d2881312e6459c4ba88ad12ee47bc03c8935108613ac04e40a18c0617ca031c013078a0e1c2f9806306de076c0ef406380f2018a04ec211014101e62f98013078a180c0ed8079079a2f0c1f2838680f3004c1e2974512ea22b440681ab0be60fec020807905c200cc211809d070e501c60b86ef30ce17741e3409d8be65f4c05840798026203402083c50be65d144bd884729ae19cc04e836f147220ca038c1ab05520b8c213800b0cba4152009c5f300260c2cc3e80b08027203400981ab00e21084171800b08220d2405583870be60dbc21a8ad9124e01042ff8d4700f2305a038c80d002606ac05585f303b6) (q (ReplayFast.packedGroup 6 0x97c6858618801f48544b9914503ce017c00d400d88021bfc4068649091a0c7c484986917a611fc4b9897b23de24948b38847081219b4a528473001a0bc400d853126be1d1a006c26b0029002e1f2800b0606001c406800d001e0e6499681ab09c1003e18183e5000e20341cc8a4b006e4f544468169084900360058007101a003c0d583e5072a001c200800d0066385c0a8831d0286191c077837a801f0f94005800f04fa4fda007c00b001e0f941cb8303072a529c1cc93d324ba476c525932d03da022402c8085074e5b9a007c00b0f2e001c40683990c35002e1f28797000e2034009897712ea2a34007867912fa002c33d8025001200d401386a303021d942f181b103ea18d42e387fb0f62286c30d8a11060e0e7c2238228806f059c0034027800e20340138423001e19e44be83e508021c4c9f4924b0356010429f8033226200dc7458e83042614842e6929a806b009c0128009001e19e44be8007002625d447a879701fa1a2c33585e30f4a1ebc9f4863d0da2192c2d9860b025a1612013c0250012003c005867b0cf25f4c01386350bc60602013c007101a4dcc213809128510096007867912fa001c40680f108460094345866b000e100440693e90356186412b864a804b009401381eb0bba18a2013c02502e6003c005867b0cf2001c009897322ce0f943cb880d0602101c4d996ad029a046c131863103021ec430d925500da0e8451240258042001c40680f1001e002c33d8679002625d4343863d009a18d40d893e904990086003880d01e2108c20080208017003c33c897d000e004c4b98401101a0e4c0f3800b001203c4211825f0602053419f8021835601e2005c007001e19e44be83930f4a079c009897322ce25d44568977124a47bc1f2879708021bfc40685e3067e5f4c211825f06020084191802505c20b54108835d06b2002c14b4025b1ae1b1a010c3010f4a10046f084eb08ea08f41089150801f001c0098977124a0f94200800f05c20b8c010802513224e2c1069899001259a414e94a12db21b7c9b095e1048a19d2012c3e5064660b400495290d8d0086003801312ee2a34492800f00420b8c170897322ce0f9440686db31a214c4012800926be03c492a982d04c62bdc341817313650096003801312ee249454695292486005a010c2e107ca07ac1dd982d31320024921839280271004ba280273289003e00386ff101a2a5439386ad0dbe1b6c298800913224d7c078825f07260cfc0b9895a80170e2430d40078016003c1a68021000e004c33e82a90659004e00580070042022c003800b004200f430c40078016008400383cd000a011400980250016008452591db0df202f44c88035144600c40c289ea806b003c1a6802100e6021c1964013804a0e7c1c4800b0042001c0028045079a1eb4007834d0df202f45a28013083e08bc6e4871100221d4c1718c650c4a18d4015c5dd0301004e3fc8719005660b2003c00b001e0c041fc834d00421fe401283e5000e00341c487db0fba00441cf897f088e004c022803f119a232c456916727e25ef40b98034807f0fe421f981705c260b42f840358f5a1fe4126868300c61c64015d4550119004e1c4800f07f21b740158173002601344278789034e4a1459a402b86020fe49ce88f723221e244649817002d004e2fb816d037e070c19b899d1d31001e01283e5004a1e5c00587ad00261f9c024800f069a1fe4015805b07b24ecc8e88781194e001c255402b804a1e5c00587ad00261f9c0128a4b0016003c01087f923b600ac38c8ad700122d4c022402b869a4d4420f834e802700943cb800b0092003c1a680210ff2026491c87d9005616fc2e0803f0026011401a834d083e44ec45f4013804a002c007834d00ae1e2400b85e10026013202bc02500161b74007830107f25c9c94288f704c6232c0b684430d3a0b8492a8832807f002c0ea803e809310cc006400b804a002c002802987ca0102005c049004a06ac3cb86210a6a0024005802925362644034400b8356002c2c8811e805300940d5862103b63624024853500121334298879700ae00a403890550bb6108c57583bd30ba0b1cbe999850a52166416d4057835618840ed8d89009214d400480971d962dd2024c025035618840ed804900ae025c2dd83f301421644054906920aa362403282bd0a0a41d4a5284f127761e72054d29b07ca0e5a050c1ab0092025c31081db0bb62dd4171865d0015025e0b4802480af012401281ab02d2015a024c621004a012400480571472177c28040498c4200945e880492fa602a2024c62103b600a403885db0356108c70b8eca806b0f9405d40258142003c1fc809701560c0401286dd000a02c43c594ab30fe25641c594ad26ae5c9c4b388ab11964a3c0eb81d9034e098c3598267114e10fc01a835727f228a417082e500921ea40fa92c50432482c8738855001214cc41e40b18106003c3fc80b1000a1b7418083f9016a162447b81731d962b9205ac7890a0e39a2012c0a10156025c02b80250c4e044405885dd08fd02c6007834d1dfa0cb2012c00f07160f3cb89887b0be2076cc0b84a5004a2334c4188ad07165c4ca0386668157028404b80ab00ae02ac30c80fd01561924007838b0ff23b2c0ed800f069a2bdc20f83fd11aa2334352864a8157003c3fc8005015600240588b390f12) (ReplayFast.packedGroup 6 0x122a014c007070900960039161232a53340e48019046a04cc01286151b5a02542b584d7052614dc056827f03490096003813322c2533400c87d90f9e1f0c013802506da168429c8a350016028a013c1c90fb21f3c3e1815f022e02da012c007003e18fc0164023800e12bc003802105f2127426581c9099a152c8b080190fb21f0c00984bd0b86057c0128027003e00bc16196368043001c26594cd003217dc30a80210045009e00980070032132c26694cd0392152c01280df0ede0e8c12180230c29009600381ad0cb24184212877b1759006e3bd8382802b4654a6680070032004c2ba80150012132c01080230c2a12746e2801a8047133400380df035a07243fd856f138612bccc9976c8043132c06f94cd002611c42e1815f13b2006e06f82f907460db406d401589be20cc0038015035201d426f832b1e020a9c8b081c90ff61b5c4be87fb050a0a0c6c3401589be001c00d8015076a20ca00dc5e90d8d005600380190aea137c3c6862d0b66041c2f486190c2e154c42986290bd2185c7d082d10c4d004e3ee816b0556001c3ef85430bea0bbc279400f8846001c13d807d013d003600380188017001c2408007022a4e4a003c00700160034406806e801b001c406800f002600341f28021043a010a006c00f0026002c00286dd000e100437f8015102a02cc4bb87890f1624940064015a9324d7c25d85f70c064dbc6308e690139004e0048b530015003e0058005000e2034014800f001600140038401002602cc30486dd000a004c0e5840101660a9430185f719122b245d440138f121e2c00a400f8016001400384010256296c3c4800f0026005602689091671004e3c4804d25b624244c89168801f002c003974512ee2494002840114b61e24406812b0dba01041f28083001b1fec9af8ecb0a626074570400b800e002c006801312ea25cc4569167001e1fec00a835b0046002437c802522e63b2c00d866d126a1922012c01312f6211c4b9916712ee47bc200854d0d16102468f80a70c3d008e0068007101a0054211800b0046186431385550c51008e003880d0356137c20081db0a6a4154293912a8037501c2aa864a802b0adc007c007001a004c4b9916712ea22b400586ff101a1fc4007853f002a006c2a686852f8a1e8c2ac868b07be295c078800900aa13240b6806129ce457417d80890e362afc90683928037001c005800d002625d4456800f002a203400d848d080e192407882ac8037001c006801312e6459c4ba88ad101a501cbe2864b01e201da00ac4010d0e1cc4027847e801f003c003880d001a002c23f86870aaa18f40788832801f003c00d8007001a203407880150011006e003800d002625cc8b397c512ea22b4005868b0f4a4c2c17e8211247e2f2c3178a7b0045003e003800d002625cc8b3800b001e1924374814d0045003e006800b000e2034078809a801b002c00384010fe20d34006857b001e006c012897712ea25cc497892522ce009c23f863d0d861afc0268791079e347cb0983ad0d5a1adc13382690d0605bc929863506ea155c41c88e51122085cc6896632875009e8b9800c804b1004ca29241075217dc56486248037001c37f974312e6459c007800b00361774011c0fd2f8a044200dc00b000e1d644848618801f002c1648009001e00562ef85e3002d003e00582c900120c2cc3e83df2d6e001c406859b00a2100437f881512ee2494c6b864c801b002c00384010dfe1ecc29f881512ee249400687fd07be295c18596b730fa134c1649393001205b436f800f2ed619e400a81e50c6a1bf419f8d431a9e2bc200ac5e30c0a046a007c6670c0a1a0a006c0070dfe100429f881512e6459c4bb8925001620340068679004a003c00a82e10356006c30a8e4700463b2c00440238dfe100440a8977124a54a40118618803719e400d80092a52189c0138618803709ac00d920a804f100468f86ad31a214c49af800900be14d47d086168037096c9af95272932193c04240158cf21bfc200853f102a25ec423897322ce25dc4928a9508861ab40ed86271a3e1862007c025001a002c0038401002a0b8c00d921b001d00563368af7002a199a007c007101a109433c8a950e4e1b7c298800926be003a012c00b001a19e400386ff08020d6c152881512ee24941e6880d03561d6400781db2a52109416d8009006660b2006c00b000e203400683cd06b60094013826b03561d6400781db05b600cc92a852700b900ce16094551022334c842402786be19b2012c00b06b6001c40682a9084a003e00382a5080220340d58615226100360058007001a003c00d897312f6459c4239613135e076c30c401b880220341d480e8801f001c005800d0802006c378800f0791006e1a68401294a1d0457b80159a2618c2007c0070016003420086f1242a25cc00a800f15ee199c8a28630802b1bc42008bcb0b8e45140c0400f800e1004005800d0de248544bd8847072225e443f897322ce24bc1a686ff101a64dc007864b0cc2340468f826704d205b40b7811b12a215442ab83dd1072219443a812f002a0c9c0e982e7018500560ed8616801f001c20086f10016003400780150012006c07e80070016003420086f1001e0054004879300373e842f1863c802b001c305880d1d9636b40d58e46801f1fec765892500121fec26b8f3f001e))) (q (q (ReplayFast.packedGroup 6 0x5c69f84d70b4617dc0018ba5230225dc4ba8009151a23d45a99243004d00be6c58016801f1f0c3e787828003006c017835b003a015c00784d7000200c415785d88063001c00e8001002e003c02b85e918e6037c004402f803a0044c3e97e3005b000400e40278726233c14b401b804e006c010c0090bd2005a00dc007003a00443fd84d1005a42242b080eb0056008400d402d800e5f4c00e8017005a460402b800f0002037c1f1818918e500b6003801d00221584257802b93f25db4a864029800e0a9c19585612f465432013c00709b500962b0856326d2253c501819c803f001c9af81fb00fd00560038015003e005a010c4dd2189007600b801d000e007e2f68022803b001c177801d086e06f4153957500750076419800709ae07242e28007002a100400b81db0c06135c3fd802122e60094898801d003e20d40dd8586803f001cb4f84d70ff613fc00f83b9008e056c0134025800e1fec1dc80408043001c00b81db09ae1fec1dc8050803b007482a401b923606648c14005802e008400980070cf209e415382990416001400b85e10056001c00b82990cf207c413c82a70f82082c002800b0bc217ec3ed817b046e4a044bb8979125e21fc4ab8211004a00a4003841907da006c05f826b03b6003c0e98127044e0e0c3bd830f083500a600b85fb250225dc49789570422197c23e897910fe002c2f0840115ee3634345804103b60df4a2b8127061a0c3c0e980bf1559009600380170bf64a044bb87a10e060a9c0bd8279004a030433682f10dc6002405e84a100f5009600383f50cf2005c2fd928112ee24bc4ab821112f221fc00d80bf03b6653a002c4010016005c00286bf0d860cfc31a847f0c7a1c0c3d09223248250ec3c783cf05fe01ac68087630d6a25cc4bd97010d0611340808913114e459c423826b0c8a0eac0fa8093054210e401281dc800b00a40029241058a1ab44b98b631ece2fa2014cb6518362f2a002c7a10e0600149ae82c5285d009619f863508fe1e8400580bd0c7a00241e782ff07ea367a010c0150bc2016a00ac0070042009417581c1002a5da43a78141098900960038021002a00bc01284db005200da012c007002a008403a919d065600940f481410ada20142d2920d001d00a60258029002a00e41c58033009e100a012c26f04d600dc0128029000e00cc0108015007200f43c8807503ea0e2c4524025800e136c010c00b002a004c01480330092013c00b803907160084caf8d1e8043004c019805304ca006401b4015807a005c0218007005a10340169173005a0654020803307e6005c0ed80150ed61e5c9b79181009e00841578055040500560038035006e00b40ca80330fea1ecc012802905fe585445e8445005e0a6400a86d0804b001c012802d802e1774016401380260f94003800b0376005c02f8009017a0f0c4c88b45102e00c43828061024604840338a23099e363c276406183760f9405e8b45034a068c236815100c2142454240619446390c4578a4a80bf0684009c013024645cc26b80070376072400f827300020152009c00707ca004c0a789a30c1a01140ea84d727ee005c0dd81c907ae09cc0048043068a05b42f481eb2a3e046a009c3e5029e268c27a85cb07ca053c4d187fb0c1a45840038013034a072406940498db20124019400d801a064a02ec00d0445016e006850080b300340524057801a13e202ac00d07a1014e006808e80a300345ba404f801a07da025c00d0b3d0126006813c808b003405c4043801a1d7a020c00d084900fe0068614807b00345e84039801a187201bc00d0bb500d600685bc806700342dd402f801a16da016c00d0b0500a600684b2804f00343d98007084a35945a882990fc500760c581508033001c22b4017800e006422b8016803707a407140178036001c00b85ef0045006e00d801d056e186200ec00d0c4217c41ff87070036001c13280270c520c0492491f9003a25dc4ba862523de22b418882110519009e0068017074a188400380250eb2189c7d0806b0c2e1e842d38624804b1ddc168401f83760724199831308c6094a00ec21506021c1c132924123f225dc4ba91ef115a0a3200dc007003300740058017001a006c0128789003217945f3856905a22ea200ec017003a007c012c64d0bc6008e1eb8008803f007c0058019801a1e243ac80190bca2f9c200812b05fe1d541e98ba90b021d8a00fc789001617945f385691752058c1f2808103960e5c1ca824719121194029401d801a005c00dd2e90c4100663ac8b6112122cea000c7d90026001c0e494cd232a458401280290002006c1c280070032007c00e933f0a2a143c0dc845f07721b4c3fd876f2eae403411940018052001c8ca94cd0f9e057c6e284a3004e0004914401b8052008c0039195299a072400c87cf0f86004c01684bd215e2534bb29669043e0f9c27b852f0492006c025402d80520094011800722c200643e18013005a087c0178833146a1fec025402f801200bc07284ef00722c02017c50f30ea012c27b82cf003500b6003802503921f641c24029804a001c0e487d9070a1f0c3ec800722c2008c01280190c2a36b456d81c909ae00b401494cd0026140c10f851109ee117c0fe8200805b1f0c25e875d129a0d4c03a90c5015e0692014c4d7000e072401485030a3214442bb81fd02f2) (ReplayFast.packedGroup 4 0x740008005002e037c262803f10f20e8a000c00700462d4c000811b00065f4c001801d00ba005400b85ff0f46000400e8011009200bc4bb897523de22b400380490ff603f40f5830107ca292c8ed89c9077218c420584eb10860c140c04003800e005415b8401005e25cc8b3835b000203f408882ff0756098c27f40018002008400f801c8003007400087b30036005400b817f06b6180c00480590006003400887fb0782268c5c087d915b6003c2ca880a801b001c0018009003a00043d980110b9e00b40e4800d008a55d410d81890ade14a423d9569018a52fa001c0070012007400087b300221fec00181bb004a173c016854f03920f5c006840e804b1fec9b783c12e662bc423c40098012063c0c58017005a076c2334009803605fc1ad802d00aa3cb2001c0070ac2253c2e8878102fe00443fd854f032206ec1dc8f2f0082515a000c007003a00440008561000600ac25780208007001c00087730ed6006c00e80110ff60cac014800d08e21c946b984150049000600387fb002e00040e484d70486037c2f48008800300542008007003a1fec0008ecd05f6005414c86790036005c001817f270e1e7c00485f716a62e944bb8a8d24860bc411e83d5052d000e0038015003a000414c87fb1d9a1f043e68177046e07c410586790036)) (q (ReplayFast.packedGroup 2 0x5c00a81db001d0046374840b003219b2007c1df0032187a006c0170cc63d0a003c35b079e11fa002c0070012000c00b80150c06007427289170002001423f804d03b60bfc56c87910d060ce431a8e490c7e14c42b3862a800345cc0004009800600048b9863c8007001c00b85df004500060008833000e) (ReplayFast.packedGroup 1 0x16004c0008005000610c400b4005800600240038005002e00540048003000e139446484010c061ba4205800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41862 : (runProg 6 (evenMask 217) (s41862,get4 s41862 0) p41862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41862 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3180 u64 64),Z7385,(R u1 Z8 1)⟩,⟨Z892,Z4365,Z892,Z892⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5582,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2408 15),(R Z6565 u64 64),(R u15 Z2408 15),(R u15 Z2408 15)⟩⟩,⟨⟨(R u68 Z170 68),Z3467,(R Z7530 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),Z4618,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1787 u39 39),Z5810,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2673,(R Z6882 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z405 1),Z3729,Z7736,(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R Z5248 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1972 u110 110),Z6082,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2810 53),Z7034,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z644,Z3967,Z644,Z644⟩,⟨Z1390,(R Z5424 u112 112),Z1390,Z1390⟩,⟨Z2198,Z6338,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7228,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3256,Z7424,(R u65 Z27 65)⟩,⟨Z944,Z4414,Z944,Z944⟩,⟨(R Z1601 u96 96),Z5682,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,Z6622,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z218 65),Z3547,Z7606,(R u65 Z218 65)⟩,⟨(R u86 Z1125 86),(R Z4652 u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u4 Z1825 4),(R Z5842 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2710 124),Z6911,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3775,(R Z7775 u64 64),(R u78 Z472 78)⟩,⟨Z1305,(R Z5297 u112 112),Z1305,Z1305⟩,⟨(R u103 Z2021 103),Z6150,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2880 u64 64),(R Z7094 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4234,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u124 Z1436 124),(R Z5471 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2233,(R Z6398 u64 64),Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7252,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3331,Z7447,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5755 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2579,(R Z6688 u64 64),Z2579,Z2579⟩⟩,⟨⟨(R u15 Z289 15),Z3595,Z7658,(R u15 Z289 15)⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨(R u68 Z1862 68),Z5923,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3823,(R Z7841 u64 64),(R Z545 u79 79)⟩,⟨Z1335,Z5338,Z1335,Z1335⟩,⟨(R u103 Z2057 103),Z6210,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2904,Z7147,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z719 15),(R Z4276 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1490,Z5504,Z1490,Z1490⟩,⟨(R u124 Z2278 124),Z6462,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3083 124),(R Z7282 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3380,(R Z7473 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z4570 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1729,(R Z5779 u106 106),Z1729,Z1729⟩,⟨Z2635,Z6779,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3641,(R Z7696 u64 64),(R u68 Z361 68)⟩,⟨Z1182,(R Z5198 u106 106),Z1182,Z1182⟩,⟨Z1925,Z6018,Z1925,Z1925⟩,⟨(R u53 Z2758 53),Z6989,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1369,(R Z5390 u112 112),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6282,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7191,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4312,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u86 Z1535 86),(R Z5552 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u46 Z2351 46),(R Z6532 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3099 124),(R Z7306 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3208 u110 110),(R Z7396 u64 64),(R u1 Z13 1)⟩,⟨(R u86 Z901 86),Z4374,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u15 Z1567 15),(R Z5664 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2417 15),Z6578,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3493,Z7576,(R u68 Z174 68)⟩,⟨(R u86 Z1113 86),(R Z4624 u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1791 u39 39),(R Z5818 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2691 u60 60),Z6892,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z422 65),Z3735,Z7743,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5256,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1976 u110 110),(R Z6100 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2833 117),Z7044,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4196,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1394,(R Z5444 u106 106),Z1394,Z1394⟩,⟨Z2217,(R Z6348 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2952 57),Z7235,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3260,Z7429,(R u65 Z31 65)⟩,⟨Z956,(R Z4474 u106 106),Z956,Z956⟩,⟨(R u32 Z1607 32),(R Z5688 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2472,Z6646,Z2472,Z2472⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3572,Z7634,(R (R Z249 u14 14) u22 22)⟩,⟨Z1129,(R Z4660 u112 112),Z1129,Z1129⟩,⟨(R u4 Z1833 4),(R Z5848 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2723 53),(R Z6916 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z499 15),Z3784,Z7784,(R u15 Z499 15)⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨(R u103 Z2026 103),(R Z6168 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2885 u64 64),Z7126,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4246,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1464,(R Z5481 u112 112),Z1464,Z1464⟩,⟨Z2237,Z6409,Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7259,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3341,Z7453,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4508,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1659,(R Z5762 u106 106),Z1659,Z1659⟩,⟨Z2598,(R Z6710 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R Z328 u79 79),Z3614,(R Z7672 u64 64),(R Z328 u79 79)⟩,⟨Z1164,Z4701,Z1164,Z1164⟩,⟨(R u53 Z1879 53),Z5966,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6939,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3829,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R Z5356 u112 112),Z1339,Z1339⟩,⟨(R u103 Z2066 103),(R Z6230 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z723 15),(R Z4288 u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1498,(R Z5525 u112 112),Z1498,Z1498⟩,⟨Z2321,Z6482,Z2321,Z2321⟩,⟨(R u124 Z3087 124),(R Z7291 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3413,(R Z7478 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4582 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1737,(R Z5785 u106 106),Z1737,Z1737⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3649,(R Z7704 u64 64),(R u68 Z371 68)⟩,⟨(R Z1205 u22 22),Z5206,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u46 Z1935 46),Z6034,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2781 117),(R Z7000 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1374,Z5396,Z1374,Z1374⟩,⟨(R u46 Z2141 46),Z6298,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2932 121),Z7195,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4324,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),Z5560,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2359 46),Z6538,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3103 124),Z7340,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3233 u64 64),Z7405,(R u1 Z17 1)⟩,⟨Z917,Z4386,Z917,Z917⟩,⟨Z1571,(R Z5668 u106 106),Z1571,Z1571⟩,⟨(R u103 Z2441 103),Z6594,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u1 Z186 1),Z3500,Z7586,(R u1 Z186 1)⟩,⟨(R u86 Z1117 86),Z4634,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z1797 103),Z5826,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2697 124),Z6902,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3743,(R Z7753 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5275 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2008 103),Z6118,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2843 117),Z7065,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4216 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1406 32),Z5450,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2222,Z6361,Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z7241,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3295 124),Z7434,Z35⟩,⟨Z966,Z4482,Z966,Z966⟩,⟨(R u32 Z1612 32),Z5693,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6656,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3581,(R Z7642 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1136,(R Z4671 u112 112),Z1136,Z1136⟩,⟨(R u4 Z1838 4),Z5856,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6923,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z522,Z3793,(R Z7795 u64 64),Z522⟩,⟨Z1320,Z5319,Z1320,Z1320⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨Z2894,Z7134,Z2894,Z2894⟩⟩,⟨⟨(R u15 Z711 15),Z4254,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1473,(R Z5490 u112 112),Z1473,Z1473⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7264 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3355,Z7458,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4558 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1692 65),(R Z5767 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6719,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z340 4),Z3618,Z7679,(R u4 Z340 4)⟩,⟨Z1173,Z4706,Z1173,Z1173⟩,⟨(R u117 Z1905 117),Z5982,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6944,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3835,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R Z5374 u106 106),Z1347,Z1347⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7181,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4293,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1504 32),(R Z5543 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2339,Z6493,Z2339,Z2339⟩,⟨(R u124 Z3091 124),Z7296,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,Z7486,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4588 u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1750,Z5795,Z1750,Z1750⟩,⟨Z2661,Z6823,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z378 68),Z3696,Z7713,(R u68 Z378 68)⟩,⟨Z1215,Z5218,Z1215,Z1215⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z7007,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z613 15),Z3881,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1378,Z5403,Z1378,Z1378⟩,⟨(R u46 Z2149 46),Z6310,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2936 121),Z7200,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4344 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1555 32),(R Z5567 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6545,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7353,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3244,Z7413,(R u65 Z22 65)⟩,⟨Z940,Z4400,Z940,Z940⟩,⟨Z1592,Z5676,Z1592,Z1592⟩,⟨(R u46 Z2456 46),Z6602,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3538,(R Z7596 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1121 86),Z4644,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z1808 103),Z5833,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2703 124),Z6907,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3760,(R Z7767 u64 64),(R Z461 u14 14)⟩,⟨Z1296,Z5283,Z1296,Z1296⟩,⟨(R u103 Z2012 103),Z6130,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2847 117),Z7077,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4226 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1424 124),(R (R Z5466 u106 106) u112 112),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2226,Z6374,Z2226,Z2226⟩,⟨(R u121 Z2977 121),Z7246,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3319,Z7439,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4490,Z970,Z970⟩,⟨(R u32 Z1620 32),Z5704,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6672 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3589,(R Z7651 u64 64),(R u78 Z269 78)⟩,⟨Z1153,Z4678,Z1153,Z1153⟩,⟨(R u68 Z1854 68),Z5864,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6930,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3799,(R Z7822 u64 64),(R Z540 u79 79)⟩,⟨Z1328,(R Z5330 u106 106),Z1328,Z1328⟩,⟨Z2046,Z6194,Z2046,Z2046⟩,⟨Z2900,Z7142,Z2900,Z2900⟩⟩,⟨⟨(R u15 Z715 15),Z4266,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1479,Z5497,Z1479,Z1479⟩,⟨(R Z2266 u60 60),(R Z6448 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3038 121),Z7269,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3373,Z7463,(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R Z4566 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1703 65),(R (R Z5772 u106 106) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6749,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z347 4),Z3633,Z7688,(R u4 Z347 4)⟩,⟨Z1178,Z4718,Z1178,Z1178⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5998,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2753,Z6973,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3854,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R Z5380 u106 106),Z1363,Z1363⟩,⟨(R u57 Z2095 57),Z6258,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7186,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4306,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u86 Z1531 86),(R Z5547 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2346 u110 110),Z6506,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3095 124),Z7301,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3430,Z7501,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4602,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1763 u106 106),(R Z5801 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6851,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3724,Z7724,(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),(R Z5228 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7021 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3885,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1386,Z5411,Z1386,Z1386⟩,⟨Z2160,Z6322,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7220,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4354,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5573,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2402,Z6557,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7365,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3205 u110 110),(R Z7387 u64 64),(R u1 Z9 1)⟩,⟨(R u86 Z895 86),Z4366,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1564,Z5583,Z1564,Z1564⟩,⟨(R u15 Z2411 15),(R Z6566 u64 64),(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3488,(R Z7538 u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1107 86),(R Z4621 u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1788 u39 39),Z5812,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,(R Z6883 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z415 65),Z3730,Z7738,(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5250,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R Z7035 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z645,Z3971,Z645,Z645⟩,⟨Z1391,Z5427,Z1391,Z1391⟩,⟨Z2207,Z6340,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7229,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,Z7425,(R u65 Z28 65)⟩,⟨Z948,Z4416,Z948,Z948⟩,⟨(R (R Z1602 u79 79) u96 96),Z5685,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u46 Z2465 46),(R Z6626 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3550,(R Z7611 u64 64),(R u65 Z219 65)⟩,⟨(R u86 Z1126 86),(R Z4653 u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u4 Z1827 4),(R Z5843 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6912,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z478 78),Z3776,Z7779,(R u78 Z478 78)⟩,⟨Z1310,Z5301,Z1310,Z1310⟩,⟨(R u103 Z2023 103),Z6158,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2881 u64 64),(R Z7117 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4236,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1441 u96 96),(R Z5472 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2234,(R Z6400 u64 64),Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7254,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z88,Z3333,Z7448,Z88⟩,⟨(R u4 Z982 4),Z4505,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5757 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2581,Z6702,Z2581,Z2581⟩⟩,⟨⟨(R Z304 u39 39),Z3596,(R Z7659 u64 64),(R Z304 u39 39)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6936,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z546,Z3826,(R Z7842 u64 64),Z546⟩,⟨Z1336,Z5339,Z1336,Z1336⟩,⟨(R u103 Z2059 103),Z6212,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2905,(R Z7151 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z720 15),Z4278,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1495,Z5505,Z1495,Z1495⟩,⟨(R (R Z2290 u106 106) u112 112),Z6466,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u124 Z3084 124),Z7284,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3382,Z7474,(R u4 Z155 4)⟩,⟨Z1023,(R Z4572 u106 106),Z1023,Z1023⟩,⟨Z1734,(R Z5781 u106 106),Z1734,Z1734⟩,⟨Z2639,Z6781,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3642,Z7699,(R u68 Z365 68)⟩,⟨(R u32 Z1191 32),Z5199,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1928,Z6022,Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R Z6991 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3874,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1370,Z5391,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6286,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7192,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z811,Z4314,Z811,Z811⟩,⟨(R u78 Z1536 78),Z5555,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2353 46),Z6533,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3100 124),Z7334,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3209 u110 110),(R Z7397 u64 64),(R u1 Z14 1)⟩,⟨(R u86 Z903 86),Z4376,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1568,(R (R Z5665 u106 106) u112 112),Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z6582,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨Z175,Z3495,(R Z7577 u64 64),Z175⟩,⟨(R u86 Z1114 86),Z4626,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z1792 103),(R Z5819 u112 112),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2692 u60 60),Z6898,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R Z7747 u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z5269 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2004 103),Z6102,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2834 117),Z7048,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4198,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1395 32),Z5446,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,⟨(R u57 Z2953 57),(R Z7237 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z7431,(R u65 Z32 65)⟩,⟨Z958,(R Z4476 u106 106),Z958,Z958⟩,⟨(R u32 Z1608 32),(R Z5689 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2479 u64 64),(R Z6650 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z3574,Z7637,(R Z250 u14 14)⟩,⟨Z1130,(R Z4666 u112 112),Z1130,Z1130⟩,⟨(R u4 Z1834 4),(R Z5849 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6917,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z505 15),Z3786,(R Z7786 u64 64),(R u15 Z505 15)⟩,⟨Z1316,Z5312,Z1316,Z1316⟩,⟨(R u103 Z2027 103),Z6170,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2890,Z7128,Z2890,Z2890⟩⟩,⟨⟨(R u15 Z708 15),Z4248,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1469,Z5486,Z1469,Z1469⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7260,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3351,Z7454,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4510,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R Z5763 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R Z6712 u64 64),Z2599,Z2599⟩⟩,⟨⟨Z334,Z3615,Z7673,Z334⟩,⟨Z1165,Z4702,Z1165,Z1165⟩,⟨(R u53 Z1891 53),Z5970,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z6940,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3830,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,Z5357,Z1340,Z1340⟩,⟨Z2068,(R Z6232 u64 64),Z2068,Z2068⟩,⟨Z2909,Z7176,Z2909,Z2909⟩⟩,⟨⟨(R u15 Z724 15),Z4290,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨Z2332,Z6486,Z2332,Z2332⟩,⟨(R u124 Z3088 124),(R Z7292 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3415,Z7480,(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4583 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1738,(R Z5788 u106 106),Z1738,Z1738⟩,⟨Z2658,Z6790,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z372 68),Z3651,Z7706,(R u68 Z372 68)⟩,⟨(R u86 Z1209 86),Z5207,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z7003,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3878,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,(R Z5399 u112 112),Z1375,Z1375⟩,⟨(R u46 Z2143 46),Z6302,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2933 121),Z7196,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4330 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5562,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u46 Z2360 46),Z6541,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3104 124),(R Z7342 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z7406,(R u1 Z18 1)⟩,⟨Z926,(R Z4394 u112 112),Z926,Z926⟩,⟨(R u15 Z1572 15),(R Z5670 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2444 103),(R Z6597 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u1 Z192 1),Z3505,(R Z7587 u64 64),(R u1 Z192 1)⟩,⟨(R u86 Z1118 86),Z4641,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1799,Z5827,Z1799,Z1799⟩,⟨Z2698,Z6904,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3749,(R Z7758 u64 64),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5276 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2009 103),Z6122,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7070,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4218,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1418 u60 60),Z5452,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7242,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u124 Z3301 124),Z7435,(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,Z4484,Z967,Z967⟩,⟨(R u32 Z1614 32),Z5696,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6664,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3582,Z7643,(R u78 Z263 78)⟩,⟨Z1137,(R Z4672 u112 112),Z1137,Z1137⟩,⟨(R u68 Z1848 68),Z5858,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6925,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z523,Z3794,(R Z7796 u64 64),Z523⟩,⟨Z1322,Z5325,Z1322,Z1322⟩,⟨Z2042,Z6186,Z2042,Z2042⟩,⟨Z2895,(R Z7136 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z712 15),Z4256,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1474,(R Z5492 u112 112),Z1474,Z1474⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7265,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3357,Z7459,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4560 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1694 65),(R (R Z5768 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6725,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z341 4),Z3619,(R Z7681 u64 64),(R u4 Z341 4)⟩,⟨Z1175,Z4708,Z1175,Z1175⟩,⟨(R u117 Z1907 117),Z5986,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z6945 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3837,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z5375 u106 106) u112 112),Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z6246,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z7182,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4294,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1507,(R (R Z5544 u106 106) u112 112),Z1507,Z1507⟩,⟨(R Z2342 u110 110),Z6494,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3092 124),Z7297,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,(R Z7487 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z4594 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1760 u106 106),(R Z5796 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,(R Z6828 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z379 68),Z3710,Z7715,(R u68 Z379 68)⟩,⟨Z1218,Z5220,Z1218,Z1218⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7008 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3882,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1379,Z5406,Z1379,Z1379⟩,⟨Z2151,Z6314,Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z7201 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z859,Z4346,Z859,Z859⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5568 u112 112),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6546,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7359,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3245,Z7414,(R u65 Z24 65)⟩,⟨Z941,Z4402,Z941,Z941⟩,⟨Z1594,Z5678,Z1594,Z1594⟩,⟨(R u46 Z2458 46),Z6606,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3539,Z7597,(R u65 Z212 65)⟩,⟨(R u86 Z1122 86),Z4646,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1815,Z5834,Z1815,Z1815⟩,⟨(R u124 Z2706 124),Z6908,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z462 u14 14),Z3762,(R Z7768 u64 64),(R Z462 u14 14)⟩,⟨Z1299,(R Z5285 u112 112),Z1299,Z1299⟩,⟨(R u103 Z2013 103),Z6138,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7079,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4228 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u124 Z1429 124),(R Z5467 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2228,Z6378,Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z7247 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3321,Z7441,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4493,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1623 32),Z5707,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6680,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u86 Z270 86),Z3591,Z7654,(R u86 Z270 86)⟩,⟨Z1156,Z4686,Z1156,Z1156⟩,⟨(R u68 Z1857 68),Z5868,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z6931 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3800,(R Z7832 u64 64),(R Z541 u79 79)⟩,⟨Z1329,(R Z5333 u112 112),Z1329,Z1329⟩,⟨(R Z2052 u39 39),Z6198,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2901,Z7143,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z716 15),Z4268,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1481,Z5498,Z1481,Z1481⟩,⟨(R Z2267 u60 60),Z6450,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3039 121),(R Z7271 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3375,Z7465,(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R Z4567 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1706,(R (R Z5773 u106 106) u112 112),Z1706,Z1706⟩,⟨Z2613,Z6761,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z351 4),Z3635,Z7691,(R u4 Z351 4)⟩,⟨Z1179,Z4720,Z1179,Z1179⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z6979,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3861,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R Z5381 u106 106),Z1364,Z1364⟩,⟨(R u121 Z2121 121),Z6262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7187 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4308,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u78 Z1532 78),(R Z5549 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2347,Z6510,Z2347,Z2347⟩,⟨(R u124 Z3096 124),Z7302,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3441,Z7510,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z4604,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1764 u106 106),Z5802,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,(R Z6855 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z3725,(R Z7731 u64 64),(R u1 Z392 1)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨Z2806,(R Z7026 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z633 78),Z3886,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1387,Z5413,Z1387,Z1387⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z7224,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4356,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u32 Z1560 32),Z5575,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2404,Z6561,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7367,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3206,Z7389,(R u1 Z11 1)⟩,⟨(R u86 Z897 86),Z4367,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u15 Z1565 15),Z5586,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2413,(R Z6568 u64 64),Z2413,Z2413⟩⟩,⟨⟨(R u68 Z172 68),Z3489,(R Z7545 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1108 86),(R Z4622 u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1789,Z5816,Z1789,Z1789⟩,⟨Z2689,Z6884,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z418 65),Z3732,Z7739,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5251 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1974 u110 110),Z6094,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2819 53),(R Z7036 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4190,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3258,Z7426,(R u65 Z29 65)⟩,⟨Z952,Z4418,Z952,Z952⟩,⟨(R (R Z1603 u79 79) u96 96),Z5686,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u46 Z2467 46),(R Z6628 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z225,Z3563,Z7620,Z225⟩,⟨(R u86 Z1127 86),(R Z4656 u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u4 Z1828 4),(R Z5845 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6914,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3778,(R Z7781 u64 64),(R Z490 u106 106)⟩,⟨Z1311,Z5302,Z1311,Z1311⟩,⟨(R u103 Z2024 103),Z6162,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2883 u64 64),Z7120,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4238,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨(R u57 Z3012 57),(R Z7256 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3337,Z7450,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4506,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5759 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2582,(R Z6706 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u103 Z317 103),Z3601,Z7661,(R u103 Z317 103)⟩,⟨Z1162,Z4693,Z1162,Z1162⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6937,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3827,(R Z7847 u64 64),(R u4 Z548 4)⟩,⟨Z1337,(R Z5353 u106 106),Z1337,Z1337⟩,⟨(R u103 Z2060 103),Z6213,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2906,(R Z7171 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z721 15),Z4282,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R u124 Z3085 124),(R Z7286 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3384,Z7476,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R Z4574 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1735,(R Z5782 u106 106),Z1735,Z1735⟩,⟨Z2646,Z6784,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z366 68),Z3644,Z7700,(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),Z5200,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 Z1929 46),(R Z6028 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2761 53),Z6992,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3875,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1372,Z5392,Z1372,Z1372⟩,⟨(R Z2131 u106 106),(R Z6292 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2930 121),Z7193,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4316,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5557,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u46 Z2354 46),Z6534,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3101 124),Z7335,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3211,Z7399,(R u1 Z15 1)⟩,⟨(R u86 Z908 86),(R Z4382 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u15 Z1569 15),(R Z5666 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2438 103),Z6590,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3496,Z7578,(R u1 Z176 1)⟩,⟨(R u86 Z1115 86),Z4628,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1793,(R Z5821 u112 112),Z1793,Z1793⟩,⟨Z2693,(R Z6900 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3739,Z7749,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5270 u106 106) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2005 103),Z6110,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7050,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4206,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1400 32),(R Z5447 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2220,Z6354,Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z7238,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z3291 124),Z7432,(R u65 Z33 65)⟩,⟨Z961,Z4478,Z961,Z961⟩,⟨(R u32 Z1609 32),(R Z5691 u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3575,Z7638,(R (R Z254 u14 14) u22 22)⟩,⟨Z1134,(R Z4668 u112 112),Z1134,Z1134⟩,⟨(R u4 Z1836 4),(R Z5852 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6920,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3787,Z7788,(R u15 Z512 15)⟩,⟨Z1317,Z5315,Z1317,Z1317⟩,⟨(R u103 Z2028 103),Z6174,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2892,Z7129,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z709 15),Z4250,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1470,Z5487,Z1470,Z1470⟩,⟨Z2239,Z6412,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7262,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3352,Z7455,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4512,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u1 Z1674 1),(R Z5764 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2601,Z6714,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z335 4),Z3616,Z7675,(R u4 Z335 4)⟩,⟨Z1169,Z4704,Z1169,Z1169⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5974,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2747 117),Z6941,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3832,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2072,Z6234,Z2072,Z2072⟩,⟨Z2910,Z7178,Z2910,Z2910⟩⟩,⟨⟨(R u15 Z725 15),Z4291,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨Z2334,(R Z6490 u64 64),Z2334,Z2334⟩,⟨(R u124 Z3089 124),Z7294,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,Z7481,(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4584 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1741,(R Z5789 u112 112),Z1741,Z1741⟩,⟨Z2659,(R Z6792 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z373 68),Z3690,Z7707,(R u68 Z373 68)⟩,⟨(R u86 Z1211 86),Z5208,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u46 Z1939 46),Z6042,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7004,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,⟨Z1376,(R Z5401 u112 112),Z1376,Z1376⟩,⟨(R u46 Z2147 46),Z6306,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2934 121),Z7197,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4340,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨(R u46 Z2362 46),Z6542,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3105,Z7344,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z7409,(R u65 Z20 65)⟩,⟨Z935,(R Z4396 u112 112),Z935,Z935⟩,⟨(R u15 Z1573 15),(R Z5671 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6598 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3506,Z7588,(R u65 Z202 65)⟩,⟨(R u86 Z1119 86),Z4642,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z1802 103),Z5830,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2700 124),Z6905,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z436,Z3756,Z7760,Z436⟩,⟨Z1282,(R Z5278 u112 112),Z1282,Z1282⟩,⟨(R u103 Z2010 103),Z6126,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2845 117),Z7073,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4220,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1422,Z5453,Z1422,Z1422⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7243,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3314 u96 96) u112 112),Z7436,(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R Z4486 u112 112),Z968,Z968⟩,⟨(R u32 Z1617 32),Z5700,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6666,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u86 Z264 86),Z3585,Z7646,(R u86 Z264 86)⟩,⟨Z1146,Z4673,Z1146,Z1146⟩,⟨(R u68 Z1851 68),Z5859,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6926,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z529,Z3795,(R Z7807 u64 64),Z529⟩,⟨Z1325,Z5326,Z1325,Z1325⟩,⟨Z2044,Z6190,Z2044,Z2044⟩,⟨Z2896,Z7137,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z713 15),Z4258,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1475,(R Z5493 u112 112),Z1475,Z1475⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨(R u121 Z3036 121),Z7266,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3359,(R Z7460 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R (R Z4562 u106 106) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1698 65),(R (R Z5769 u106 106) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6728,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z345 4),Z3620,(R Z7686 u64 64),(R u4 Z345 4)⟩,⟨Z1176,Z4714,Z1176,Z1176⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5989,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2751 117),(R Z6958 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3840,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,(R Z5376 u106 106),Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z6250,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z7183,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,Z4296,Z758,Z758⟩,⟨(R u32 Z1513 32),(R Z5545 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2344 u110 110),Z6498,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3093 124),Z7298,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,(R Z7488 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4596 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1761,(R Z5798 u112 112),Z1761,Z1761⟩,⟨Z2663,Z6842,Z2663,Z2663⟩⟩,⟨⟨Z384,Z3719,Z7718,Z384⟩,⟨(R u86 Z1221 86),Z5221,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z1957,Z6061,Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z7013,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3883,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1381,Z5407,Z1381,Z1381⟩,⟨(R u46 Z2154 46),Z6318,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2938 121),Z7217,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z864,Z4350,Z864,Z864⟩,⟨(R u32 Z1557 32),(R Z5570 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R Z2373 u14 14) 46),Z6549,(R u46 (R Z2373 u14 14) 46),(R u46 (R Z2373 u14 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R Z7422 u64 64),(R u65 Z25 65)⟩,⟨Z942,Z4404,Z942,Z942⟩,⟨Z1597,(R Z5680 u112 112),Z1597,Z1597⟩,⟨Z2459,Z6610,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z213 65),Z3540,Z7603,(R u65 Z213 65)⟩,⟨(R u86 Z1123 86),Z4648,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u124 Z2707 124),Z6909,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z464,Z3763,Z7771,Z464⟩,⟨Z1300,Z5290,Z1300,Z1300⟩,⟨(R u103 Z2016 103),Z6142,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2859,(R Z7081 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4230,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u124 Z1430 124),(R Z5468 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2230,Z6382,Z2230,Z2230⟩,⟨(R u121 Z2981 121),Z7248,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3323,(R Z7443 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1627 32),(R Z5753 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2560,Z6682,Z2560,Z2560⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3593,Z7655,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1157,Z4688,Z1157,Z1157⟩,⟨(R u68 Z1859 68),Z5871,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z543,Z3801,Z7834,Z543⟩,⟨Z1330,Z5334,Z1330,Z1330⟩,⟨(R Z2053 u39 39),Z6202,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2902,(R Z7144 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z717 15),(R Z4274 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1485,Z5501,Z1485,Z1485⟩,⟨(R Z2268 u60 60),Z6453,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3040 121),Z7278,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3376,(R Z7467 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z4568 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1712,(R Z5777 u106 106),Z1712,Z1712⟩,⟨Z2623,(R Z6763 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z352 4),Z3637,Z7694,(R u4 Z352 4)⟩,⟨Z1180,Z4730,Z1180,Z1180⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z6981 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R Z5383 u112 112),Z1367,Z1367⟩,⟨(R u121 Z2123 121),Z6266,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z7189,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4310,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1533,(R Z5550 u106 106),Z1533,Z1533⟩,⟨(R u46 Z2349 46),Z6526,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3097 124),Z7304,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3462,(R Z7511 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),Z4613,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨Z2670,(R Z6862 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z395 1),Z3726,Z7733,(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),Z5233,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z7028,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z634 78),(R Z3935 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1388,Z5417,Z1388,Z1388⟩,⟨Z2194,Z6328,Z2194,Z2194⟩,⟨(R u121 Z2942 121),(R Z7226 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z888,Z4362,Z888,Z888⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5576,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u15 Z2405 15),Z6562,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7368,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3207 u110 110),Z7395,(R u1 Z12 1)⟩,⟨Z899,Z4368,Z899,Z899⟩,⟨Z1566,(R Z5663 u106 106),Z1566,Z1566⟩,⟨(R u15 Z2414 15),Z6570,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u68 Z173 68),Z3491,Z7567,(R u68 Z173 68)⟩,⟨(R u86 Z1110 86),(R Z4623 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1790 u39 39),(R Z5817 u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2690 u60 60),Z6886,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7740 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5254,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1975 u110 110),(R Z6098 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),Z7038,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4194,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨Z2216,(R Z6346 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z7233,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3259,Z7428,(R u65 Z30 65)⟩,⟨Z954,Z4420,Z954,Z954⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5687 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u46 Z2469 46),Z6630,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z228,Z3566,Z7633,Z228⟩,⟨(R u86 Z1128 86),(R Z4658 u112 112),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u4 Z1831 4),(R Z5846 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6915,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z493,Z3780,Z7782,Z493⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨(R u103 Z2025 103),(R Z6166 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2884 u64 64),Z7123,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4240,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1450,Z5479,Z1450,Z1450⟩,⟨Z2236,Z6406,Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7257,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3339,(R Z7452 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z4507,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5761 u106 106) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,(R Z6708 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u103 Z323 103),Z3613,(R Z7666 u64 64),(R u103 Z323 103)⟩,⟨Z1163,Z4696,Z1163,Z1163⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z6938,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3828,(R Z7852 u64 64),(R u4 Z551 4)⟩,⟨Z1338,Z5355,Z1338,Z1338⟩,⟨(R u103 Z2062 103),Z6226,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2907,(R Z7172 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z722 15),(R Z4286 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1497,(R Z5522 u106 106),Z1497,Z1497⟩,⟨(R u46 Z2299 46),Z6474,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3086 124),Z7290,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3412,Z7477,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z4576 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1736,(R Z5784 u106 106),Z1736,Z1736⟩,⟨Z2648,Z6785,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z367 68),Z3645,Z7703,(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R Z5201 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R u117 Z2780 117),Z6998,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3876,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1373,Z5395,Z1373,Z1373⟩,⟨(R u46 Z2137 46),Z6294,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2931 121),Z7194,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4322,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u86 Z1544 86),(R Z5559 u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u46 Z2356 46),Z6537,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3102 124),Z7338,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u64 64),Z7402,(R u1 Z16 1)⟩,⟨Z914,(R Z4384 u106 106),Z914,Z914⟩,⟨(R u15 Z1570 15),(R Z5667 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2439,Z6592,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z180 1),Z3498,Z7579,(R u1 Z180 1)⟩,⟨(R u86 Z1116 86),Z4629,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z1796 103),(R Z5822 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2694 124),Z6901,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3741,Z7751,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5273 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2007 103),Z6114,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2836 117),Z7056,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4214 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1405 32),Z5449,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2221,Z6358,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7239,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3292,(R Z7433 u64 64),(R u65 Z34 65)⟩,⟨Z964,Z4480,Z964,Z964⟩,⟨(R u32 Z1611 32),(R Z5692 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6654,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u86 Z257 86),Z3577,Z7641,(R u86 Z257 86)⟩,⟨Z1135,(R Z4670 u112 112),Z1135,Z1135⟩,⟨(R u4 Z1837 4),Z5855,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z6921,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z517,Z3789,(R Z7790 u64 64),Z517⟩,⟨Z1319,(R Z5317 u106 106),Z1319,Z1319⟩,⟨(R u103 Z2029 103),Z6178,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2893,Z7132,Z2893,Z2893⟩⟩,⟨⟨(R u15 Z710 15),Z4252,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1471,(R Z5488 u112 112),Z1471,Z1471⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7263,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3353,Z7456,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4554 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1689 65),(R Z5766 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6716,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z339 4),Z3617,(R Z7677 u64 64),(R u4 Z339 4)⟩,⟨Z1172,Z4705,Z1172,Z1172⟩,⟨(R u117 Z1903 117),Z5978,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6943,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3833,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5362,Z1346,Z1346⟩,⟨(R Z2082 u112 112),Z6238,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2911,Z7179,Z2911,Z2911⟩⟩,⟨⟨(R u15 Z728 15),Z4292,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1501 32),Z5531,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2336,(R Z6492 u64 64),Z2336,Z2336⟩,⟨(R u124 Z3090 124),Z7295,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3418,(R Z7482 u64 64),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4586 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1744,Z5794,Z1744,Z1744⟩,⟨Z2660,(R Z6805 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z377 68),Z3691,Z7710,(R u68 Z377 68)⟩,⟨(R u86 Z1212 86),Z5210,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u46 Z1942 46),Z6046,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2784 117),Z7006,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z611 15),Z3880,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1377,(R Z5402 u112 112),Z1377,Z1377⟩,⟨(R u46 Z2148 46),Z6309,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u121 Z2935 121),Z7199,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4342 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1554 32),(R Z5566 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2365 46),Z6544,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,(R Z7410 u64 64),(R u65 Z21 65)⟩,⟨Z938,Z4398,Z938,Z938⟩,⟨Z1590,(R Z5673 u112 112),Z1590,Z1590⟩,⟨(R u46 Z2455 46),(R Z6600 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3536,Z7595,(R u65 Z206 65)⟩,⟨(R u86 Z1120 86),Z4643,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z1803 103),Z5831,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2701 124),Z6906,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z440,Z3758,(R Z7762 u64 64),Z440⟩,⟨Z1288,Z5281,Z1288,Z1288⟩,⟨(R u103 Z2011 103),Z6129,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7074,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4222,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1423,(R Z5465 u106 106),Z1423,Z1423⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7245,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3317,Z7438,(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R Z4488 u112 112),Z969,Z969⟩,⟨(R u32 Z1618 32),Z5703,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3587,Z7649,(R u86 (R u78 Z268 78) 86)⟩,⟨Z1151,Z4674,Z1151,Z1151⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6929,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z535,Z3797,Z7809,Z535⟩,⟨Z1326,Z5328,Z1326,Z1326⟩,⟨Z2045,Z6193,Z2045,Z2045⟩,⟨Z2899,Z7140,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z714 15),Z4260,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1476,Z5495,Z1476,Z1476⟩,⟨Z2264,(R Z6446 u64 64),Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z7267,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3372,Z7462,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R Z4564 u106 106) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1700 65),(R (R Z5770 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6740,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z346 4),Z3632,(R Z7687 u64 64),(R u4 Z346 4)⟩,⟨Z1177,Z4716,Z1177,Z1177⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5994,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2752 117),(R Z6970 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3841,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1362,(R Z5378 u106 106),Z1362,Z1362⟩,⟨(R u57 Z2091 57),Z6253,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2918 57),Z7185,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4298,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5546 u106 106),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R Z2345 u110 110),Z6502,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3094 124),Z7300,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3427,Z7492,(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z4600,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1762 u106 106),(R Z5800 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z6847 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z387,Z3722,Z7720,Z387⟩,⟨(R u86 Z1224 86),(R Z5225 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1962,Z6062,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7015 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3884,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2156,Z6319,Z2156,Z2156⟩,⟨(R u121 Z2939 121),Z7218,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z879,Z4352,Z879,Z879⟩,⟨(R u32 Z1558 32),(R Z5571 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7364,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,Z7423,(R u65 Z26 65)⟩,⟨Z943,Z4406,Z943,Z943⟩,⟨(R (R Z1600 u79 79) u96 96),Z5681,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2461,Z6618,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z214 65),Z3546,(R Z7604 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1124 86),(R Z4650 u112 112),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u4 Z1822 4),(R Z5841 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2709 124),Z6910,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z466 u14 14),Z3764,Z7773,(R Z466 u14 14)⟩,⟨Z1302,(R Z5296 u112 112),Z1302,Z1302⟩,⟨(R u103 Z2018 103),Z6146,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4233,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u124 Z1435 124),(R Z5469 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2232,Z6394,Z2232,Z2232⟩,⟨Z2999,Z7250,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3325,Z7444,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5754 u106 106) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,(R Z6686 u64 64),Z2576,Z2576⟩⟩,⟨⟨Z281,Z3594,Z7657,Z281⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨(R u68 Z1860 68),Z5914,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3806,(R Z7836 u64 64),(R Z544 u79 79)⟩,⟨Z1331,Z5336,Z1331,Z1331⟩,⟨(R Z2055 u39 39),Z6206,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2903,Z7146,Z2903,Z2903⟩⟩,⟨⟨(R u15 Z718 15),(R Z4275 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1487,Z5502,Z1487,Z1487⟩,⟨(R u124 Z2276 124),Z6454,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3041 121),Z7280,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3378,Z7472,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4569 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1723,(R Z5778 u106 106),Z1723,Z1723⟩,⟨Z2634,Z6776,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3639,Z7695,(R u4 Z353 4)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z6983,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1368,Z5388,Z1368,Z1368⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4311,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5551,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u46 Z2350 46),(R Z6530 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3098 124),Z7305,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7520,(R u68 Z169 68)⟩,⟨(R u86 Z1104 86),Z4614,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1773,Z5809,Z1773,Z1773⟩,⟨Z2672,(R Z6873 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),Z3727,Z7735,(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5234,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1971 u110 110),Z6078,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2808 53),(R Z7030 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3954,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨Z2196,Z6330,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4364,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u32 Z1562 32),Z5579,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2407,Z6564,Z2407,Z2407⟩,⟨Z3158,(R Z7369 u64 64),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41862 ok41862)
