import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s39143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 1153022669206519822) (lf 155653)) (node (lf 2214846489) (lf 1144039658604183652) (lf 140753059151976) (lf 2214846489)) (node (lf 1017924579749298371) (lf 9298276004821570879540) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 62129454243881) (lf 1044959918455324698) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885787659) (lf 3375437) (lf 720658409657204758) (lf 2885787659)) (node (lf 15637749927) (lf 9297996769550045495326) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 9371927887421373104206) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1022418282294476848) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 3252619) (lf 846773497706709024) (lf 1204243)) (node (lf 3288703017) (lf 1080966172666970156) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 1022399588180606988) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 1022431477373730878) (lf 974947) (lf 974947))) (node (node (lf 14698111115) (lf 1080959575597105159) (lf 7231952435987167510576) (lf 14698111115)) (node (lf 8120639529) (lf 9150512897748741242926) (lf 8120639529) (lf 8120639529)) (node (lf 17114587295) (lf 1022413882368851988) (lf 17114587295) (lf 17114587295)) (node (lf 1153060609606975724) (lf 7674638245168773726220) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335435) (lf 3227943) (lf 936826793993306126) (lf 1335435)) (node (lf 11476983971) (lf 1135043453861691397) (lf 8560226107782356140102) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 9371873833230728282170) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 1022425977802244128) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797121270128132100) (lf 3277145) (lf 1153025968278323222) (lf 9887797121270128132100)) (node (lf 3959775243) (lf 9371873817837565493278) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 8855464095949909688410) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1044931877553332272) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1044938478381236256) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 1135020364117164076) (lf 3557187603) (lf 3557187603)) (node (lf 16376168596) (lf 855760901658624012) (lf 16376168596) (lf 16376168596)) (node (lf 8121131109) (lf 1044943972181237830) (lf 8121131109) (lf 8121131109))) (node (node (lf 846764701211852940) (lf 1135006070465789959) (lf 8191210149419573297200) (lf 846764701211852940)) (node (lf 105016045559963) (lf 9298194936729743179822) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181687968) (lf 693636812631130134) (lf 17181687968) (lf 17181687968)) (node (lf 1148555359906676926) (lf 140746884317196) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 188423) (lf 3375413) (lf 720657310414012436) (lf 188423)) (node (lf 1026919682161262724) (lf 1080950779504066590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028807) (lf 9150666026733141884986) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 792723701014855716) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 3375461) (lf 8191093043734633545754) (lf 96216999387275)) (node (lf 26941189349391) (lf 9150666011339979096094) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 9371981942711529554020) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 124806918504504) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 1026907583170199559) (lf 8560289137286418513952) (lf 10671546515)) (node (lf 11363716796102272647188) (lf 1144040757645852716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52233044189211) (lf 1022405085873045518) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800679) (lf 17181728856) (lf 8523800679) (lf 8523800679))) (node (node (lf 52231030448159) (lf 1135009369000722439) (lf 855787295641944120) (lf 52231030448159)) (node (lf 8523341883) (lf 9371783757939645825076) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 82470016581654) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3285391) (lf 6493947546356924235790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 3350935) (lf 1153030366190682132) (lf 1187975)) (node (lf 15503581351) (lf 7527082316872943042590) (lf 15503581351) (lf 15503581351)) (node (lf 6107537483) (lf 9150611993433217990732) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 792724800526483494) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3359083) (lf 891797394789285914) (lf 3288473613)) (node (lf 96218744414351) (lf 1144009971319816236) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 137998105337868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057660081) (lf 138002669469776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 125351036813317) (lf 1153043561404153892) (lf 12416393367)) (node (lf 12819308695) (lf 7527109347266800336942) (lf 12819308695) (lf 12819308695)) (node (lf 191323345494092) (lf 78071970103310) (lf 191323345494092) (lf 191323345494092)) (node (lf 1024123) (lf 7674521151578461880332) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615247) (lf 1135020364117164037) (lf 104466221858878) (lf 88521357615247)) (node (lf 17114325151) (lf 8855419039062914973748) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563297027211302) (lf 103364428587034) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244301) (lf 738668410388643854) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3178785) (lf 140750105985038) (lf 155655)) (node (lf 10805829777) (lf 1080990361923141639) (lf 140750239760446) (lf 10805829777)) (node (lf 13758931139) (lf 8043699252721969889338) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227529) (lf 1022408385615937568) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3408207) (lf 1153009475603660822) (lf 10403029131)) (node (lf 12416589993) (lf 8412634118803669221406) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 9298185947122674466894) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 138001327194160) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 3449251) (lf 8191147090228696973344) (lf 5570207763)) (node (lf 7583703057) (lf 927853678659469356) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1022405085738827788) (lf 16174948557) (lf 16174948557)) (node (lf 811059) (lf 124807321190462) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 1144009971790233646) (lf 8560118009296671146032) (lf 120409073901723)) (node (lf 12416622745) (lf 8486484154289517969454) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612367) (lf 124807187431444) (lf 140202699612367) (lf 140202699612367)) (node (lf 69826975096895) (lf 7674674273965792755724) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597603) (lf 3391789) (lf 999877188910809102) (lf 1597603)) (node (lf 29140078338083) (lf 1144052852273938437) (lf 1153043563685855302) (lf 29140078338083)) (node (lf 13893181639) (lf 9150566947541339553850) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388457) (lf 124805307891744) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758505101) (lf 3391835) (lf 82469546819606) (lf 13758505101)) (node (lf 12550758563) (lf 9150566932148176764958) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 9150621008329054142554) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 140752723509296) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220755) (lf 3473791) (lf 1153025968949411872) (lf 1220755)) (node (lf 12148170915) (lf 1080983764853276716) (lf 12148170915) (lf 12148170915)) (node (lf 1818774) (lf 1022431474018287628) (lf 1818774) (lf 1818774)) (node (lf 7852564533) (lf 124808529117264) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364428988556) (lf 1144013270459334708) (lf 882802290162434096) (lf 103364428988556)) (node (lf 9224227824150620029082) (lf 9372026949020989390894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 738672808904917014) (lf 827491) (lf 827491)) (node (lf 17249067257) (lf 666610816350584846) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1237127) (lf 3522869) (lf 1153018271562596372) (lf 1237127)) (node (lf 56628003266595) (lf 6641611579735509680158) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973352521) (lf 9372062984415078187066) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 103365099675684) (lf 909411) (lf 909411))) (node (node (lf 113811198828687) (lf 3506533) (lf 792718202986954778) (lf 113811198828687)) (node (lf 34637770711055) (lf 9372062969021915398174) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945547) (lf 9372063007504822370404) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992432) (lf 1044936275599843384) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 1134993975837704197) (lf 846773497975144484) (lf 1677910037)) (node (lf 103916265447573) (lf 1135043453861691436) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961242) (lf 792711606386950158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164312) (lf 1044957166320771166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696870927) (lf 1035940071326973957) (lf 8191210153817619808312) (lf 34636696870927)) (node (lf 34638576082975) (lf 9150503893848021368884) (lf 34638576082975) (lf 34638576082975)) (node (lf 134705812644005) (lf 1044917583902171158) (lf 134705812644005) (lf 134705812644005)) (node (lf 3482023) (lf 693632414114856974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 3522881) (lf 6493947550754970746902) (lf 1253509)) (node (lf 3288670247) (lf 8486313008707584557086) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 9150621000632472748108) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 103365233893414) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3539307) (lf 84668570075162) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 981883680853491756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 137999850168358) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 12617277532) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828750302635278484) (lf 131948911886341) (lf 8560081975002093977638) (lf 828750302635278484)) (node (lf 12013854871) (lf 8486340039101441851438) (lf 12013854871) (lf 12013854871)) (node (lf 69825364451359) (lf 140752723230734) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072827) (lf 1153006176397639692) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326799) (lf 1117012562409111557) (lf 107764756742212) (lf 122606352326799)) (node (lf 4228325409) (lf 8486529193584326639668) (lf 4228325409) (lf 4228325409)) (node (lf 131407143297191) (lf 1022421579353014298) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 747675609643401230) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 855762000432054286) (lf 548875)) (node (lf 1319057) (lf 1144040757645852677) (lf 1153043563148984382) (lf 1319057)) (node (lf 125907840344261) (lf 9150503897146556252218) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 828750299010629664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3539279) (lf 1153018271696814102) (lf 11476787339)) (node (lf 1400875) (lf 9298077834343338311710) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9298194954321929224270) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 891809489886953520) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 3219847) (lf 828750298540867616) (lf 10134659219)) (node (lf 97318457376912) (lf 1080976068271767596) (lf 97318457376912) (lf 97318457376912)) (node (lf 16174948497) (lf 1022408384273760268) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 891820485003231300) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 1035926877187244037) (lf 103365904891952) (lf 12684894363)) (node (lf 1116994424494424216) (lf 9371927869829187059758) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14966972575) (lf 891794096724164628) (lf 14966972575) (lf 14966972575)) (node (lf 14093884496544365527102) (lf 103363489005580) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3522861) (lf 1153049057485979662) (lf 303109)) (node (lf 55528894308389) (lf 783713199668428830) (lf 1044949469739319376) (lf 55528894308389)) (node (lf 127007486173379) (lf 8855464078357723643962) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803241) (lf 1022439171941974048) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43432789811215) (lf 3539291) (lf 6493974574551758274586) (lf 43432789811215)) (node (lf 26941055082509) (lf 8855464062964560855070) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784587) (lf 9298239996915272777818) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175194319) (lf 124807187726392) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147957909) (lf 119855827861509) (lf 936836689329520672) (lf 12147957909)) (node (lf 1466515) (lf 1035953265466703916) (lf 1466515) (lf 1466515)) (node (lf 189124053770312) (lf 1044912086344032268) (lf 189124053770312) (lf 189124053770312)) (node (lf 16712114357) (lf 1130531063778312272) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 1035930177937129530) (lf 936845485690978352) (lf 18144022454287)) (node (lf 12685107381) (lf 7527109350565335220276) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 792716004433461270) (lf 1876195) (lf 1876195)) (node (lf 17249050865) (lf 6493929531958414721038) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 139269) (lf 3309881) (lf 103364025876500) (lf 139269)) (node (lf 10847144907794660253702) (lf 8043564129339985739806) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399367) (lf 9298086866831360507980) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1022425978070679588) (lf 811051) (lf 811051))) (node (node (lf 7600842271574581174406) (lf 3424615) (lf 8191183115727181119514) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 918829986595848236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 9372026979807314968678) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 104466221916222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 98959536521223) (lf 828752497564123172) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 7600869301964008489006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 137453853434058) (lf 124807187382286) (lf 137453853434058) (lf 137453853434058)) (node (lf 141303956283577) (lf 6493893502061884063756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 52228882882575) (lf 1135019264605519877) (lf 1153029269094957112) (lf 52228882882575)) (node (lf 12819325103) (lf 8412643138097551884340) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 1022405086678351898) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 846764700405596174) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646737) (lf 3227973) (lf 693636812161368086) (lf 1646737)) (node (lf 3825541157) (lf 9371756724247253647390) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 9372026965513663807564) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 882796793074057254) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3441009) (lf 140747823874074) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 1116991671687872556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 138001460781118) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107209818288) (lf 124809469460574) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404368998033136959498) (lf 138546786959365) (lf 1153022670817132582) (lf 10404368998033136959498)) (node (lf 101167016493206) (lf 9371783754641110941742) (lf 101167016493206) (lf 101167016493206)) (node (lf 14967070927) (lf 693635713119502356) (lf 14967070927) (lf 14967070927)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701))) (node (node (lf 105014031999119) (lf 1035953265466703877) (lf 999913479102775376) (lf 105014031999119)) (node (lf 175926021652512) (lf 9371972909123995729972) (lf 175926021652512) (lf 175926021652512)) (node (lf 1071983720075411622) (lf 1022431474957811738) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178773) (lf 7010555459613533536270) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1153025967741452302) (lf 1138821)) (node (lf 3422855203) (lf 1117024658043895920) (lf 999906875724759108) (lf 3422855203)) (node (lf 1630279) (lf 8486430117691059191866) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 138001327063072) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 140750106050582) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 8486430102297896402974) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 9298276019115222040654) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 124806381633584) (lf 7584211047) (lf 7584211047))) (node (node (lf 801725406134829203) (lf 3441021) (lf 936852087324147744) (lf 801725406134829203)) (node (lf 1080961229026295952) (lf 981897974504865836) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443285653) (lf 1022418279878557708) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 1044942872669610052) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 1116991672560844852) (lf 140750106263600) (lf 10805747853)) (node (lf 11585104751532957843482) (lf 9298185929530488422446) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248805025) (lf 999880487781253140) (lf 17248805025) (lf 17248805025)) (node (lf 141304358756543) (lf 8191237151226128269324) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1351813) (lf 3457327) (lf 8191048004439824875540) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 927828389891768350) (lf 127550328897624) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 8855473085556978401338) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 1130531060557086752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370651179753903570950) (lf 3342685) (lf 7674566195271317061658) (lf 81605370651179753903570950)) (node (lf 11068532859376786292748) (lf 8855473070163815612446) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232238784527) (lf 9372081016405773746266) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 891813887933464632) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256524826167014998022) (lf 918821190502694917) (lf 1044923081460219936) (lf 10256524826167014998022)) (node (lf 31339638464533) (lf 1144039658134208556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248486395928) (lf 1022399588314824718) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2007269) (lf 122052435230808) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121431) (lf 1080966174210916410) (lf 140749300269104) (lf 34636831121431)) (node (lf 138551150198964) (lf 8486340042399976734772) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 882787996981035030) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 675618015605342222) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598033) (lf 3440955) (lf 855765299235373076) (lf 598033)) (node (lf 15503532199) (lf 9150368773764572102686) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 9298140910026889052236) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 124805576359972) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3228009) (lf 140750106083354) (lf 2214731791)) (node (lf 105015240155303) (lf 1035923578652311596) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491791) (lf 9298276037806919712880) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191877809) (lf 108864268427334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 102263641554988) (lf 855774095328395300) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 8855247898978539700270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331803290) (lf 1022425976594284558) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410180968632) (lf 6051198665889813790732) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 86441664369572614550798350) (lf 1026933971449659397) (lf 140749837140024) (lf 86441664369572614550798350)) (node (lf 140200551866543) (lf 9298086853637220974644) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 792718203456716826) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293449) (lf 720654011610693646) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454317793767374980) (lf 3162439) (lf 846764700942467094) (lf 7379454317793767374980)) (node (lf 7046897705) (lf 8412553054010376405022) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 8486484171881704013902) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 124805710544934) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 3359091) (lf 846766900636844064) (lf 11879587985)) (node (lf 62125695688749) (lf 927843783054671916) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226405969936) (lf 1022395190134030348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 17181728956) (lf 958563) (lf 958563))) (node (node (lf 14698143899) (lf 139647037456428) (lf 1153029267886997542) (lf 14698143899)) (node (lf 3825639465) (lf 9371864819434403758126) (lf 3825639465) (lf 3825639465)) (node (lf 2089183) (lf 1022407285298987028) (lf 2089183) (lf 2089183)) (node (lf 1711436586065690716) (lf 747674510131773452) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140627843104918) (lf 1117018059967332359) (lf 122058407919708) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 137999044804634) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326229) (lf 1153018271159943182) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 855787292823371790) (lf 286725)) (node (lf 2214846481) (lf 1144039658134208519) (lf 891817185998585918) (lf 2214846481)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 738678306463055904) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033271307) (lf 3457357) (lf 720658409925640214) (lf 5033271307)) (node (lf 11879653541) (lf 9371783745845017919518) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688525) (lf 8486529207877977800782) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 103365904982064) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3375481) (lf 7010555469509138186272) (lf 1543675923)) (node (lf 7583703085) (lf 1116994970222805036) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 693631315072991244) (lf 16174948559) (lf 16174948559)) (node (lf 974931) (lf 1130517868430622782) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 1135002771930857477) (lf 7305739412282139934768) (lf 14698373275)) (node (lf 8120639513) (lf 9298086850338686091310) (lf 8120639513) (lf 8120639513)) (node (lf 14967070927) (lf 828743701940862996) (lf 14967070927) (lf 14967070927)) (node (lf 1153060609606975676) (lf 792710506405560332) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1153035863346249742) (lf 1597579)) (node (lf 12013854883) (lf 1144050653250650117) (lf 1153035867104346182) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 8412697184591615311930) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 1022431475360464928) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797121270329483268) (lf 3293529) (lf 7674728322658879438870) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 8412697169198452523038) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697860) (lf 9298185953719744233562) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 1044959919931719728) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243022086067363844) (lf 3383707) (lf 140750106132512) (lf 1243022086067363844)) (node (lf 3959840803) (lf 1144027563506122796) (lf 3959840803) (lf 3959840803)) (node (lf 16376168596) (lf 1022421578413490188) (lf 16376168596) (lf 16376168596)) (node (lf 8121131061) (lf 1044959921408114758) (lf 8121131061) (lf 8121131061))) (node (node (lf 87971266199692) (lf 1144013269854748677) (lf 8560145030894435418160) (lf 87971266199692)) (node (lf 103916399583387) (lf 9371981913024715604014) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752388227232) (lf 1022401787874983958) (lf 140752388227232) (lf 140752388227232)) (node (lf 141304359002353) (lf 999876089399181324) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 319495) (lf 3391797) (lf 6789194534027151147028) (lf 319495)) (node (lf 1026919682362613892) (lf 1116979577059901470) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 1022413883442593828) (lf 1007725) (lf 1007725))) (node (node (lf 113810124972175) (lf 3391845) (lf 6789194537325686030362) (lf 113810124972175)) (node (lf 34637904994343) (lf 9298239963929923944478) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 9150666049822886068324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913457) (lf 124806918537272) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 1035914782559158279) (lf 1153049058693939232) (lf 1237139)) (node (lf 11363716797751741415444) (lf 1117024657037197356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 51133398212635) (lf 1022407284896333838) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 17181925464) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 1144016568389681157) (lf 103366441795640) (lf 17044242358287)) (node (lf 4228243487) (lf 8043699249423435006004) (lf 4228243487) (lf 4228243487)) (node (lf 107598678058756990325784612) (lf 124804636803094) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293443) (lf 7010456380421731205134) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384583) (lf 3375425) (lf 1153035863748902932) (lf 1384583)) (node (lf 8486285992611741450374) (lf 7600869293167915466782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 9298185946023162839116) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1022413883576811558) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 3391851) (lf 1153030366593335322) (lf 5435957261)) (node (lf 105015105904783) (lf 837768490630152236) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 137998239555598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 12617277528) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805780629) (lf 125351036813319) (lf 6789194543922755797030) (lf 10805780629)) (node (lf 12416508055) (lf 7600896323561772761134) (lf 12416508055) (lf 12416508055)) (node (lf 1826911) (lf 137998239498254) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 675616916093714444) (lf 1040507) (lf 1040507))) (node (node (lf 88521357582479) (lf 1144027564110495822) (lf 999903583498125374) (lf 88521357582479)) (node (lf 140200551768223) (lf 9150566944242804670516) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777095) (lf 124807187480602) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260685) (lf 8191093037137563779086) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 7231979438893234110478) (lf 548871)) (node (lf 1319071) (lf 1117019159478976517) (lf 999903577189875774) (lf 1319071)) (node (lf 125907840311491) (lf 8412634134196832010298) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 792721501991600160) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3440975) (lf 846773497035620374) (lf 11476770955)) (node (lf 15637815465) (lf 8486421095098641645598) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 9371972923417646891086) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 1022421580829409328) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 3473785) (lf 1153018272367902752) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 981896874993221676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 738667311346778124) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 138001460723774) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 1144009971924451374) (lf 1153022671488221232) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8855419035764380090414) (lf 16711622837) (lf 16711622837)) (node (lf 122610245034143) (lf 855765299705135124) (lf 122610245034143) (lf 122610245034143)) (node (lf 14093884496544902529118) (lf 828739303424589836) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 1044913185855602702) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 1144052852743716988) (lf 1044949469739286608) (lf 55528357404707)) (node (lf 127007486189767) (lf 9298140900131284402234) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 87967574753312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3440987) (lf 999881586957320214) (lf 918813498284261508)) (node (lf 12550758539) (lf 9298140884738121613342) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 9298194960918998990938) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 140749300523056) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925139) (lf 3506559) (lf 7674728328156437577760) (lf 12147925139)) (node (lf 12148170899) (lf 1117012562409111596) (lf 12148170899) (lf 12148170899)) (node (lf 1622166) (lf 76972458442764) (lf 1622166) (lf 1622166)) (node (lf 16980582645) (lf 138002668650576) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364831641740) (lf 981886979388424197) (lf 1153029268558086192) (lf 103364831641740)) (node (lf 9224227824150619963546) (lf 9298276001523035996206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 17249067249) (lf 8191020979543525720078) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1368199) (lf 3178809) (lf 828743701202665492) (lf 1368199)) (node (lf 10846892702916925472774) (lf 6862972508620426952734) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 9372080998813587701818) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 124807187562532) (lf 909387) (lf 909387))) (node (node (lf 6420178585566483398790) (lf 3539301) (lf 8191147086930162090010) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 9372080983420424912926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300559) (lf 9372081021903331885156) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225344864161882050265136) (lf 1044959920468590648) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214797335) (lf 1134993975837704199) (lf 7010555471708161441828) (lf 2214797335)) (node (lf 101716973625493) (lf 1144050653250650156) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357895706) (lf 828740403405979662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 140752387334238) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882915343) (lf 1080976068271767557) (lf 1153025970560024632) (lf 52228882915343)) (node (lf 69823216705583) (lf 9298077846437966217268) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 1044959918186889238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 8191048001141289992206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3547567) (lf 846761402407534614) (lf 1384581)) (node (lf 3825541159) (lf 8855247890182446678046) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 9298194953222417596492) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 124807187578918) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3285391) (lf 140747823841306) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 1026919677798285356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 138000521257008) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014928) (lf 15235252316) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269787) (lf 131948911886343) (lf 1153018272770555942) (lf 1269787)) (node (lf 12819161239) (lf 8855274920576303972398) (lf 12819161239) (lf 12819161239)) (node (lf 69825364353055) (lf 140754333843470) (lf 69825364353055) (lf 69825364353055)) (node (lf 2089211) (lf 6493974566855176880140) (lf 2089211) (lf 2089211))) (node (node (lf 87421577519247) (lf 1135026961187028999) (lf 140750643232836) (lf 87421577519247)) (node (lf 4228259873) (lf 8855464075059188760628) (lf 4228259873) (lf 4228259873)) (node (lf 1071984270166999238) (lf 882790196004290586) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3211535) (lf 1153012773601722382) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 855762000700489742) (lf 286739)) (node (lf 1335331) (lf 1144040758115811430) (lf 1153049060707205182) (lf 1335331)) (node (lf 15369576645) (lf 9298077849736501100602) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 1022418281220735008) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3178833) (lf 828744800982728726) (lf 13624270987)) (node (lf 3154485291) (lf 9371864810638310735902) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 9371981930616901648462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 3375485) (lf 8191183119025716002848) (lf 10403094675)) (node (lf 131953275027624) (lf 1117004865827602476) (lf 131953275027624) (lf 131953275027624)) (node (lf 8855378520966094717072) (lf 792710506875322380) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007219) (lf 107758784020548) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 1080962874132037637) (lf 103365904924720) (lf 10403094669)) (node (lf 1531963) (lf 8486529190285791756334) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 1022425976996937748) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 140750105968652) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3359023) (lf 5903633724897170210836) (lf 565253)) (node (lf 55528894341157) (lf 810734797835304990) (lf 140751447752784) (lf 55528894341157)) (node (lf 15503777987) (lf 9150611983537613340730) (lf 15503777987) (lf 15503777987)) (node (lf 9150666052579048063176) (lf 1130525562998865952) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43432789794827) (lf 3195229) (lf 846764701210902554) (lf 43432789794827)) (node (lf 11068262641749675245580) (lf 9150611968144450551838) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523139599) (lf 9372026973210245202010) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194287) (lf 138001327259704) (lf 16175194287) (lf 16175194287))) (node (node (lf 1482901) (lf 131950455947269) (lf 936836689597956128) (lf 1482901)) (node (lf 12550824099) (lf 1080989262411497516) (lf 12550824099) (lf 12550824099)) (node (lf 189121973256216) (lf 1044959917515800588) (lf 189121973256216) (lf 189121973256216)) (node (lf 16980549861) (lf 140752723771472) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121435) (lf 1080966172666970117) (lf 1153035865627951152) (lf 34636831121435)) (node (lf 139100906021045) (lf 7600896326860307644468) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 828744801452490774) (lf 1892579) (lf 1892579)) (node (lf 17249018097) (lf 7010438366023221690382) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 335877) (lf 3326265) (lf 140750106034196) (lf 335877)) (node (lf 10847144907794593103878) (lf 8412499010814847860766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 8412697194487219961932) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1022431475628900388) (lf 614443) (lf 614443))) (node (node (lf 7600842271574514024582) (lf 3457383) (lf 855787293628678170) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 927837185984806956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609573945487) (lf 9298276032309361573990) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419363561) (lf 124807321976894) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 102258474057733) (lf 855787294299766820) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 8043591159733843034158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453853434010) (lf 138001326915598) (lf 137453853434010) (lf 137453853434010)) (node (lf 136905641238713) (lf 7674485122781442850828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431767) (lf 1135019264605519879) (lf 936849883737489464) (lf 52231030431767)) (node (lf 12819325087) (lf 8486430114392524308532) (lf 12819325087) (lf 12819325087)) (node (lf 8707908163813707907236) (lf 738675007928172570) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211529) (lf 7010483402019495477262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384601) (lf 3260741) (lf 8559982887014198624278) (lf 1384601)) (node (lf 7046766629) (lf 7527109338470707314718) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 9298276018015710412876) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 3457393) (lf 8560289133987883630618) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1135006070465789996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396576851988690042896) (lf 138002668740688) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464106941382832) (lf 127555966140515) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10404369013426501148690) (lf 139646432804869) (lf 855787294433984550) (lf 10404369013426501148690)) (node (lf 104465954029718) (lf 8043699246124900122670) (lf 104465954029718) (lf 104465954029718)) (node (lf 17114587355) (lf 720657310883774484) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050675347548) (lf 720652912367501324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606218043535) (lf 1035953265466703879) (lf 140751448539216) (lf 122606218043535)) (node (lf 175926021586976) (lf 8855473082258443518004) (lf 175926021586976) (lf 175926021586976)) (node (lf 1908841) (lf 84669039837210) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 792711605917188110) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1153029266276384782) (lf 1138823)) (node (lf 11208532131) (lf 1135039055815114757) (lf 1153043563551637572) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 8855364999165921312826) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803303) (lf 1022421579755667488) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3178841) (lf 7674701301061115166742) (lf 1155085)) (node (lf 3154468899) (lf 8855364983772758523934) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323589) (lf 9372062995410194464846) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 124806381666352) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3473789) (lf 103364831150112) (lf 1220629)) (node (lf 131953274978448) (lf 1026933971449659436) (lf 131953274978448) (lf 131953274978448)) (node (lf 1999044) (lf 103363489062924) (lf 1999044) (lf 1999044)) (node (lf 137455329886386) (lf 1130517868967493702) (lf 137455329886386) (lf 137455329886386))) (node (node (lf 12684894357) (lf 1116991671687872519) (lf 7231979457584931782704) (lf 12684894357)) (node (lf 11585104749883086422042) (lf 9371972905825460846638) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248690337) (lf 1044916484390543380) (lf 17248690337) (lf 17248690337)) (node (lf 1153061709118554334) (lf 1153029266142167052) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1613957) (lf 3522863) (lf 6789122476433113088020) (lf 1613957)) (node (lf 810740302977712260) (lf 981871586225520670) (lf 17180622936) (lf 810740302977712260)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 140752723378208) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370723237347941498886) (lf 3162463) (lf 720660608948895770) (lf 81605370723237347941498886)) (node (lf 11068532857727317475340) (lf 9150620975343705309214) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232104534031) (lf 8855473108646722584676) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718415) (lf 1022425979412856888) (lf 17114718415) (lf 17114718415))) (node (node (lf 1252013892092182534) (lf 927828389891653637) (lf 999887084515459104) (lf 1252013892092182534)) (node (lf 11363446580124630417428) (lf 1080990361923141676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1549304248486395928) (lf 693632414584619022) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2007221) (lf 127550328954968) (lf 2007221) (lf 2007221))) (node (node (lf 52229017165847) (lf 1116994970222804997) (lf 8560289146082511536176) (lf 52229017165847)) (node (lf 1564735) (lf 8855274923874838855732) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 891795196235792406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 8191029986742780477454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3473723) (lf 8191210134026410508308) (lf 335897)) (node (lf 11745419427) (lf 9297942726354516951070) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747652) (lf 9371927886321861476428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056429) (lf 1022439172210409508) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 3260777) (lf 855768597770256410) (lf 3288473615)) (node (lf 97318524477583) (lf 1080959575597105196) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 9372063014101892137072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347177) (lf 124807858847814) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155865) (lf 112155286667269) (lf 8191210142822503530532) (lf 5973155865)) (node (lf 12819308723) (lf 9150395804158429397038) (lf 12819308723) (lf 12819308723)) (node (lf 68725718605901) (lf 1022431474152505358) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754200461496) (lf 7010429357724455305228) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 86441664369572614550765582) (lf 1035941170838618117) (lf 882809993186279486) (lf 86441664369572614550765582)) (node (lf 140200551866527) (lf 9371873829932193398836) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326217) (lf 720654011879129102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3227975) (lf 7010483406417541988374) (lf 1138699)) (node (lf 11342766245) (lf 8486340030305348829214) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 8855419053356566134862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 1044926379995193382) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 3391859) (lf 738678305993293856) (lf 14027071633)) (node (lf 3288719401) (lf 981886979388424236) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 666609717308719116) (lf 14027448525) (lf 14027448525)) (node (lf 958547) (lf 17181409403) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 1026916379263352837) (lf 140748629180454) (lf 12550627475)) (node (lf 3825639449) (lf 8043708253324154880046) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 747678908648046612) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 6789194529629104635916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104910) (lf 1135032458745249797) (lf 127555966140508) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 999883786316136474) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162391) (lf 7010591488410552565774) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 936852086116188174) (lf 548869)) (node (lf 1297054836638023696) (lf 1144039658738401380) (lf 8191246185913173721150) (lf 1297054836638023696)) (node (lf 11953832472922519257092) (lf 9372080995515052818484) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1022407286104293408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812062219) (lf 3490125) (lf 8191075027137100775446) (lf 1812062219)) (node (lf 12416524453) (lf 7600977379558972555294) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 8855464089352839921742) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 124807187660848) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 3408249) (lf 7674638256163890004000) (lf 1812111379)) (node (lf 62125695672337) (lf 1135009369000722476) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448465) (lf 1022401787203895308) (lf 14027448465) (lf 14027448465)) (node (lf 974899) (lf 104460249137214) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 1135002771930857479) (lf 828759094633889840) (lf 102815008776339)) (node (lf 11511308765289616048152) (lf 9371873826633658515502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587355) (lf 1022418280415428628) (lf 17114587355) (lf 17114587355)) (node (lf 1139548161054703804) (lf 1153018271025725452) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3326247) (lf 78071500308494) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1144050653720461432) (lf 1044943972181147718) (lf 8338730055520019054755)) (node (lf 113812943986883) (lf 8486484160886587736122) (lf 113812943986883) (lf 113812943986883)) (node (lf 136905372803301) (lf 1130517866417356832) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731940491) (lf 3342681) (lf 882787996511272982) (lf 9731940491)) (node (lf 12550791339) (lf 8486484145493424947230) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 9371972930014716657754) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 1044931878828441648) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268876947) (lf 3408255) (lf 855771896305139744) (lf 10268876947)) (node (lf 1482931) (lf 1026940568519524396) (lf 1482931) (lf 1482931)) (node (lf 14966907031) (lf 882782499422896140) (lf 14966907031) (lf 14966907031)) (node (lf 8389566565) (lf 140750776721478) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364831690900) (lf 1144013270325116980) (lf 1153025970023153712) (lf 103364831690900)) (node (lf 105015911211163) (lf 9150666020136072118318) (lf 105015911211163) (lf 105015911211163)) (node (lf 17181573280) (lf 720658410395402262) (lf 17181573280) (lf 17181573280)) (node (lf 17249067261) (lf 1044912086343974924) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3424565) (lf 846773496901402644) (lf 581639)) (node (lf 1368103) (lf 1134993975837818910) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9372026955618059157562) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 828752498033885220) (lf 893003) (lf 893003))) (node (node (lf 96217938911371) (lf 3424613) (lf 846773497304055834) (lf 96217938911371)) (node (lf 26941189316623) (lf 9372026940224896368670) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 9372026978707803340900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 138001058070584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302679) (lf 1035914784774340638) (lf 6789149506826970382372) (lf 1302679)) (node (lf 103915996995733) (lf 1135039055815114796) (lf 103915996995733) (lf 103915996995733)) (node (lf 50033349713947) (lf 747675610113163278) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 127558583386204) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 34636696870935) (lf 927853678659469317) (lf 140750106329144) (lf 34636696870935)) (node (lf 8523341871) (lf 8412634130898297126964) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 124804636835862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3416479) (lf 7231817309306648477710) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3408193) (lf 140747421220884) (lf 1646727)) (node (lf 1384489) (lf 8043591150937750011934) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 9371972922318135263308) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 828753597545512998) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3457387) (lf 936833391063072794) (lf 3288604689)) (node (lf 105015105872015) (lf 918833285130780716) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 137998642208788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314353) (lf 15235252312) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393365) (lf 125353386082348) (lf 846773498109362214) (lf 12416393365)) (node (lf 12819259559) (lf 8043618181331607306286) (lf 12819259559) (lf 12819259559)) (node (lf 69825364451407) (lf 1044913185855660046) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 6493947545257412608012) (lf 1007707) (lf 1007707))) (node (node (lf 105014166282391) (lf 1035947767908483077) (lf 1044939579771912254) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 9298140896832749518900) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 138001327013914) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293453) (lf 1153011674090078222) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 7305766415188206534670) (lf 155659)) (node (lf 10805829785) (lf 1135033558256893957) (lf 1044939574134669374) (lf 10805829785)) (node (lf 15369543875) (lf 8486421110491804434490) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738633) (lf 1022413883174158368) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3457359) (lf 7010555464011580047382) (lf 13624254603)) (node (lf 15637881001) (lf 8855355976573503766558) (lf 15637881001) (lf 15637881001)) (node (lf 59929625468941) (lf 8855473096552094679118) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980517101) (lf 882802290632196144) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570224147) (lf 3539321) (lf 846777895753285664) (lf 5570224147)) (node (lf 132503030849705) (lf 1026932871938015276) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579089) (lf 1022407284762116108) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 1130525565012131902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 918833285130780679) (lf 855787295105073200) (lf 10805797013)) (node (lf 16711622825) (lf 9150566940944269787182) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 1022421578950361108) (lf 140202699612319) (lf 140202699612319)) (node (lf 14093884496544902529086) (lf 1153022669072302092) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3457325) (lf 140747018567694) (lf 106501)) (node (lf 29140078370853) (lf 1144052852273938439) (lf 140751447720016) (lf 29140078370853)) (node (lf 15503794375) (lf 9371927876426256826426) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 124805307924512) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3473755) (lf 140747555438614) (lf 1171471)) (node (lf 837765199679471754) (lf 9371927861033094037534) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 140754334122032) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147957909) (lf 3539327) (lf 882793494069411872) (lf 12147957909)) (node (lf 1532083) (lf 1135026961187029036) (lf 1532083) (lf 1532083)) (node (lf 14899789974) (lf 124803965714444) (lf 14899789974) (lf 14899789974)) (node (lf 16712114405) (lf 1130525566220091472) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1026922976333217797) (lf 8560181059691454447664) (lf 1302559)) (node (lf 9224218816401005428890) (lf 9372062977818008420398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 747680008159674390) (lf 811075) (lf 811075)) (node (lf 141304224751857) (lf 1153002877996924942) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1630343) (lf 3211577) (lf 882808890990297108) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 7527055295275178770462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 8043708269816829296716) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 138001327095844) (lf 909355) (lf 909355))) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 1153018271965249562) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 810743593928343596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 9150666050922397696102) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 140749837197368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 1144001175226662919) (lf 792723700545093668) (lf 3825410071)) (node (lf 103915996881045) (lf 1144052852273938476) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584816600607743361050) (lf 1022418280012775438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466033208) (lf 140753059471464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52231030431771) (lf 1117004865827602437) (lf 7674728341350577111096) (lf 52231030431771)) (node (lf 69823216705567) (lf 9371864822732938641460) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705543946405) (lf 140747555495958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 1153006176531857422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3178821) (lf 7231817313704694988822) (lf 1253521)) (node (lf 7046766631) (lf 9150395795362336374814) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 9371981929517390020684) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 138001327112230) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 3375473) (lf 999883785980575770) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 1035926877187244076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434569) (lf 138001058127928) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014896) (lf 16845865052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50029859659795) (lf 136347495268357) (lf 828753597075750950) (lf 50029859659795)) (node (lf 104465954128038) (lf 9150422825756193669166) (lf 104465954128038) (lf 104465954128038)) (node (lf 1576329145188302878) (lf 675621314609987604) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 2056411) (lf 846764700271378444) (lf 2056411) (lf 2056411))) (node (node (lf 105014032031887) (lf 1144034160575987717) (lf 140750777450566) (lf 105014032031887)) (node (lf 3825606689) (lf 9150611980239078457396) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166999206) (lf 891797395259047962) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244303) (lf 6789194530728616263694) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8191210130727875624974) (lf 548883)) (node (lf 2617548835) (lf 1144040757645852679) (lf 1153030369411907652) (lf 2617548835)) (node (lf 15369609413) (lf 9371864826031473524794) (lf 15369609413) (lf 15369609413)) (node (lf 108807751456828358694338600) (lf 103364831240224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3211601) (lf 855787293360242710) (lf 11476885643)) (node (lf 3020251171) (lf 8043708244528061857822) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 9150666037728258162766) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 1022431476434206768) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 3391869) (lf 855787294031331360) (lf 10403111059)) (node (lf 1080961229026295952) (lf 1135019264605519916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 1022413881831981068) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 107758784053316) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 1080962874132037639) (lf 999902483181191216) (lf 12684845205)) (node (lf 11585104751532957909034) (lf 8855464071760653877294) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248805073) (lf 81370504953876) (lf 17248805073) (lf 17248805073)) (node (lf 141304358887647) (lf 855760901188861964) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3408175) (lf 675621313871790100) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 837756396002181150) (lf 1153043564356943952) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 9298185936127558189114) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 1044923081460310048) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863667727) (lf 3244381) (lf 7010483408616565243930) (lf 43433863667727)) (node (lf 11068532859376786292772) (lf 9298185920734395400222) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784583) (lf 9298276025712291807322) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 1022421581366280248) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 86864371630085) (lf 8560226086891635212320) (lf 1237015)) (node (lf 12550824083) (lf 1117018059967332396) (lf 12550824083) (lf 12550824083)) (node (lf 189124053770264) (lf 666610816820346894) (lf 189124053770264) (lf 189124053770264)) (node (lf 2072821) (lf 15234465880) (lf 2072821) (lf 2072821))) (node (node (lf 52229017165851) (lf 1080966174076698682) (lf 140749300236336) (lf 52229017165851)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 103364160151574) (lf 1859779) (lf 1859779)) (node (lf 1157564759124410608) (lf 7231799294908138962958) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 598021) (lf 3359035) (lf 7674701299961603538964) (lf 598021)) (node (lf 11745435815) (lf 8486285987109820284958) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 8486484170782192386124) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 90166597976100) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3178857) (lf 103364428529690) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 981880382318559276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439694991) (lf 9372063008604333998182) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419363537) (lf 138001461510206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972893717) (lf 102263507337260) (lf 103365099618340) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8412526041208705155118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331803290) (lf 1022421578547707918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141303956185273) (lf 639588119074684940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52231030431759) (lf 1144026463994478597) (lf 999900278654959672) (lf 52231030431759)) (node (lf 17114325179) (lf 8855364995867386429492) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 7231844330904412749838) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646745) (lf 3293509) (lf 6493974572352735019030) (lf 1646745)) (node (lf 3825606697) (lf 7600896314765679738910) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 9372062994310682837068) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1130517866820010022) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 3482023) (lf 1153043560733065242) (lf 11879456909)) (node (lf 1450033) (lf 1144013269854748716) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 16845135960) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818463007429755056) (lf 127558584074344) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10404369013426501148682) (lf 139646903238700) (lf 140750106181670) (lf 10404369013426501148682)) (node (lf 104465551376534) (lf 8855355985369596788782) (lf 104465551376534) (lf 104465551376534)) (node (lf 14967070879) (lf 1022405086275698708) (lf 14967070879) (lf 14967070879)) (node (lf 1711436586065756268) (lf 1153009474932572172) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122608365592719) (lf 1080989262411497477) (lf 12617220184) (lf 122608365592719)) (node (lf 1441185969377509408) (lf 9150620987438333214772) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243941) (lf 124804905238554) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227925) (lf 8191147080333092323342) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 891790797719519246) (lf 1597575)) (node (lf 11476967587) (lf 1144046255673950320) (lf 1153049061109858372) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9150512904345811009594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 882793494539173920) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 855766398747000854) (lf 9887652990688889487364)) (node (lf 3959808043) (lf 9150512888952648220702) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 9372081009808703979598) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 999895880944042032) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 103364831182880) (lf 10182836929063844724740)) (node (lf 1466419) (lf 1080977167783411756) (lf 1466419) (lf 1466419)) (node (lf 1605780) (lf 124807187365900) (lf 1605780) (lf 1605780)) (node (lf 2007157) (lf 108858295648326) (lf 2007157) (lf 2007157))) (node (node (lf 12684894349) (lf 1116991672695062580) (lf 7305766433879904206896) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 8855473078959908634670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17181688016) (lf 1044959918052671508) (lf 17181688016) (lf 17181688016)) (node (lf 1153061709118554302) (lf 891789698207891468) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1105927) (lf 3244337) (lf 846764700808249364) (lf 1105927)) (node (lf 1026913085091496068) (lf 1026907583170314270) (lf 140752387293276) (lf 1026913085091496068)) (node (lf 5436416071) (lf 9298194943326812946490) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 140754333990944) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723245044590043142) (lf 3318163) (lf 8191075029336124031002) (lf 81605370723245044590043142)) (node (lf 11068532859376786243596) (lf 9298194927933650157598) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104501263) (lf 9150621013826612281444) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 1022431476971077688) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252017190694215686) (lf 927828389891653639) (lf 1044923081460252704) (lf 1252017190694215686)) (node (lf 11363716797751741530148) (lf 1117019159478976556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 1022401787338113038) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 127558583386200) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121423) (lf 1116994970222804999) (lf 1153043562209460272) (lf 34636831121423)) (node (lf 4228341807) (lf 9150422829054728552500) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227907) (lf 1153003977508569102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598041) (lf 3506491) (lf 882786896999645204) (lf 598041)) (node (lf 127005338427555) (lf 9371729702649489375262) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1044925280483565604) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 3309929) (lf 8191210137324945391642) (lf 5435957263)) (node (lf 105015240155279) (lf 1116988373152940076) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191291231262545068174) (lf 9372081028500401651824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 114361826566224) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 113254932512773) (lf 1044925280483508260) (lf 10268893333)) (node (lf 12416606359) (lf 9297969756748374245422) (lf 12416606359) (lf 12416606359)) (node (lf 191321265094732) (lf 78071970070542) (lf 191321265094732) (lf 191321265094732)) (node (lf 136905574121656) (lf 1153002877862707212) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 86441664369572064459407374) (lf 1035941173053407310) (lf 936853188714823742) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 8412697181293080428596) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 828747000475746330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 8191075022739054264334) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3260743) (lf 7231844335302459260950) (lf 1006739467)) (node (lf 11879653543) (lf 8855274911780210950174) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1044959919260631078) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 3424627) (lf 846768000148488224) (lf 14027202705)) (node (lf 3288719377) (lf 1026922976333217836) (lf 3288719377) (lf 3288719377)) (node (lf 132505178595533) (lf 1022398488668962828) (lf 132505178595533) (lf 132505178595533)) (node (lf 958515) (lf 17181925564) (lf 958515) (lf 958515))) (node (node (lf 14698111123) (lf 1026916379263352839) (lf 1153043561538371622) (lf 14698111123)) (node (lf 8120639541) (lf 8486430111093989425198) (lf 8120639541) (lf 8120639541)) (node (lf 17114587343) (lf 1022408384810631188) (lf 17114587343) (lf 17114587343)) (node (lf 141304224719037) (lf 846773496364531724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627843072142) (lf 1135032458745249799) (lf 17181409372) (lf 8191210140627843072142)) (node (lf 13624713411) (lf 9298239976024551850036) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1022439171539320858) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211543) (lf 828740402936217614) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 103363623223310) (lf 90119)) (node (lf 10805829785) (lf 1080990361923141637) (lf 936853182272372798) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 7600977394952135344186) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 747685505717813280) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3359055) (lf 8560009908611962896406) (lf 9597722763)) (node (lf 15637749925) (lf 8043699237328807100446) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9150611994532729618510) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 103365905178672) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422724115) (lf 3424633) (lf 792721501521838112) (lf 3422724115)) (node (lf 7583703081) (lf 1144016568389681196) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 720652912837263372) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 124807321157694) (lf 811091) (lf 811091))) (node (node (lf 102815008776331) (lf 1144009971319816197) (lf 8191183127821809025072) (lf 102815008776331)) (node (lf 12416622761) (lf 8412697177994545545262) (lf 12416622761) (lf 12416622761)) (node (lf 14967070879) (lf 103364025933844) (lf 14967070879) (lf 14967070879)) (node (lf 2089087) (lf 7231952416195958210572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3375405) (lf 140747018534926) (lf 1597587)) (node (lf 1351717) (lf 1144050653250650119) (lf 140750776631366) (lf 1351717)) (node (lf 13490512067) (lf 8855419042361449857082) (lf 13490512067) (lf 13490512067)) (node (lf 132506789388489) (lf 87967574720544) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472331) (lf 3359067) (lf 936831192039817238) (lf 13758472331)) (node (lf 11745452171) (lf 8855419026968287068190) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697804) (lf 8855473103149164445786) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735119) (lf 140749300326448) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147925139) (lf 3441023) (lf 8191210140623480274976) (lf 12147925139)) (node (lf 12550840499) (lf 1035947767908483116) (lf 12550840499) (lf 12550840499)) (node (lf 1818822) (lf 1022425976460066828) (lf 1818822) (lf 1818822)) (node (lf 8389566517) (lf 140754334302278) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364831690892) (lf 1144013269854748679) (lf 7674728336952530599984) (lf 103364831690892)) (node (lf 9224227824150620029098) (lf 9298239972726016966702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1022405086409916438) (lf 1859683) (lf 1859683)) (node (lf 141304358969585) (lf 1153049057351761932) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1171591) (lf 3473717) (lf 792714904452071444) (lf 1171591)) (node (lf 56628003282983) (lf 1144001175226777630) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1022418281489170468) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 3457381) (lf 7010555466210603302938) (lf 113811198697611)) (node (lf 34637904994319) (lf 9298275992726942973982) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 9298276031209849946212) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 999900278990553144) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 1116979577059786757) (lf 8560036937906308562980) (lf 1253401)) (node (lf 103916265447589) (lf 1144046255204073516) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961290) (lf 1022408384407977998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 138004279394396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 52228882915351) (lf 1026932871938015237) (lf 855785090444673080) (lf 52228882915351)) (node (lf 8523341855) (lf 8855355988668131672116) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 999881587292880918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3449251) (lf 7674539167076483022862) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 3473729) (lf 1153043560330412052) (lf 1187973)) (node (lf 2751782949) (lf 8412526032412612132894) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 8855473095452583051340) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 1022418281623388198) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3506539) (lf 1153035864151556122) (lf 5436088337)) (node (lf 131404458745999) (lf 927840484519739436) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 137999447515168) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 16845865048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416458905) (lf 126450682658821) (lf 792724800056721446) (lf 12416458905)) (node (lf 12819259543) (lf 8412553062806469427246) (lf 12819259543) (lf 12819259543)) (node (lf 52232909873183) (lf 1044959917650018318) (lf 52232909873183) (lf 52232909873183)) (node (lf 1007675) (lf 693631314603229196) (lf 1007675) (lf 1007675))) (node (node (lf 122606352326807) (lf 1080983764853276677) (lf 140750240579646) (lf 122606352326807)) (node (lf 4228325425) (lf 9371927873127721943092) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 855768598240018458) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 846767998940528654) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 7674701296663068655630) (lf 286731)) (node (lf 1319065) (lf 1135033558256893959) (lf 140750239793214) (lf 1319065)) (node (lf 13758963909) (lf 8855355991966666555450) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738601) (lf 1130500274231050272) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3490127) (lf 792716003963699222) (lf 10403045515)) (node (lf 8560118009301034123428) (lf 9150503881753393463326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 9150621001731984375886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 1022424879364341808) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422773267) (lf 3187075) (lf 828750298272432160) (lf 3422773267)) (node (lf 132503030849681) (lf 1035940071326973996) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948553) (lf 747674510601535500) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 1044959920871243838) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 981883680853491717) (lf 936852088397889584) (lf 10805797005)) (node (lf 16711622809) (lf 9298140893534214635566) (lf 16711622809) (lf 16711622809)) (node (lf 17114587343) (lf 882786897469407252) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902398014) (lf 855787292689154060) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3506477) (lf 1153043559927758862) (lf 172037)) (node (lf 55528357437477) (lf 1144052852877934716) (lf 999913472794525776) (lf 55528357437477)) (node (lf 13893165251) (lf 8486529196882861523002) (lf 13893165251) (lf 13893165251)) (node (lf 136905372803273) (lf 137999447457824) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603766799) (lf 3490139) (lf 8560289131788860375062) (lf 25840603766799)) (node (lf 26941055131661) (lf 8486529181489698734110) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 9150666044325327929434) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734831) (lf 103366441852984) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253525) (lf 112159246352389) (lf 1153029267484344352) (lf 1253525)) (node (lf 1466531) (lf 1144034160575987756) (lf 1466531) (lf 1466531)) (node (lf 14899789974) (lf 1022439170599796748) (lf 14899789974) (lf 14899789974)) (node (lf 2040053) (lf 1044959922079203408) (lf 2040053) (lf 2040053))) (node (node (lf 18144022454295) (lf 1035930177802911802) (lf 1153030368069730352) (lf 18144022454295)) (node (lf 9224227823600260169882) (lf 9372080992216517935150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 1022408384944848918) (lf 811043) (lf 811043)) (node (lf 17249050873) (lf 5903633721598635327502) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 139271) (lf 3277113) (lf 103364025843732) (lf 139271)) (node (lf 10847144904496058220550) (lf 7600842271570151194654) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 8855365009061525962828) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 882795693562429476) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 828747000005984282) (lf 7600842263877932630150)) (node (lf 91277957880799342247591950) (lf 837765192095219756) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 9298240003512342544486) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488242360368) (lf 140752723574840) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 98959536521221) (lf 1153018272636338212) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 6862999539014284247086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 103363623280654) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283625) (lf 5903597691702104670220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 34636696838159) (lf 1117004865827602439) (lf 882806688208945208) (lf 34636696838159)) (node (lf 69823216607263) (lf 8043708256622689763380) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229124) (lf 720660609418657818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384593) (lf 3195205) (lf 7674539171474529533974) (lf 1384593)) (node (lf 3288670245) (lf 9297969747952281223198) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 9150666036628746534988) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 855775195309785126) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 3408241) (lf 1044919782925369370) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 1080962874132037676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 16845865059) (lf 62127843434513) (lf 62127843434513)) (node (lf 8892402629997261095088) (lf 122058407960670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738740763) (lf 136347495268359) (lf 8560118003799113007142) (lf 50031738740763)) (node (lf 104465954128022) (lf 9297996778346138517550) (lf 104465954128022) (lf 104465954128022)) (node (lf 1827035) (lf 1022399588717477908) (lf 1827035) (lf 1827035)) (node (lf 2056379) (lf 7231844329804901122060) (lf 2056379) (lf 2056379))) (node (node (lf 122606218076303) (lf 1144034161046044762) (lf 114361826508880) (lf 122606218076303)) (node (lf 175926021652528) (lf 9298185932829023305780) (lf 175926021652528) (lf 175926021652528)) (node (lf 1044962122311188646) (lf 1022425977399590938) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293455) (lf 846773496498749454) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 8560145012202737745934) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117024657909678192) (lf 8191291225207982391364) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8412643141396086767674) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 124807187529760) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3244369) (lf 103364160094230) (lf 13624369291)) (node (lf 3959791659) (lf 8412643126002923978782) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9298239990318203011150) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 96763667742768) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3416479) (lf 891816091050360864) (lf 12013756563)) (node (lf 131953275027600) (lf 1144026463994478636) (lf 131953275027600) (lf 131953275027600)) (node (lf 6107586579) (lf 828739303894351884) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 999906876060319812) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 1116991671687872517) (lf 1044938479454978096) (lf 12684845197)) (node (lf 11585104751532957909018) (lf 9150611976940543574062) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966988961) (lf 124804502585364) (lf 14966988961) (lf 14966988961)) (node (lf 141304358887615) (lf 882782498953134092) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1220741) (lf 3440943) (lf 675621314140225556) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 918821190502809630) (lf 122052099670104) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 9371972912422530613306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 1044959918857977888) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81604190059559036492267526) (lf 3277149) (lf 7231844337501482516506) (lf 81604190059559036492267526)) (node (lf 90673421184014633310388236) (lf 9371972897029367824414) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 9372063002007264231514) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 882806688678707256) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 783713199668314117) (lf 87967104958496) (lf 10256524826167014998022)) (node (lf 1482805) (lf 1135032458745249836) (lf 1482805) (lf 1482805)) (node (lf 1549304248486395928) (lf 675618016075104270) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549813) (lf 16845078616) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 1080966172666970119) (lf 999895880608481328) (lf 18144022421519)) (node (lf 16980091061) (lf 8412553066105004310580) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 855766399216762902) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 7674521152677973508110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3391803) (lf 855765298966937620) (lf 204817)) (node (lf 127005338443943) (lf 8855220868584682405918) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 9150566957436944203852) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 124805576327204) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3211625) (lf 999902481704796186) (lf 1140973581)) (node (lf 97318524510351) (lf 1026916379263352876) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 9372081023002843512934) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419363505) (lf 107764756799556) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 102258474057735) (lf 140750106165284) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 8486313017503677579310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 137453651968154) (lf 882783598934523918) (lf 137453651968154) (lf 137453651968154)) (node (lf 140754200461544) (lf 1152999579327774732) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 86441664369572614550798358) (lf 1144026464464650316) (lf 1044936275599786040) (lf 86441664369572614550798358)) (node (lf 105015911243935) (lf 9150512901047276126260) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 747682207182929946) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 7674566188674247294990) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646761) (lf 3342661) (lf 6789122477532624715798) (lf 1646761)) (node (lf 7046832169) (lf 8043618172535514284062) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 9372081008709192351820) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 91266109603878) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3539313) (lf 1153049058291286042) (lf 14026940557)) (node (lf 3288719405) (lf 918836583665713196) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226540187664) (lf 639588119544446988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 138004280082536) (lf 974965) (lf 974965))) (node (node (lf 12550660251) (lf 139646432804871) (lf 855775194840023078) (lf 12550660251)) (node (lf 1515577) (lf 9150503890549486485550) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 738671709393289236) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756252) (lf 7231862344203410636812) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 7010483411371519295630) (lf 1117018059967332357) (lf 17181409368) (lf 7010483411371519295630)) (node (lf 175925618933792) (lf 9298194940028278063156) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500755045) (lf 84669039869978) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277077) (lf 8560081961807954444302) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1153030365788028942) (lf 1204363)) (node (lf 12013838499) (lf 1144046255808168048) (lf 936857580050448454) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 9298086856935755857978) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404841) (lf 891800693793931296) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 3227993) (lf 8191210135125922136086) (lf 9887797105876965343236)) (node (lf 3959775267) (lf 9298086841542593069086) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 8486529214475047567450) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 1022439173015715888) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243006692703223812) (lf 3539325) (lf 999902482107449376) (lf 1243006692703223812)) (node (lf 3959857203) (lf 1117005965339246636) (lf 3959857203) (lf 3959857203)) (node (lf 1998996) (lf 138001326899212) (lf 1998996) (lf 1998996)) (node (lf 8389599349) (lf 124807858028614) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684796045) (lf 1135006070465789957) (lf 855780692398161968) (lf 12684796045)) (node (lf 105016045559979) (lf 9150620984139798331438) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899871904) (lf 140747421278228) (lf 14899871904) (lf 14899871904)) (node (lf 1153061709118423230) (lf 8191291194421656813580) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 122887) (lf 3309873) (lf 720657310145576980) (lf 122887)) (node (lf 8412526037914533249156) (lf 1035914782559272990) (lf 140753058463836) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9371981919621785370682) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022408385884373028) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 8560009910810986151962) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 9371981904228622581790) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 9298194966416557129828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 101161714253880) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253527) (lf 1026907583170199557) (lf 140748226527264) (lf 1253527)) (node (lf 11363716797751741530132) (lf 1135033558256893996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52233044189259) (lf 720654012348891150) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147495) (lf 17180680280) (lf 8121147495) (lf 8121147495))) (node (node (lf 52229017165839) (lf 1135009369000722437) (lf 1153049059767681072) (lf 52229017165839)) (node (lf 4228341791) (lf 9297996781644673400884) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 1022431474689376278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260675) (lf 5903651735997144842254) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1153029266679037972) (lf 79791760605869320014184452)) (node (lf 15503515811) (lf 6862999530218191224862) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 8855464088253328293964) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 3342697) (lf 882790195534528538) (lf 2214731789)) (node (lf 131403519221903) (lf 1135002771930857516) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 9372081032898448162936) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419347121) (lf 124808529936464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 119852807585797) (lf 140748494962724) (lf 10805780631)) (node (lf 12819308711) (lf 9371756733043346669614) (lf 12819308711) (lf 12819308711)) (node (lf 191323345494106) (lf 124804099932174) (lf 191323345494106) (lf 191323345494106)) (node (lf 140754200363192) (lf 7231799293808627335180) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88521357615255) (lf 1117005965339246597) (lf 104466221826110) (lf 88521357615255)) (node (lf 17114325167) (lf 8486484157588052852788) (lf 17114325167) (lf 17114325167)) (node (lf 108202919607636519910162470) (lf 1022418280818081818) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3195149) (lf 1153009475066789902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812045835) (lf 3342663) (lf 7674566193072293806102) (lf 1812045835)) (node (lf 12416524455) (lf 9150422816960100646942) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 9298140911126400680014) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 828759095103651888) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 6789194540624220913696) (lf 7674638256168252850316)) (node (lf 7583703087) (lf 1035930175722176556) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 675616916563476492) (lf 14027448521) (lf 14027448521)) (node (lf 1007735) (lf 882809987213590590) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 1035923578652311557) (lf 846777896827027504) (lf 12550627467)) (node (lf 66524279119913) (lf 8855364992568851546158) (lf 66524279119913) (lf 66524279119913)) (node (lf 14966972575) (lf 792714904921833492) (lf 14966972575) (lf 14966972575)) (node (lf 141304224653501) (lf 7231916387398939181068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 1144039658134208517) (lf 140752388063326) (lf 1318945)) (node (lf 13624729795) (lf 9372026952319524274228) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1044919782925426714) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227927) (lf 8191183109130111352846) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p39143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d453685930f4a1e7a2f4c1fd04f60a0480b8bed0d0616a413e8697048a17a460186bb0d5e1af435a8bd717f62d6c5fa829305f2088c75285dd119a233c46887cf0f8a1f1c47688e3106e1b2c32a84b3059d17a697385e917f61d8c0fe827b0502405c5f686830d2e0c0c96d878d124224a43e787c911da20e436485e50bea2d6c12b8bf4a5b70f1496d52e783fa1a5c12292d725b709545ad52d78ec64bca2f4c6b117ae1abc2f48c02a4b3242446845e58d2e0914578820d85260be416641fd848a179410d92db17c607f45ad825d0d7e1acc35e8bd718061594106484f909e1772111c5f30bea405c5f6420d97f62fd43a085ab0d2e1e2c49387c711a217742fa8bed0e724b5a0fed2db17c61d942f2821b0d2e091497b8c030d761abc35a8bd717f62fd423181fd05fe088c97385ab041a1e5e92c865484471abc5fd86b50cf219dc6008bed0e664b5a106c835059e02d42c98a6c83fb1794010822325b62f8c15f92f718061aec4ce820d17ae07f453680d3016a0f0c80a8797205d07f64ce81fc841b2f5c4ce85630ace29b40fec14507c20dbc1c8806d041a033c0fe52f7a5b62f8c3b285e5048a4ba497b85630aca2f5c35b86b117ea2fec17f83c50b561a5c332878d1242249c49487cf0f8e1f2447688d11072178416682d30832191c05684dd09ce1b3297bc5e525ee4ba63a092e8a5ef4b6c5f18af1048a1d9434b92f385260f1497952f590f20b32979c79325e324a43e4883905ee0b32977c3d3074d4b6e2f292db25d3097c5fa52db8cca198c96d874118064b7e2c28550a5b74b7c96d52e18cca198c2a852d78cc2195c96b52db8bae179410d86610cae4b8496d8bed25d218ec22b87390ba94b6e96d8c0125c22fec2d58697048a17d439285dd119a1f3c48992ed8cf24bae3b08774a5d3179410d86610cae4b9639c85d0a5c34b6c60087610b5617941118697048a1acc35786b116b6300c5eb92e10f26249c49487c70f92234441c85e108324b9280bc6610cae405a96dc5e504464b6a972d2e514da02d416a92e785262bc2972c58725c7051429752e18cce198c1dd83cf079629b45de8189075d4b7e332866325bb158c2a852db8cc6198439a871a8f171d8c3c552d78ba249942ea47b989ce1b1a2f2d2d706d21ee42f286b917ea1af460187410ec616ac3598bfb0d2e198c33082450e361e2c49387c711a217742fa873917d9213e3b1884ea5af1ee42f286bd18061ae45fa824525ad4b6639a8780a5af1d043b185ab0d2e1e2c49387c711a2178420c852aa02f1ccc2e8484f91a21f1c493878a8f73179435e8c030d7e2f5c2f4c6650cc6158c2b2855117c517964ce82630bd217943dc85630a5d1ee635a8c030ec61adc5eb86ad17f617a45ad8697048a1ee480b8a6d016a0f3c42792d58d2e0bfc16950178cce198c80b83cb177a4b4e196900ea02f1a5c80b5205a55a235280bc76305fe1e4449089290f9e1f24476883905a60b3432386cd096e15ec90247b98ec61a5c12283bb202e29b442787b8a02f0eec3b18697016a0bfc42782d28f730eec1e990168bcb1ad460186b70d5a2fec2f485e50bae09141b1836b06d21ee280bcbbd20230a7417f82cca01f05dc1d7500d914e402e49189129ff723d441c4879907223d449447b98ec62f5c5ad86970cce198c4ce89991336265c09f814514da02d41e7856b0f72034c04783af177a0a7416a884f90721f063e489290f211ee68068ffb202e110413c901102b60e14425884f0f721f0443c87d7083e017c1fc80d509de402c03c8455201d4b462f984030b76174c5f652cf80be213c966c8eb0fad4b2e1fd8436a59300ec046849901550d6601c827b043608fa1a7c34f0e260d62963c7f302eb2444405417382ea00340b952c5864e0e9a961c451099e144a7ecc15702b63f6289cc5990b2e1bc289ad1352272112c8985135889a112489a52c1806e059403c52bf843608f295ec73b06a50ab611082aca577113c22884a2a573012c13f8078a56f11b433952b5809a114c03c52b38b661dac38d52b1831a06441ab52af88b21d54371863a9027244440952ad921e21e2955c50700f14aa610585810b414a9e1e480b503b14a96385854ca547116403c52a1a53e1dec47cc9130f9e215447c83950ca21c3294fc6410c8e1c341ca88fd1212216294ec92310a94a6e3e28924a4d716a4394868324d54a660a28528a52f16c42e7529587520eac389865f0f094a4e17a82b8a5231db4947c46d0aad4a3609981a4a5171d8c35384630f161c0c2a35289925a0fcc434c7cd10d14a1e0b7839ca50b1de43238394a5071db42c184730aa14a062d884150ba949fe393927d8d0e1dd293dc76f24f30cb41d352778ec649da938c76324e21f3c489926910ae1f1449292778f1e1e4437b863f0ee949a61cb86fd24d149d64929273922e215a938c76310aa24841cb87050f1d49be18f8394a4db16a4935c2330b8949a61cc86470ee9499e3438b3aa4cb115c31d5263865a0eb2930c4730ab1497e3b186a905261e3492ec65524b7249492cc91711c5495e38f86850ee94956391837d0e99494e3b2816f0731494617b86a9078a0fbc3c6924f90c649364918920a4971a1c3bc524982660d4a923c7350f0949163e5892aa48716cc35c82610be149060368073063518d614e829715b918ce31980770c69) (ReplayFast.packedGroup 6 0xc5e0c4866726790c4e18b806f062506262b1876f201e2f8c0c48665267f060c2ac41898312300c99ec56326731dbc99c533b8bda2fd2807d00f14da062460185630ede159c5eb86bb26730f543d0500f865a0624601876f07b6403a996c14506e906260c4876f065a0ebc9968a6d0ad24cde0c18be2a65b1dbc969818983124cb299ac47508e200aa0c4d33517ae15942b58be3031229b299ac17714da15a49418be2a6671d8c3b993319d4a4cbe3b187410d421e322f0c5ab0bc14cb63b792fb24c3158c2b5856917ae49845f1532b8b661adc21a85f0a02f405c2ad8bc904164ca627d859ea02f405c3bc53279d4a1de2992c3df0f394c4e140827b0ba14c262d985b704c54bc692e878aa5d31c1c32a52e78f9e238432a48d18caa244c49188e08f8f2f8c3e38af104422fec3b781fd25d22344600868d0ce61c4497352e98aca1a9c97448af8f9622ba974c291054a2d6c1229301078a4bc296bc3b5180123461108bfb0ede07f44ce8999263e4c245e4868f0ce64c3428480a7094d1f1e5f185650d4e1d8c122865d0cd24c4c10d92e90f16248449387cf0f8e244c468932318022bc496b868716b61dd412e86f90f9a2fd42f985dca4fb1dbc1d6816b0a9e1bec93e8af0a6471cd4973c76f25cd4c4e32e876f26262f2498f8c0126431cd4973531f8d0a156c98153138ce226744cc84af26130cd4982c76f02f604a41d7836b02314c0e2b28763059e1dcc48987cf114e248494542cf8aca118c35387630dee1bec3c582cf0a8d4bfe48b88a884432664110821b04f608ea94dc47908ee00aa257c46f08d600aa167d29b115108861228221059e0a4433882a515e22d6c34d8763095e2f2498283c50f2221e410644af85f219f434d87630ede13a422f86cd11da1f3c41988e11242083432a83cf0e0229b4257878a859f0b3c57845a7866a00aa167c2210d361d8c3b781fd048a26744cc930317924c149848be32626169c339846f08d60b3c3c5879125d21d041dd802b17ea0cd413083af16b606141e78a6c859f0914110930317924c142d3930917c64c4c231867d0d361d8c49287c511c64c7c32a92ff05261d04167531f92421f3c476867d0b524c7a97fc9210f9e23b4110930317924c245f193130ede07f412293050b4e19cc235846f08c619f434d92ff263f2fb439c85d10be64c6a97fc69b124a1f14471867d0ec619541498b5b124e1f1c46889210f9e244c3b78245133a26644278bf504ba00ac19a817b075a0ed497f8c00a63b19f449087cf11da4c6e18186c8909f17d42ee45a78d36169c2d885b317da2fd43a085f5109d4c5692c8926a6272f24982867d0d361d8c3b7931526264c663c883bb262f0cb41d75313a626248298acbc908c64c1433e869b0ec605ac98893138f9e244c98553118ec6229c490854f261f1c0c3c5530983064c22986c5b50b6e00aa985c6950d26300497f8beca6134c0c5e4846d260f1dbc2ab53058ede15942b58be314da11b425753038cfa1a6c3b784e906061b3447687cf12424c042b185650ad62f8c53681890aa54c063b1878b0f221d041e282cf859e2fd297cc91b110723d4441422197ae08845fa92f9059d4bfe3928774a5f32f5c1108bf50b661a6c0fe824505fe0f1421a85eb0be64be297ec915122e23ba97dc3d314d94be697a8af0a5ef493447652f58cfa08343648833124623b2979c4610ec64b42973c3b50f094b6e36492d586062bc2968c9250f8a22a449087cf1226156c3b986fb0a8d0b3e1308b5a84431a6c12285ab0e820b3c1dd919b124e1f1c46885dd044217d42d88beca3371a6c111c7630f190886167822114da1d042d5869b048a17742f085f30bea10645f692d503fa2bc433e83bb0d361d8c122919b0f1a248449487cf0f9223b441c822316b60b9496852d58cba4b92968c76f0ce6137c33a8af109ce468e18186cc859f0cb41108a6d0e8216ac34d87630ede09148cd83af078e1e3449089270f9e1f1c48988d10bba17cc2fa8bed0b62468c1678c00a34716c433c87790eea1f34349919d83062f242ad8be2a3371a6c3b18291054a2bc45ad82f9079e4bd43c642218442452e196876f07a60a9480745e98b620b3e39986910ba108864ce85d7059e0f4c196876f04c6088480742cf84fe0f4c3ca422383fa0914578829305f21b3416784e7015a137a0fec1fd0bd2300c96d8222895f158c2b28be303121562111c223180212bc80bc68715e13a968058920895f195c33081fd050209ec1118c010f9a17a460184af0ec21a5c3c68857924220ee3e789130ee920de3588bd68f9b1c7439285d117d917a61118c0103fa09ec140827f04fa01dc12286bd16b617a41dd83bd07862ef45368795865a1bfe0a2836e8bd31abc5fd86790d6a2fd435e8b5b0d762f5c3b086970cc2195c4ce82ff0bd22ef41ea91a3229646942fa92d10f2a2fb48cd91a10ba24b2c38e919d0eea12f448f92d50d971f3441d45e98ec20a741668833106a1f3c3e2891310ae1dd437e83948447088c57845e58d7e2f5a111c1fd0bd2088c60184af8e8209645fa42238bd21bfc0fe827b0502405c5f686830b521a5c12286bb0d5e1af435a8bd717f62d6c5fa829305f2088c2f28833106a20dc3e787c50f8e23b447188d10d96195425785de8bcb1abc5fd86bd16b61aec5eb86970cc609142f282cf0776)) (q (ReplayFast.packedGroup 6 0x4a6e3b790f5075a155c199833525354c661da9318a64f1a4c20a85cf094617cc27384fd0d8e2fea98cc76f0d2a491a400c90f10014bbe102843f101e4b4e966805ea1eb1dbc33885569e9715ec2a147cb8ec64c022a1c7cb0cce199432b933d180246dc5f181d90186267491e855b17924b4c2a18c030d7a1aec9778b5b17ae29b499380b5014e40bc253850b01a1150e96991b717c6030c3e586970cce1d943b79319124a1f1447189210f9e244c8db8be30186076491e92d321ea150c99e8c010ab62f247a587cb0d2e199433086570eca2bc434387750caa1c74392829317da2d6c20a86b30d72128c2ea85cf0a0e0a1c31d52d3818607643e5817702fe29b49938c0325a60e841e39210a64f29b44ce86bd0d762d6c5eb80d3016a40ba969c0c303b247fa3e5c7cb07a2030c0ec87cb054a1dbc908932725a629b23e5d36d18062d6c3e5936ea6e7238c48b8888a6df076406183c524211f2e1e9936d18062d6c354933d180246dc5f1876503b2030c53693010f8e24a44958bc90f921f2c446880726de4dc609a8528a6df48f41dd936e90a322f4428536f8b42167429381ff09ce13ec20c81d717ae150c25f536d83b21dbc3cd536b8bce18e29adc7cf104d4d4e34786eaa6871a6c3c5533d876a4cf29a0c8e50ca94cfe357879aa67b07649a9533b8d660baa993c3c70786300c9a18b5aa36f1dbc0c1855283b307645f1818303b246dc5f153238f8a2452968c4e90d9946de3b785528f9b142425347c78eca118434292d083b31f34601876515e246dc5e481d9264630042ad931f17ae4b543508bf5044310d429341d995e246dc5e486890eca07640b587cd18064c3c32b93270f621a445fd8bed0d360884181930112421f3c47687c70d914c9e32e865715e246dc5e4868908c21f3460187650186300498f92d117ae1ed498085030d42136c21a8bf4a36f1d940ec816b0f9a300c578930f236e1a5434787b4a61f030c3b785b10b6619ac38c8bed17ea0eb434187410d420ed43c58c0112421c9441d51b795e21f3460181d902d61d9496b930f236e300496ac687264e4c028dbc0c30ede1ec41da8bfb0f0a4b5438991b7075a0a94189530f8f9a300c96b81d902d61d943b78543261e1ec41da8bfb0f0a4c0433e87130e6624941d68bed0f8a0a442d488e30ca94c3e60086870f9a300c96b8765133a26643da8509260224843e789131d3e1dd417a93210e4a2d6c5f686b3082a1bbc25586290c4e02a403c820f0b3d4b5e3b786970d4e1aa45eb8b5b08d2432e15286729d3f1a1c41389130eea1c743928bed082a12ac2ea809b044e0af23e6c1d90eca030c3d587a517f6300499e867926c62d6c17f90cb0ab6150c5e48af106260a4c74f8e9d0caa23843e7882711da244c15a86c926161dd411385f30f99432e3d58bfb26c62d6c17f80c3062646da0ecd33b03b2300c3d58bfb01864b54865935b267d07660ec8787261d07660ec81ff25ae2fec3d88c010ab64d029b4c0c909c14d9e20a84a2a5af1e1c99d86c125ae4d863b887b4831305dc0c4533b83b207fc3b2876f2676300c9b08c010f62491c5fd86750d362bc4980830312421f3c47686cd26cb139c2cf536183b24cec98781ff0ee2156c3da9341979214242cf41d9818607643d58bfb26824b5499d90cb94da1dbc9b080c316b60c4c1e191a10742432a9adc2a507460c4c865533b8f562fec96a80c326c60c4c8ca4dfd8e26147a0eccc0303b230043d88bfb25aa1d9434d930112421f3c4768221076a07f432b86590cea1a443648bed0f8f17cc2fa933a83fb1dbc92341d9980607f43b280c3133a26643b8855b0f6a2f249a08a6d078e37f40bf817b261a0764944935a83b30f1c34787650a7a030c3b782f526422d6c15286b30ce611a45eb934d0f8e24ac17687cb015a07626fec0c3268229b41e390dd1bfa4c849a74dfd818637f49a08a6d078e1d9486586e50dae4a243c8932f0d522fd45ad82610bd94d060bb820b21794c8617b8af083b3201c0ec41fd81864c8460093410f8a2194987936316b60f543d58bfb05fe1dbc19687a103fa0db41bb83f6a6c71dbc9b0c3d926854d7e49188a6a67b1dbc34b869f16b60f643d0530f81864c8460093450eca300c2a488a70f9e244c980863f0ef14c060619301267915263b2854b0a92192c98753418eca22a448a9340a6431d94061876f0f4a1ec46018bfb0d36088499e89250f8a22a42a5846117921a54990533d81861e441dd83c7267a29b29aec7630f214d6e9a6932f0f221aa45eb935997ea2d6c9abc43524854d561da93538ede4d4639a8782a69f0f445ad534d8d4e1e4294ac76f25294d2e3b0868705ee1de49a4c3f3268f245448b8864a68b1d8449089250f9e1f1448988a926814d0e35e87a0a683152c2a486450df61dca99fc17725dd4c5e0bb92fb87a61dbc98b52ef8ede0f6c98b50178e6a147a18bc76f065a4bba0c4c76f065a0f4c1d440c3831219c42b1876f01864cfc5f140c383122bc41528b5b05ee0c5c60183c50ce2199c32f85630aca15a45eb8a6d25f6030c80b8bfb04424cf6196932ca02f0c5c601856914da15945eb818915e20a945ad82f7078a1aa43b186710cce0a442b185030f62138460080ad05a2405c80588328187469418985030dd6138414580c306214bee18b8c030ad24bea807c28b0621) (q (ReplayFast.packedGroup 6 0x169e42a829703b2196c32b85a714da494c96b83bb0f3a300a2d3c789180616042d34789852e1d9c32f879107760f2c5ad87890d4e1f240648bd68f1323841dd8921119a19d432f86570f822f24349868f17da2fec2d4865508c62f5c06492a505e61e241228261109e2fd23e0c6750cbe195c230931f0caa2f5c2d580c90f811e4614b8921265e4a3c5fa86a90d4e2d6c9ab8bd683b319d40ec8c030ec6030c5de8e9f17c61e445fd868f0d1a1a2c5e48af118022fb423082970ab64c7c2d487c517ae246c47a88e50caa1aa43509358a5af0f34929479183b2300c3b186750f222484491891325b61e44490892312264b5c5f685a9125223d447281d918061a6c74f8be301862ef43b1867508c2195414b8af0a5af3a7c5f181d91806030c5de86930d222f24600855b0f891e460ec8c030f22158c74f8be30aca2f5c2b48a6d25ae4cbc5fa843525c54b5e06183c117791e460ec8c030d36030c5de876325ae0f043c852d783b2300c3b186751242248c48992d725b74c2c5e452d7925223d447281d918061a6c74f8be301862ef43b1867508c24bcc600869117da2bc42d482970ca94a960618bbd0ec61e448ce83cb26b14a3e490885524fb1d8c3c6870507293a7e32e865b0ade15420ecc1d917c615cc0ec891597c6229e32e865b0aa1221e94e891290af16342d347cf8d920bd417545558cba196c0bc85548b4f196c32b87ce83b307645de865b0cae169c3d28c010f8a244c4918855114e1f2c53685810f9f0f843d047cb8ece0efc0b78583072e194c95247c58ece19d43bc45a783b22ef43b386750cb6195c3d587a517f630042ad8bc926162bc41dc891b12260c0c14b88f5124620b442a82b90136160c536820b0b02069c0b5839907761e822c1c3bf24a507662bc81d88a93030c60187a526a907f649188868187030c5eb86a70a9222a43e289250f95030e2a488a90f8a249445387cf1226245460081fd16b60a943b180c3260249dc1dd83c714da03243e44549922a30043b185430186215c5e485490f96192c3538bd70b4e160c5f185470e061e3c1e3859114d9160e2a487cb0d4e2f5c2c185428b4f156c2b88be28a93215c5e485490b4e197448a8c0101861dbc3e3855717c5152648a8c01018605ac74f8548a33b1d04350878a9d3f2454600919d10af169c33a87630d1e2fec34d930b1d4a4c022f2c0ef0199169e48a8c0103fa2d6c152876f10ae3a7c2d385b10b661c645f68bf5075e1c9433f83bb2665169e3b188571d3e49f45f180c30ede07f45ad82a50bca151c38186fb122a30044ce89990eee244c3e7892125161f2c3c78bd70d2e0eec33983af08e211d419985a6a4fb245460081fd16b60a943b1876f24fa1f2c49087cf12264a3a96ac6690aad49f634b86a70ce611cc5eb4e9f9d3e2f8c2b785429d3f245460081fd16b60a943b1876f133a26642ad8bc915e21a1c98792d7260224843e788ed12261dd438e872517da10542ea85cf0be60a1c11d80210666086c1d783d725b62fec35985090ce63a7c255846905ea02a406682ec90af245460081fd16b60a943b180c30ede26744cc816b10ae060c5f1855b179205ec0bf8af1261a1a1c2f292d70a9e4c4437d883a90af05ac3b1854310ae15bc5f14549a66e4d142a452798e260ccc28d84090055179622e84630bca19ca48ac3b503fa2d6c152876f122a49e27a5c5f50d9124560fe934e91c74904414c28907211f2634b86a10f830bcc1308bf48ee714941ba41fd8ec6030c35483c50f9207f435487631052238c48a83b518022bc4149868705ee4b5415c877501361be4392865517da11742418bc92616105425441fd8ee64cdc35487630ede07f460087c10f8a238c9b747c1878a1aa43b180c30f8120de27e84de83fb07f43b9816b078a1aa4061883690af150c061854b08c620e62bb8bd6906f1d8c9a2879083fb0f143548763018607f433a88371802156c5e4869317da1c9442b8790906f07f41e286a90ec6030c9b688e30f931f143e0c9250f2107f63b781fd248e30020fec0c3078a3d2c53687730ab62f243e08999133a05ec0bf930d03fa05ac35487630ede1e44490892512521f3c3e287c9104e23b448988a911c620e493e8bfb15e20a4c34392e508ba118c41b8672a5cb4ba42a7527d8ab62f24061899d13324b94253845d095e0ccc93e52e58cf21dbc04d8af105260be436482d1056e17cc05a822717ae4b942348bed0ce617d435b8bf48f831aa43b193750f8222320fec773133a266432f867105520aac0fe8c010ab62f240bd802b081212a4931c1930a3907f632f81fc8ee71dbc3b98c01248e1dbc32f92628ee71dcc99e8be31e9629b41e286a90ec6030c2ad8bc90f22248449487cf0f92218c4469375264216940ff8af126ef0bdc1f9532181861aa47a58a6d267a2f8c3b9855b17920f143b1879112521f24446937512421f3c3b887870a8626744cc87b50b321a3c0d381a52642029c0948af1261a3a7a9bac4e709f62f5c23180b509854c9e22b80788ee74cf45f183c50d521d8c061879112421f3c476891326ea30043e38bc915e21d8c987868726061dcc5eb871d0e4a11a49938beca6eb030c1e286a90ec61e4449287c511c64cf45f1876f26df491c9b6c6750d2a1a445e48af117da118414985a90ca94a3e3bc8685251e2f2299ec99d1332) (ReplayFast.packedGroup 6 0x151a2a6c7650a9916fe2d485be8b8716a42e145c18b5217022e2c5a90b890ffe02683fea773011c9dc45e5808e17929c1c5b327054eae27e93aaa73b1a3c9ce48e18ed2238299fc76b267d4d463b49350a62716c498952cb809a4b2a962c76f25894afe13d92bea55f0a3495742638096098a21bc04d086d1e7e3b5879e8f3b1dac3ce479b8ed61e6a3d0c76b0f4108f601c823c875f1dbc1d745598eda15622abc76d0aad15463b685508f071da43c142258b6e0892200c5b50801033e02380ce81a7011c06945f18b6617c2068c04701a1032e02380ca819b011c06640ab806a02aa2e8c5b10ba117be2d985ee8bdb16cc2f645eb8b6617aa11dc0390475090e01c8242847f00e411f42418072090220bc03b082d0e9e3b783a687531dbc1d443ab8ede0eaa1d6c76f075949fe3b0927e8ba716c42e945d58b6217523c2c7690f091e063b487808997011c26552998ec24a622e7c68b0b9d4b563b692d4a613012c98447b78f6e005a9e6c0e9087a4d3a9e5c0cb01224f260498672823b017c08e87f30fa543de81881b121ed4f1e9e382ff06062b7a9e3cba705ee2d129e2c71b02324f029e1c66b0e354f06335866901324c329dfd123238a0fb48cc53bd8356069404480aaa48b1a842ee488f8ec61a9c2618793248a223a265c0f109964ee21ffc4c707fe10da9ddc7110ead4ee604980cca76f0a941e882ee8c3716cc130861aa76b1cb43128756a7671a0c11982b4a7630cb41e9932ca5331d943b18cb8a43b15ec94c50b7871e42da8bcd17924394ebe397875aa75b44b42dd90faa7571ac423484e0a7531cbc38d50b7871a01e283ec631071a1d627eacfd520fa070c85b535ba176420c0e18fda90771d8441d47758ec21dd242ad35b10a94e9e392867f25d54e962ad8e58a7470f1c99853a1908e20b647a882ca73f00dc01d851ca73b00d401d85090955362601b80391b12392c19c8eb0a70b493c1f847778ec21dda937c29d24dd186e30d9382a51f1ac428186f0a0170f549c247758eea402c947488d91ea223241dc83b10a94e6e48f886907dd4cc63b093310ee945e68bc85d924294e561199394a7330c7c19e5397867a231e46388f5108d4e5639485a90d060bdc14985bf056a4e4e462890910554dee17b937aa7233fec42d4833924620ca9c7c2331c954e361338e7c8fbf1f7c02f538b85ae0b741d7538980be1f7c05153878d660a941e882f2a70b1abc3ce53838d5a17b29c0c593267d4dfe94e8862a6fb1ac428186eaa6f70a4c16645cf8b62173a9bcc32d06d9173e39686250b9d4dd6033806b06214dce47a88c6a6df00ec29047e9807e243c3f480b8a6db1dac3b782dd07c94d6635085da8fab24043ea805ea69f13dc490c92100bd4d16462890912314cf63f4890f266f2024102489f9202227c29d532182c201e2988c2d904c54c3e1c78078a617226c3fdc90f0ff54a960b392a491f7245c47d870c8faf1f5c02f52d9840a4b643ff53018092013429552f3913a1fce48887f28fbf4b343e94139820604e20bac1750fbd4ba62888078a5cb0124025837491fb242447e870c9087245c42152df9202227a96ec90f0fd14b6e44f92d99202203296bc895259b24443ef52a581f201e2930c0fb00f1238677e88e10e1e1d6a92dc70f0a3d1f5e3eb811f11d61fda923c53b2437017c96688a0a2c3017c27c892192421f5274fc44902b214ec27c8999913e24864808896922b011c179481592022052472ca01140a01e2470c76f07160ee2469d24f07dd215e14b8398909f1acc17748398ed2491a2c4c3990b12153a2a9c76d0aa51f261fd851a8f8b06448924791866a0ccc257458990be21ac4584587852e0a7c11a45438ed24b62061c0c3180615e42a141d98b0e2ef40618c0303b2196c32b83d50f39161e2c38c010d2a2f243c88be30b12117c5eb85710f9116263c88be30cba196c96e858718021a345fd869117da1a545e4858917ae13a434e86750b522bc414b87670caa238449188ed0d8e17d45fa85f30cb2195c3e284190bd516263c88be30b0e300457882970d222fb42d4868d17f61d9c33a87c90ac61624601869b0caa496c95247c9922a1e463c888390f22158c2c38c010d2a2f242308af1052e1a445f685a90d1a2fec3b386750cb2195c34e84e90f8a195420c88e1124623b436385f30bea17ac5fa47c58d3a13a432a9373097d1f0645f888e8f23161c600868d17f61a445f687910bea2fd42f9869503b2196c32c865713321e6c60185ed0bd60d6421a8433085a2f5c20b8565243616ec8b047918b0e300434a8bc908c22bc414b869117da16a43468bfb0ece076433a865d0cb6195c3cd8c030d36195447088e5124623d447689290d8e1b2427384e905f22f5c5ad92a509c215a40648a6c8f1b21ac42f45878b0e2bc22d3c8f511a5161e3b386750cba196c2c389231226169c60187c526162f242ad92df17c5169e2d383cd14da161c49189130ece19d43e2930b1792156c5f185750aa9169e2c3892312260a5c3b386750eea1bdc37e8725072a2fb442f868b10d62fec496869b0f19161e14b87670cb620cc42a89210b4e2f8c3c88c030b0e29b41e68399072a05ac38292610f1d161e2d38be30b0e169c2aa8be28f231e4442b8a6c8f230a5c0ec865b0cae1e743cd83bb07be16245ad8bd70d5602d43c4c2f705a1)))) (q (q (ReplayFast.packedGroup 6 0x4b343f554df80fa02eaa6ec0b929ba1faa401c10b02e204dc3ff8802a9bb4b3404f54db810e03ac066527da49a4a7493e54d990ca218c939924d24f9535e38c8370a9ab1d9ca6988df10b624a493e54d38e021c24a68c223299f49d41ca54cd8e7604cc1a9835729970a1411e532780764c9aa64c0870155531e462874aa98b18fc11154c3a68a16f2a60c705072952fe0858136a97b05941a48390a977021405c54b988923cba27ac26709e952de10a824ea96b3c7c73c85d91e794db607782dd26da492aa59c8190fa552c61448310a95f1d04997931511e552b608c802aa9570a7416854a9918a249aa53c2150469529616e80ef062151f63b7947ca9270cb4a4954a381da0342a50c1210fe61ff2a4fc32d06dd52761bb83f0a9370a94a32549984e64b4aa4bc71f0eed52563f187f6a9270f44a48c2a5075d523e39e878ea91b228429b548b84c20dd2a44c6850ef14d2e1e1934aa90f0f0ca42c29328a14f9e1c593e6a90724ac48e935d0f1e18fc37b877aa9030a742c1547f8cce0ebaa3ec32d0e3551ae398946aa8f71cec38d5475916222bc3c6892b28e951e635b84350bd551de11987290b7d51d61e6935d0f1e1934382839ca8e70f3ca3754718e0a1e4aa37c6a926b94f9e19293e692031af4480546d87920a74488546b87161d6aa34c2330679515e3429456a8cf19fc3438b32a8cb0ec496243a987620ea2a31c4630d561312a30d3350ce519563658654a8bf1dec752878ea8bb4f0c1d6542989f611a435b9428a8b71c9c343877aa8b31aa45ce54578d0e2c421d4c327075149e63559278a8ab0aac1d554538be617b2a28c0b50d560b42a27c7d50fd9513623180b50d56130aa25c5f30ba1512639d94478266147aa22c739089e105aa21c51f0a3a1ce420b54418ca6153aa1fc4090a3550f609981aaa8770c9c1a954398ad60f1c9a6543787661e1294dc183253550d635f8672a867231442c4921864e1c6a27ac92109e950c61be833ea85f22bc495878ea85b19fc392877aa52b0ed494a542b8122034aa14c43509b54a9630c92a4a84f1ad43cd54258d0e4baaa11c18d0a3d50861e3878ea83f4dcc2de541d9d4a4baaa0dc6b90bd5506610f823aa82f0c7ca0ad2eb110e0e5aa09c2110b49504615380c105dd503e20b851aa81b101443b805ea817233448144118d26104494b540986ee0d42a03c08f019550169918904a8071cac9e55401851a18da9ffc7210bee1d2a9fec28d0c754fee1d883aca7f31cbc3ab53f7854a0e9a9f7d3ef0a95217e1e6885f279d4fd618f8396a7e7023c06952a58d264a929f8c86f08094fbe806877aa7db11cc2a853eb882a146a9f4c02301954f9e3988352a7cb04ec3fd87bea7c7105439c851aa7c313ec23493678d264d9a9efc08f0bc94f7604780cca7b713ec23484daa7b311b42a853d78d7a1e6a9eac6850ef54bd634992f4a7a71a542a153d18d22150a9e6c0f101a14f2e34a8780a75311842a3538b8d7615f43cd53898d2a129a9c0cfdf03723ef29acc28304854d061458636a64b118c2a3531188c2152a97ac739254b105494b52a18ade154294fc29d07394a2e35d879aa50f03bc06852798526237a26ec66509b90cd619a9278a50b01149e6526f805a4e222c4c7670b1149a63b092a0a4a31d84942524b808e4f2a922c2f925e9190e321929ea0171d849344e9f8ec64942491c0e71d3d245e2b2928a92231d9c943490f8b564912484c76d2751241e3b5900a92031dac99248ff8ede4e2a47ac76724dd04e6020813891e716ac9ac48eb8ed64e02474c04b2621239e14492a48b0f00c42c348578ece215a46dc7612495083634f820c91b303d418d45df8b56177a1ccc767073116f62d485bc8bb716ac2ed4237806208da11cc031047108d60188234880b00cc20244078066101a050c02d01410276016809c813f00b404f40a3805a028a09dc041027504f6020813c826f010409b4121805e048205bc03f016d02ee01f80ba817300fc05c40bf807e02fa05ec03f01790936021824c849f010c127424b8086092a129c04304a5048e017812284a3010c128411f805e047a20ec0450839107e022841e8837011420d4423808a108a210c04508411e3e3b1878e8bbb16ac2ee48c3922e230a466c9231199005e475801690e723ac439481791d6205a3f1c8eb0fc522fe47588da90fb23ac43e47bd92021ef243dc90111b121c648088709043240441047ff92021ffa3fac9010fe921ae480887a909321ac424483190d620c2442c8bf1109201e45f880691bf23d49a048dd91ea23ca462c909120d2116484884491732424462486190c222e243bc86110ed22f643088de914b2184452489990c2226243fc86110fd22ee45e88dc907f22f441f4823917a208a40cc8bd10311eee48887ba91672444459486f922221ba3dbc90f0f6d207648788ba8fb7243c40e470d91fe1c3232ac8e90ca91f66473865480bf1f6c02f47d38fb2017a3e8c7d300bd1efe3e8805e802f1efc00b47c38f86005a3dec7bd002d1eee3dd801690bf217c435892d0f254f3e2b483cd02de0e5c38587630732194c382864d0f262494454c9171152153a9a6c76326990e563b38394873b1d9c1ce43978ece0e5a1cdc76707351dee3b0877a8ef31d843bc52578ec2495a3c9c7630f25152e3b2854a8a9f1d942a745478eca) (q (ReplayFast.packedGroup 6 0x536ab2dd2d3101e0812b2cc5d904a1595e3f680b8acab1fb4a5d5525890e5494b275653889214ca286c50d082d5946405820490e721cc29955b7ab6e0812b0dc73b2c35593e0718487013d5936071964b8912027ab24c07f013d163e2c79624aa23225c44a886b259a544421e841aac8f0a3403c54e78292539ab22c07d01ae02e2b21c3670e35590625684f286b70d6c38d563f851a0e42a88c011013d006e02295108033006400d8078ac7b10f425a84f2ac77122c04f563987fa105aa72c897112a1fd496694e5024158de02283f9281958d61468638a9d30544a74408d8116023433956338b96105ab18c2c9016d56d613d95b4ac5f12dc05c562d83860b1405b562b838652ea3ebc02f0fad58a60f69406ac4f03f418d54c9893e5322b12c6bb0f41588e1de88f4ac431c7c975561f87820a5c93e42df85ae0b7c339561d820a54da15ec0f7092e023405542b38566191c15e52db840a4b6c299561b8b920d62b0cc21500861f443e98813104608d417b824aac2f010c22085d92c2b1f4c411824ea93300c40a78041089a5262b09c14b021606bc96c8136ac230414979c155023e4bcc299560f89aa4ee2b06c267042a08e2b05c28d050a1742b04c4d727b9581e3978520ac0b052408181c729cd580e04882d7019d4b1e10292c7023d4a8e07e92a2ac0300cc22292d2abff021405b4e859d0a0fb475855fd871656e2afdc0490096535a6adc0d91ab54e363628e228273052409c4e3f9c7e4e3472f4d9782b205446cb55f98fee047aafbc0eb010e032aafac0df2be701fc04e4e3f84e609b471f55f18fa21fcc09155ef869656e26a3c043007e351aaf6c087019d576606f807f2bb157ae46f885b073557a6037806d0721579e1628d66abcb01d403b8390abc71b1474d55438cee550aaf0c137261614caaefcbeb0bee2fcaaeec0d725a5576e06f807f035e576604e817582ea0812aebc5b10b660a3431c8075072156e62d885b72b713cd676187471e69575694e8840aba716cc2da852b0a52133421b55d19e9a3b3e7a087471d9d56f638c95bcab9f16c42db8287047d573626994daab9722ec3e955c981ee1bc2ae3c455082d406e01b901aab8b397c6ce83391d95570e4929273072d570676583ed1d4556fe7168ec307da3a6aadec14306e156ee38884590ead56e6142823ea6d738ec76783ed1d5140c613e8262a037044c044930ca0031ccc3c2417d830205f40154feb8d361cf41114fbd88a64daa4fcc04113f23ef27f2d21b0a6521f643e88a093f3010c7f58d691ad653bc022901f00863fac80d85e7206256e439c836306b240047f289f9204d406eadc80431fd6011480f8d6b1ad20da41b190010e364ebc813873906b2406c7f289f92061406e14084530c7127e639c872f13f21d1c80d899b0a320ce47d655b980863fac6b58d690e7653ba9b5c28126d527e63a385bb13f121ce43988a0ab6f202c3f98120ab6b086c11d55b38e4e1c945aa55b1847e0d6414385ecab5f17541439296aab31c84aac55ad8ea21c6aad5c0ed280d56a637086d90ce5569e2368558ab4b102425154fd851a059ca7e5549aa92240aad1c28504851bd6a0e878a8de71bd432b86f2ab431a3c28486eaab3f40342a6559d8ef64034992559ba84a4bf498d55998ef650143a455978bb6106429355958b0a1e82ac9c8cd1225564648d88dd0d8d563e3038748ab1b3a949a652818e724a02ac5c56f0aa5556e341837d0466556aac4c5f50d324c6aac3c283062156162b793d8ab07088c3268394ab031d2c46288f0aaff0c0c15a557d86fa4e6298dc67d263555ee9738826aaf352a411148fb86fa0c7c47d89050e9555de2b9879aaaeb0a1c121557388ae105aab8c69b07825352ab7c3c1052e5342ab6c6190eb955ae0b793f4aad34dfc1f755678ed60c9438d556586060fbaab1c2970729173e20a85ceaac31e942a1555f86064692aa1c69b0e7a181caa18222a81324a44939373118a16fc3a582272811552eaa589289187230c47754c7a98e249aaaec6072ab716fcaab874aaab3181c2de555791862412a0fd41f121555569268222aaa720c447b55518656049c1a9554f82660d3aaa6c5f50b79552e46e86c8aa9349343c55547a5ee1e2aaa2c1832521550e97b86c6aa8318c4a9fd39f00f154f60e194dcaa770b24125552d8d720baa255d52d0f7d1296255865d094954e619982a9075954de21d83f9023e546c20255358bb20932a99c021015554c6003809e8843176412684212a5f21fc412552d8ff61f6c09b824b035a0afc065552b805a038c3df45c78b8e126c20b55298cbe19c425354fd8eaa0e42271c4570d1e53f226ec4dd09c5549e35a87a0907f1f4c41f830aaa4b101443b87e6aa470f843cf552186320a24145875eaa3f1f8404f551d8cae1994253551b90ee1fe2a8cc15529d1545e94e951590c60fc23f4c0850fd1544e3608312aa2311043ea550f8cf2543639392eaaa170c941b655098f4a1e7aa83c6b904c217b2a82c8dd10cd540e39b8784aa03012c0ae825500f104ee081813aa9ff008c05554fd8b8e105aa7dc0eb299153e608b871aa9ef1adc2f654f58206047aa79c5c9047d53c61ae871aa9df0da438d54ed846e53ae40c87e4a92b525408f54e9820a047aa73c1390ffa1fcc08f54e5801a027aa71c7db049d537603e94dca9c3) (ReplayFast.packedGroup 6 0x9c0c554f9a9f2062a8e9c3bf07862dba7c5d1d3090e3e2abb1c65d0ddd4ade34792b6aec30584b1f575f816a159c7ff575d80e601b4188447b8d12237a1fec3fd08f55d6e7ed908303a244ea968c69d25a1128625090feaeb317f436450c3a186461c2a09184aeaf13ec2705755854a0eaaba9d195036a4312250d0c3036a461a24cc499094219caba8d1a10a82431aa48c3d929215d3e46e86ccaabb19dcaae574d8cee181caac88c30d915d2e2349368ae93195c33284a2acff59fc1d657478d3e1b22ba2c6190bd95d0e803911d036e425aba0c5770b3d59de1e89676ae7f017c44c84f2ae7b06bc883573995920df45385735ae725cd45a356678896599ab9dc04d086600aa37fc32d0dfe4ec413f8262ae6305dc2c0973125f546b633b85f52b12230ca3b4ff79fee12f48d6552d84c254b2b9cc30305ee2ea2b9bc5fd1981097635c825d044a55d42f6573585fe2b822f2c2eb0bca0bca31dd5af0c764a5ab99d27b2e63199c3d0572f8e7e1a642fe85dd28161d2a989c67d0571499698985d124ca1752b96c57f019207eab95c5d52b5e08ea9b4c6bf26d15ca615283d7075d5c9e1e385690f1d5c961e3856926b95c8e98d9721a5ce23b2b8fc28d08a618f2b8ec2612a0e0db42f983770e955c6e17f954a8cab1aac17b82930ca95c66303968cae2f082c0d357158546096c11257138cfe1c942df57118aea5c3ab46c69f2d195c3eb84817d0aa55c3623c802aae17097c112570988ee1542b83c1ff0b3d4aae28592aaae0b19dc303937311ba556424286c68cab118c32a9450ae07181ca63d4c71fd557ae3b395eaaa971a6c33b8feb0c0e552ab80c2332ac65756aea957cadff19dcb7d88552ac55bf617b829327655bee11982972afd1f3e35c950704c217cc3e756f9a83a5b66489864d2db1192e2b4816f26ba1e3c326864b0e0616227a5c2ff1e955bde93f8ea528e55bd619683acade71aa417f928926b94fbe230855b27dd55ee17c82932af60ae2ac0d5810d9152a6a548feaade30a4c17c927f27665bbe418891ea83b507411152e98a1e4ba2b76d50d110e23d2ab1c31f2ac555063179540a8bb1dbca2e56db8ec65b6a439c44510e54b6e0ac92daaa23038ca885637887658dab0bc26d2c2d4b1e0a892c6aab71ca4aad53c38ede4f0ab2ec44d2cb95a4633c9690ad1b19e4b46565984da5962b2fc0dd2cbd59c639e9670ac5b0214b16553d81ae54f2a69c64929a5540601b950090bf15a442f52458d3e4912202c44d0809007622a801ca4c30124930562f81ba58bab75c14f026d576e0a595daadd3054408f54dd81ae5372a9ac26d2a694ffe39f93feadcf1ea43ab56e581ea5b42b5fc4d32d7d5ac622996b0ad530a1cb5445c788b2171a267c453099d540e1db9502a58b0ecc96254f3850e53caa64c0eb299158ce22b9632a94f099ca5355598cee5562b04c1ef2c11542e1c5950aa9bf035ca6f56e3850608f2a2bc67928ad4a9639692a4a8cf19e4a33490f8e82243a479c74111e523a613e88e8ad8b03acb6254038f5e500ab70c7b105e127e601f89f8abdb03acaf656df8d2a20e21ffc45107fd4b2e22792caa57f00e495f56dd8d7e032417956db8b564974997544d85fe5132b51c2ff2736543a195c32b2d4555f6391957ca89b0ef4ab496228413159ca2642078412081c03c56d9a53a0e52b6bc5650a955b5631f864729a15b4e05a86ab079e15ac3c989291ff6223416a865309891dce92182610ee553fea7f8416ada30a0c18d4535850608ea298c4590dce0a2c31e405d8a62017429a56cf889203a43df56cd87a20c42b65c6950f095b2645f88a0ad8f146438d56c5810e536c35f80caad8707acb6086bf280d5b060f593dc90fb21f429956bf83e64f32b5ec041029e1f52b5dc07700e20c44359831aad7309b42dd96b7842a08dab5ac72d0ba1580e07780cf2c064f22b59c04b04be00aab58c5e7086d5abe07884d303de4f72b56c6b10dde5aae32e84e0ad53172c11f565d84f221c60ad87d4880b056cb2e400b806621c43ea800b08095a9e077940689cb199c33884e4ad4b4b34b3155ff836257fa00ec03b01ee127403c801d082d4a8e07880ce812f0a2c9514095812e025433945e38e7259aa18ac0fd05161b9c18a44cf8bc6133c21b566981ee59a2b51c32900555a8604680aaad3f00a411e569d8d6211a43478672ad370c7cb1195d5067d511628f851d288a14aa247c68508c2156c247526182be4982b4cc443090a21ce43984048f4f1e9c99f49218ede2482b4bc37d274e50149ff569582fe05ec986569385be03bc925569186065094b47d2fd0d995a3617f86c8ad1716d42d985272d13114421b42f18d1a150a174c2f10cce0ba2b43c69f05a15a1635d86bd0d6a2df21d4c3d307515a0e30c9506ad032dc49218c3ea0031a4480052c5a58a1cdcb3fc65f0f0959f6496935cacf7246cb3cd3730b8959de19693f6aa9b19dcaa6567581da4f72b39c5850aa159c638f86f4acdf1ab42f5563d84664522a73c10329cd53d60a494f4aa2358f425a9510acdb4b34b24566b8d161742b34c49d0155108606680cb095a0afc2105667ab961852b32c4892cc701f4b3152818d264a02b2cc2c92cb1598e06b809eacc30854125417582ea027ab17c0852c5d597e0e4962eab9b07ccae6565d8e8e14ea0f4c4d703d2))) (q (ReplayFast.packedGroup 6 0xfec20b58c18d62137ac5fc67b162960ae356982aa98b24144819323249a5312a30c6b128c157860a795e0afc71b1cbf18490b17b1ce428f41318e76146c28f840f0261086e10d96a8afb31a14bec58bb8b521a04c5b58b98a36100c2e258b78ece1aa414e88de8e6f1cdc3c158b58ece0a5c33e88deb1675564c58c4030a35563e390958eb15f2314a694131826201e2c56c5770b39629e35f98a6b15711343ea464ba79e49d432558a98d660bb2c53c0c905d914be281857108e606442d14435886a14bac52c6a70aca1e4ac4fc6a9313d628e32e86650dd9628635c85ecb13f1a9c5c1589d869606aac4dc61d0d5a10b42f55899a8f22952a14c5772851521617c9484b12f029c23784a6b12b17f44795463816a518ac49d6d528390ade14982f9056d62462d9871a88f716a423d577f8c0e5dfabfdc0712ff5623e33c877ab11b128c22c863ab1170a249604401885e10022c2c5850a4d6226420833e88f7117c23d58878bfa176ac42c73d2685620e2d986331e994e4e9c993b2b10308cca3b88c7918e0d02c3fc3cd2ac553461e586a9053a5342c3ec2f90d915656aca86652ce55f4e23197d2b0f71aa4b3852978d164a5a2acd79b08ee1562a62d4c50ef55c36b84970d0aa1560e926929d2b0561e6492932324fd06060c084790ab161de338866530eb096c2f258738d4e15ac3c558718bee51da2f0c6a10bc15be618f96d52df25432c37c67711bd61b61e496ecb0d703b4066579b865e5e6ac34c3c124e1619eb3986652aed6196b0f8826b0c70df439e8e9eb0c31a24c2e5837877e0df4c1b57f3a4e65fcc3cb585f8ce2155ac2ec6a708be5352c2dc69f2e9961661be9568b0af1af4aca56db878a612a846c6a12db53fc6881908d036e3fc248ec91d27a9521e17b9486b0ab185ca3c58538d6213f4377470d8ec61c32c28c3b50311613e33e91a2b09b1064921584b8d52088ab8ec3dd2e3961260c19492b08f1a6c33c941ca9a72164a69470d8ca21c3447e878d29a7249cac146518ca2534ac22c3b12ced610e35990cab0831a1ca0e43a982ee0ea2c1fd13f23b20fb48dc583d84fa0c42bcec5ab08c65e72c1dc0a9094d60e63b586bd219560de18195688b1b1634c11583586fa5a8ac19c28b0dd560c61be969ab05f060c87a43a3874619cac16c3bf2ad560ae30b86eeb0530efc1ca57c985ee5f22c13c68f09fa5d9ac0dc3270762606ac12d013213a06dc892582387c21e82c10c16b0349528608181492941607e59985f7167560761da9676aabb0df4aae581b87b24fdac0cc2ff2e8d605e1de837d2a2e588a1f1c6bd07c523de1de88ef11da23dc939883310d25f3ac0ac7330d221752c09c2ff3025164e1be944c87c7164c1f158138d3e1b32c08c0ed24950f8e1f187a0b01f0184015580d877e0ef452e580b8a121a3c23684a6af0b1a1ca1282f705265e1448d58098b561a8c23188de8233050c08c580787ba54b2c02c6172a0d600e04d81a6ab6f039cadb48499092247ac00c32d07a64bec0c392e5030a4c32bffc7f5112d5ff60b08828aff701bc31c57f984ee596abfbd29d2fe54f0e22692468e631cc419393c327f51f3e1ee87ceae9715fcba557f58d6e17aa195c32b0e355fce328870907295fbe2f997ee8fcb0e143f2809eafe347e42cc911cafdf1cc4bf6c38b0eb95faebd29184afd35ef404f53fb864e4feabf3c44b0fa95f96149957eafc717cc2019296afc3112c27947e590a21f92ba5c4fb2e955f7e59c85f516815cb61eb972cafbb055cb2d57dbaee22e2abecc45f11bd5f5e0e19028afab208412757d38d56237a967d2cf0709513ea5d8157289d5f46025804d0be15f3e17f869f2f4652ac0d883f2aeb31a64bac41f982d607e2be6c57926c55f2e52082f714ad5f261e183eeaf8f2d6417b8aeeaf8b2ca417b8b8aaf875dc45ad57c182d6524abdfc3c328a15e96bd2919eaf7b4b5c27957bb8436098a2eec6990bfa1cfc2ee5565a84a4d1cab257b98306562abdbd33d017105d603f80df02e95ed61f383ed22495286a508136ab6f04140a895b6af6717f439f874aaf632d8ca3c8b68a8ff0cb41ea947f26715cce1ea9732af5f082c0fc57ad8776549abd5c3bb0f41513e225944ea48b091492257a98d3a1b22bd3c8230f855c56197971488e711cc2b88558a9170f74a4557a587d2441abd1c3bd053a0e620b4c68326e620b40b482b92f43100c04d84a48aeb537415c41698d0616f2096c389025a04fc0b4417982f215d42a9579f8ade149abcec6a325cd07e62bd814503f1102e014840b2e555e6e198802aaf330a5c15a93a12af95e5e1ee94daaf2b15343298398af271a74bc0579191ba211abc7c6bf08e619cabc6c16b2b155e2e1308370af131a54a8157878d7e136a7c4c3bb07dd3e1e7c484851f0d01ce03a80730c795e1641682b8aabb19f411986072aba16fc3829396af0719dc30386c6af0313a4363577faab2230c363577d87ba5cb2ad3c57502f2569aab4d5692ac50ba613f82e8a8a73fec46e82cd0d920914a29577b8d6a17b2455c6bb2ead0e763b388ab116223f43c6865107395de60b78588acf3100cb3c57778ae6154ababc4692ead5dd6a6d81a6aee7062c08981aaaee31af41ef87a0aedf11fc366576d837e3fc2bb5c67b0cee318abb4c4fb2ecf11a425351d3a3a62a041de8a5aaecb) (q (ReplayFast.packedGroup 6 0x128aca8c0ef05b660f2b3ac1e12ce952a639e94a8a6d317dc47947b98f724da2ac7c3c1283952a6a54958eb29f1a6c39e891b1232244c46e88c5249a1b243a583e71fd55e063039780b29b0aec07082b4b2971a0c93c5949970650a45d0442f885e136ab69c6ad270617ac12296d2b28f561460759458d4e1aa45b1585f8306617c9fd58bb88be62ea98ec69b2639403e07a900eb287482c0de9028ada71064b6954218e7a5082ca0c3c1298164fe35483c526b964f6752935cb2770f241cc59398ad2159454e54c1a6ba1e3c32694c0b26f0bd41775935853a5f4a1cec39d0a9d591e3d59646b26714242d25931925251cac97c565269951c63b186a708be237c42d892928e20e52c95c5f51575648e0c984a6b23f3a949d3591d8d364d72c8dc2f92d0d643e07e8512b18f5e8c4439620a56f1acc95b568d88a60a1c31e5679808a010c2f056478d5e55daaccc68f3085564e3478b0cab1b1cfc33c85fd2b3153e633c85dd2b261dea9c2c0ed019548de35385650f1530fe1ed85810f3d30f648d88dd2d1930ee0de902c98731aec26d4c2f85fe4b42612c5530aa20654c634c198e6a1a54b6f8523033e12a23d6c7ad05e12ee604a94f895ff0f1c9c2948e94f704544d7c08f0315229e097851c8f3b1e744d78c39114e30f43d287af187e30ec90e8a7b078e3fac496886915fe0c0caa58c2f0d22540c5dc8c0d86fa0fba5b4c56b2699229e4538c25250630644d78c390f3a487453d8b6918761ea4a248c3f17720f1c2b5958d2a1d2da64d78c39114e30949418c190d3a1dc43ce87430e3e1ed4c6f8c0d09d25a4457f49b18ae615442a992830b0a4b2c1ff851d031a167a453c9af18721e7490e8a7b114e158c2b48567187e30643d4858f18760eeca248bb906fa5a8cbb88b68914f1e744538c3f0f5230ec38f9647124a59e448d89191226220c422935f321e30344d8855b08c2151ca24870b0a2e48dc5dc98f906fa4bcc19f590f8f3a229c61f87a91876591c47789af1872643cb468b69322b15e4bb8567998761c7cc8e56478e3e647a453c9af1872487453d869b2e4a1f1c4538c0c935f1e7490e8a7b2dc21eac3d98c3d187e30ec38f873d135e3094b93991f124926be3ce87ab187e487453d83c72dc230f49418c190ad6591c9a6479d8f3a30942b789aeac8f59e4492932325d61c9cb23479d935e1e74489924d243a29ec2bb8579183230fc3539724936326c42b1921d14f6156c2a387030af25c9c61f590d8e72105425295af255559e63438afe8f3b1e7461e9679181a156cc865679b23604cc28e8415185e1c94c8e5647a8922ee28bec509094926c62318577183126be4d78c3f1362487453d8901267e4a2c5b48c39183202d417f902f250e46f2833c4592c8d26c690e8a7b271630642b39867184926be3c3921d14f626bc4d89679184a4a0c2a98c190ad61a9c1e3921126ba0f9449582bf100e5c3c109825b22fa094c40f87f30b4205ac0ff818d03ae53d48335679a43a29ec2b4879d187a48f42ad8c0d114e638461c48a7a43a29ec34d97251252249446e9323274e30bcc9192f48f3b5b842a186570f3a229c61296790f3664bc61f567998721a6c3cd8c3e8f3b5b8461c96790f3a1a6c34e8c3f0afa3062b3cc7050dee150c57f93d1185e19d439a8737177208ccc8a851b2cf2211a3ced3d1185e16a42a18aff0cea195c90e8a7b325630fcc69857d184a30643b289010f3a2da41dd8654b25764ac2b88c25325f2bfc9e88c2f2dc230e439a921d14f60c0c1e397252a9624a44968c3b11ba21a498d83ef325b17ccc90592b8ac62bfc9e98c0d2dc230e460c878b25ee6492c94c37d0e461d2ac93c7af27a1229e4538542b24b0c0c96859238be64c6c57f56f3878a5bcac90c3770eb9647e991991da84a2bfac8dcbb924fe2bfac8cc7b32769645e39e878ab22b1cd428f811b28922bfc5dc82330681174639c85d0b2270bfc1f95911828a1644294590f8be6181c97a8c2eaac31e943cd86572ac1643646d8afeb21701f405b5909868e56d2c83c72b0f01641610a9616a83f4ffc2fb941eb207124cc80c4030a3963fe34785090ddd60be20a84a48ba717cc2e95307b05e4c1ac7ec68f2e521c643c8984286af1cec1ab543b876204cc39d943aa86b0a94a1a491d915e2472c7dd79d122563e62228449091d4a4e04d9292800357840008fe4b1cb1a3cc7258f788c2237ac7ac3b70d1a20e2325c3cd0c9561c63419870b10716c4c41579d8eca5e72c21c76f30855cc61e9973088171a4c205578f8eda5e3a95bc76d256d5c6e1e2971aacbf0214b2f562d81b658b2c79c577044160ae345982ab1231db4c4845e18e821782c78c56f0a5160063359800aed719e4bb5570b865e5c2aa3bc68328ed5b9e39796e6b1a71e94c335307876a060c1d6871331a64c1a255c043095550263909408884309b4210561980625862c77c20b0af616829cbc68328ee08cc9cb58ed8e0e57aaaabc6830bee51dcaab93feb1d705443eb58e98af21e6ac73c2573141639628486f0b1c7139c25358e18a121672c6fc57327b16376320950cb1b70b64c1e58d98bfa17dc5f54737876e1cdac6bc7a527a1635642a8394b1a719743c258d18f56632ac67cabd0bfa2b0ac66c5772651632e2bc933eb1930a741ca52d18cf64b42c63c65d107163162268fe4b187) (ReplayFast.packedGroup 6 0x56561c583b72b1b1ed4c4154cf8b6233142d98cd1271f4e3c1c581fb0bee18cc77a538f8b623314adc8bff271e2d1a9f5c75903f617dc7a64eb58b6216cc388875b0c653a2e75a8e8b07da386a9d8c6610cd609541764e7dabce39f2936c33922a949761ea902ea04716c4811522988b265ea8a1cc0317e217dc5fc50f78cbe199c376502f8af21e7a067c6b3276d01a61d48069019d408e39c947c99b703e4a584795a1f6441c1588f72886b1a1cb1043a980d2600463742078cae5aaa0fbc73528f901a6034803700764ec41e9879504fe0ea4b038390819f4ec41e9879504fe0cb49728145075205dcaf295e92e520ebc21a82070556033c0fb4cd98f5e150a57dd79b0e352566342871f0bfa56449ea49558ac625544ac8a3519b62be42b3856b19b22bec58387a50f561ea495097092b2a2c145808b0306560eec571837d2d460f7c5674cdb99b64a0c57d4cdb8ac615a4583938b31a21e943d48b01160a2c0c33c871f31e61e7429385fd0d321cfc20c85db119e4c8c9754cd98ace15ac57d9867160d3336317863100f1330e81184bd2445325638f958c988348d491484b7205d20de358804d008e11a441b49b98d4e645a37fd0f722851326358865d09921baa2c8c6790e3e653cb1041218242004c11c4435828a16441e98333086a1bfa4dac2930d0e0f1435487630ab6118446d891b1226237c926870130951e26149878889835ee42608c452506306c2b5817914f91616197871a898331041f08c95137226d453e8c410776158cc698c432506306cca3845f0d0a619c3d481fb0e3e154423b832b0b0a2eec20c837d25d6246c48f888d10d20fc40ff81bf0b3e5dc42738b6b0d561302657c18308e532561ea8c4098df1cbca3e4c418ac64b843d04bfb85be492a5d2c4650a9d2d0e03e97b69007053c4014ac187d6479a263c4512586144c263867290ab11a420484008ee70cb43b9446d8782558a169d62310aa5bf20fdc1fb28922fea0fdc2d303f62b042368caf1686192c6204b43992a2d0c6668cd896870b4cb3b8ba50d5266242368caf03f62b042b4876510725b7c8008b430cea31bc6618293330e11842d4925c999b3254b3b8ba505a611b465781fb158215a4b7b8b42992b0b4ccc4846d195e07ec5608569076a33645a19879330d285e394926c85a7336c50b8c4107aa6232165c2d30c9a0b2a50bccdb03f62b042368caf077e62341ef8ba527d64e2c64a8567100a07fc2bc85a083f707ec66d83e1311907eeb398c41142e33645a182970d0e61b45d281fb18de5d2c64a86a7299d07eeb398c41078211b46578a1719b2156c230986d174a2d0c343967318820a5c1059269199a32542bf80c932ca236c489935f0a9a05ac1ee81fab0db285c66c8b430d0e59cc6209471852e0f2c946c6a90ee933362b29470942f285c0b5967318820f04666892524e6082cb398c411686558c5fd83b7251933362368ccd195d285eb398c41078211b46578a170f1a24b4666d32f330e33342b298f31929285e1e08a16ace70f4cc46914b2ce54c969af8707264959ce5d28cdb07a66624c2883130f6a2d0c17b91a49433156c9ea446d8ade154c0b58179158211b466d818318820f349418c950ad6661c4929273142f215c5a1446d8ae65c24b39855302d6634c66c846d18de1a1433285731432285c3d0832b07762fec39392eb12264a749fa83d518814fae50c8a170f321e9466c93eb195e4f64b84855118de0cac342986d17f54faea40878d123e4e9ccc58cc30ab61ce49f58c6eb11b163c3c385792ee2623490e8c4115826614a3f598bb3161de2cc7c5732e1d5156065940728a966360d89014b3171a1c5a15989b3120f145d25989878e452c5605987a6ba4cbc9a686a9199a32549ab8ba4b11b1d9c66d858f192a1e7ca9387a10f4a333432b86650d2e1af466c85ab174a0a741de99871236244cbec929d18de63249ec988d0dfa32bc661867f2fed661e14e8ccd0b561d9c9d38cc3311a31bc34297d925d6216c37e98c8b11b1ce420a988d25e96616a938ba5192a06b41e180b527e640542b389b1195d660e2bc947ea62b4cbc98a890eb3032114a69597f8dfa4baa195c73b0eda19a423c832a83b704d40ed454b8ace152ac37c5a930dd64d614e94512722494ab91c67d2e455fde3b392eb1236244cbfb993491a316a433f88d1274d20ee41d839aa4d31c1c37c87010e1249a2cbec5c5117224649d3593b853a64eacbdc5b30b6218e2cbcd37328ed65de14b94cf87821dd63ba99770dfa533acbbc2230dee1dd2cbac741246d65ce37e839a916322bc49588b10f1a6502cb8c28704790cce19982a9075d5556354937732ba218c37b955488d711acacc596fa00644540db9094b2db42640db90088a471034291596b85623422a25c77f28961b22b6bc4632dad65a6044802aa85f50bc2a559678eda1c6acb2c70b0e061becc49c3c12db35b54c4996d925d5658e39d8039006e0d52cb0d2bf2d1b17c4b4685ecb2bf0c0c518546d8f564cfa456c767115919561e18654a6a71abc9a952a790ae221c9d348ad8ace05bc231993510b622b4a36929f8e16153a402c16f08c64a9c40292ff24e6153c385929eb2bb50949a39376b2b70e047f257818d3a5e02cacc453086d652e2d4994ab2af0eec1b655978e7e565acaac68f0a1211b425159538ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c64388938f1e8a39647238a250bee16cc5138a230bf217ec17a8a132bf60b4c360866b0e3216c4c008ac90762450c1bd9695261e0ebca4983bb175a1a94b7e8293104e20cc1689451015e4d3c64d85031ca53d1672c85f70e321c4411392d527d616cc2d88f44a5ab089c72c85f70e321c4496a938fa71e0ee296ac2270b661c642d8871106a23d168a18233169528967a282d29427284c2fb8a249e8b17cc32c866125a939662f982d30cc216c432c85b50e2239647a286eea61f2d2c2fb8b408a1b00ec2d885b508aa143485b52d58dde16c42da87111e8b63fc287940e9cb339647a2507d8b62280417a82d3061e2e6c59c9425123e21a41f783bd078630dcc008ab69e8b3ad40998a1e9d6b1c4441481650a3d396617a8377183228149cf8e58940b1c642d88a0525ca0eec72dd39b274d396616985f30f66198432c86eb2b7603f485b4c198be60b4c33085b10cb216cc3888ccb145e28ac66b85f719be306437586ed20fa1d64add80fd261d306616985b1199616cc66b85f70f66337a485c7190b6616dc1b788e929ad07c60f883e4909706640c693c086a716dc2da92d485a716c42d9835305a6500422b85df8e22146a169c3530bbe0e2c16985b30e22212c3ab87af121617d45fc8cd72a1e2464422838b0b6617d45fc872906ee1c4428f811b1d6a0d0a485c71110961d5c3d78677071616cc60c8bf919ae1ca44854c198d321c4442587570f5e19dc1c58c190d9223c445c8e5b180a1ca472c4e5b91e222e438887251cb13066388884b0eae1ebc1c58303169a2bd439486770e22242ea878e5b1235212e1c583770cb233642d88bf11996543c48c88450e4e2814500866b0e321c4459c95650776147c08d8129067e4c3418f8c3702fe0eba2efc35305a616c432c85df10961ed44858b3906063a8ca8188e292175edc39082d30cee212c3da85df06a60ddc33485b31e8a5f7c4718ea306062d0434c93ff283e242c20188dd2e0a3064a2357df8cb2540abdbc2d310961ed42d886590b66332466a8b4b235a540c60155e3abc63d12b9bc2331c854ec61198e5e9d6b08ccbdb435386a64ec475a555185024c229d8c353276216cc2d887af0c65511e6369589162d4ec62d88353288e0b4c2db99712aa21c4428d85b128ce16dccb885b30c661d0c2f995fb05a619a438c86590b6a1c4401d8457082e147c31b826505020dc4088930d2e6e5cd49d88087018e129c2ca968aae6f3a647408e431cc6056c10a97370a76228c411885104960e14c0c92fd2a1d5cde2d98449087e3a54749959589f64b2aaa8c7190b6216cc3888ccb19ae2d348d6938f1809533e2d985b532b1511e2d985b106a60a2c9a08cd180e20c6a1a9c2d30e220d4c3ac884bb106177e2d9959486a70b4c66886590b661c44b9b94cf2aa20d4c3c2851f2b82066c71b435385ea0b4cb9b94cf0b661c441a98b412fbe2d2a1a9d73706260afc2d982d306a6533caa88ecb1e7a056c72f8271046608aca238cd5070a1a64ac4884b10a623c43ed88a524b2092c29d843f0bbd511e1a985b305a65cdca6795511cbe08cc17a871130da511c5fc586dae6e0b4c38894cf2fbf1a64c58974ca99f16c43888cc9299e3b2c1be944717e14b560be92d4af6f16c42d997deae6f0b4c3d78cd0adc72874b55c1950252067c9e05673876a1e72b03c7190e224e3a668ccd10b661c443ac8f4d2b2b533caa8c6070bea3352a67c5b10b665cdc66443538b6216dc12085b10b6e5b8c1a94cd199a21ed2924c0ef0632287638c82dd05b60db21a9c5b10b6e08f438c871124920d4caa88a1d007201dc031827b06da0dc4a67958d9d0a385aa67d30d0b6616d40c6819903ca4f041f280c7086e3be4a56c5990a4d492616985b10b6649249c68f4d1d520c0cbef538d8b6216dcb71524999a2533a6d5ce37271a3832668c7110eb90bbe1b582ee943b0ec477c87110eba196438887850f690b4e32c871105a631146d58bff19a22874924875d286e1ed2924d24919a236ac5ff82d3188a1c6438893eb87620d42668cdab17fe0b4c62285b1198a16cc66886590e220e2c0fd85f7286e56326d5c3371b5656e42d88cc50e520b4c6228711168e1a0c1198e4b076a3374975891b26e662e26d5c5b1198a1ca41698c450e2228746d58cdd0f6a19fc975875d123617cc9b99477168d36ae19b85b1198a16dc5a3824104660ed47254a1d9d6a4faa169ca1d05a636aa72dd3731cb362c42de4dab866e16c466286690b6e2d1c12082331c8e392c72c94ad1c0a066c0c88d790aae3754659854102de396c56294e703ce36aaa56c297063e0fb41f498d527652876169871117fe2874a5693eb0eba533e1db87b4a7d716c466285b319a21c449f554ad97fe0b4c388871924924e3e0998354a49316c42db9970943b1c44169871924910b4e2d88cc50b6633449c782d305ea0ddc2d88cc5143a0e2c5ff8b4727430c7c394829704664ecc9d0833c943f1c4428f400d801a5ba250ec5b1198a16cc66881fb0bee56341db88e285a716c466285b319a2533c169863303f617dcaca42d3a99e0ddc2d88cc5143e2874330866b0e3216dc2da838b2bfa2ffc394831f168e0b4c14b82331752390c19e8841253a558c1cd83bb077e0fac0b582eb05de2b147028363018a066ca5655958b623314aca95b917fe397caf3c233168d) (q (ReplayFast.packedGroup 6 0x17e42d885b30f9a52c4472897505ee019c5cd49758b6216cc2db8ea31a2a0a34aa899710c72114c22b802d01be398c721843908b23a4c7478e990086099c74a83f902b21f4424393f080cf1a0c5d78ba300ce2eb2472c06b296217e416985b12bfa0e2c1c788e51312262c5cd8b5f199a4ec2472c06b071e0e342fc82d30b620bdc4ba8ea30c5e23924bac06b071617e4169939505ee26a438a8ea28f9b00e403585f905a619ac38c89790f9a0ebc9fd836112ea1c54aeb49759a66372caed8e00824f1c641e8949325ca049c38c83d125ca524c03582d30cd616c4a3281832d2a4e74adc89a5145628044f789d704664e92033d621280a4ffa01cc06b0bf20b4c38c803907a2524cb3b92e5032a019c0c8806b0bf20b4c2d885b30e2238dc14687150c72115c2904715871e5502033c6610b6219642d98071061e033c07680f11c6e1bc43aa963480c3342470682b11c0900e64ba866b0e3201841d68e1702f605fc033806b0bf20b4c38c871119b6360472c80392561019e2db85b500ce603a030c97500d617e4169866b0e320ec46a38191075e4bec1b08d8100ce018438a4d8199b6059c2d88e59051a575c317954111ca26a49ca898a9a8f01ac1d885f91c6e575c3aa8e3a92eb01ac2fc82d30cc219ac38c86591a8e0ec44bc89750f9a60041d78a4706c21c5471b8da71ba2575c0e1838f0eaa33346a080f101de1bc238ac7190e2a1964388819b278a03b406894b1251e53f472c4d478e3219ac1d687cd92f2049e4ba9694807316c42d980392bfa5a54032963480d701ac0938e672b1a57ec2fc82d30e3216c438887cd06aa351c04d81971b022bd42d885f91cce01ac093958d0e321c4416995fb0f9a0d546a3809b032e36049b585b10b662ce45a08b4d0f662d2c6edc73f2d2d36061dc94931b02376c6659395175d376e93f872712365e149b99477173536065f88c0516be1c94bc24d479cce1c6438882d30bf257ec03581270f9a0d54ac685b10b660ee46ed8ebb1a8e38347218d8107d20ce47458bf117f230141e983a107a24e9c53881f116be246c0d886a51ff61e226edd5fb12ea5a540d147cdab1a19a432c8037033e0d4cadf8ddb169a2cbc2ad87cd162d376eadf936b0cd216c432c8ebb1a8e3a8c7218d150dc6129c74a848918ca08cc0998bcc9a8f0fb4cb58e0491d30a0413141f19baa376c1588d04824f17e41698d471216399cafd87190e2223a41dc996306aa0654093819f27822874ca881f106d9362613e930891d336249ba890b00d6399cafd85f905a619ac38c83b11c960ebc97d88e90622529407a93c10222068a474d3750b6216d43888077051623a40cf96ab250e609ca0748e99cbe16c4ae28af517e23014474809b0345392eafd871907425a541b6806730793626afd8711292606549b7969480d7399c2d985b71e8a01ac13e82631b12392c735c1912925392e38c87110772066c1aa4d8985a63d142fc8d479dea1b9477c406b9e8a242c07c8e672bf617e4169871906da079403583110e22399c38c82d31e8a0db42fc95fb121607940af806b1f120d4407c82bf143a362403c92e90872351c7258eb11cd6354476f803104e2085412580dd1dca1f6c0ad87be9f1303e438c871103360d54b6683b880d70eec0ff866b0e3216c4035830d05160f94b4a83ad27f6066cae28af517e230145af872532b93d1616986610cb23d143788597251e5a2a7a2c2d30f663d126c4cd8913493d163358f452bf60b4c33086690e3239642cd85991f120db41b881e520fa65ec035806f2b7a52b498694cf09c2031ca0383ad07c941f622994ac9f130b4c72c87110b6216cc140863908ae146a7a2c7111d9f066c28f4ebb9d02391c1588d188a97118c2a54e678bf20b4c2d885b7271a65c4ae08e371cb3198432c86ed0b361bba3acc7110eba1b8c3ad45f985a61c442f98e590bf21ecc3ac4c19944a0fb474985d91cc5289673385d91d75284e0ca94930771280e24e841691d31c94119978516bd17e62f9865905a619842fc86ef0a1e17cc16985f90cc216c42da85fb8e2263fca0745f9983216c42fc8cc90e3e16cc66086050c06396438c82f51672509448f88690bf609f4474836d0e8e3e222fdc5b10bf239645008cc92bf619ac38c85b7047a280c2fd8a1307725a541d74a139cb216c42db823d2c0d280e60c8e590bf216c466485b31982180c3028a030e3216dc388823d062217ec1e8938e94070b4c38c830f2612655c2d985b119822e6c35282f50e3e280c4ff8b3906221a1ca12829301aa41f448d838306fa20b47fd87d3056a4dec40c960c91d30bd42d985b119821cfc38f8a0313fe0b4c38c830d04fa2ce45cd836d0d0e5094bc282930d4a0eec48d891932ba20b47fd88c501be0ad49bd874d24aa58341c194b28bf3396460c82d30e3216cc33f8725144a0bd42fc8a11142a3354306860f2c42246c48f882d10d223a4186827d261e2e8c1b6978505260eec15a8e5b07e608ac3a3838301be1f4c411824f1cf123a62d985f919aa396476785b305a639645098a250bf233543748c192bf64e342fd8a1514221c642db8a1f11d20db4b71826291d319fcb10891f10d2183c30682f50b6616dc1dd88e91cb61d1c1c18e571cf23ca41f9821501ce58522fdc7190b6216cc388835122860df475845f9944a4e347a28e4b1cb2) (ReplayFast.packedGroup 6 0x16c42da80bf08aa280c20b847d0ffe349c056871110e236f40248cdb0a3d21c6b3187e10fea54f4a7a8def031a364a3ffc5b10b6a115420b85b32b2902fe2ef80ad017500de05685df145e34e469480370177287c032c19900c900de388851f02c602fc05d85b10b6a115420b847d2cc61f7496e94df057e280c20c80ad00761ffc01b818d025204cc9e080630e220e442cd8756806f19642d98e811d96362451297690252277401b47ff85a602ec2d885b508aa105c23e96630fba4b74a6f82bf259a1f8406b802d007e00ec2db87ff24c24c24099823f1c7e1f44438814d1b851ffe01f80ad00c609943e88871029a370c0888036817f02ec2d885b508aa105c23e96630fba4b74a6f82bf0fc24b3406b802d007e02b42d985b7058e0b1405f8e7d04c609fc1328ecb10e23cf205fc711088209dc3e887ef140600ec3ff8a2b00924f0408880be9457280c01d8a2b02524f040258e79029e36ba3ffc7ff031a28ae2d985b71afa35bc131827f029a36123ffc18d017f35f41b58d8c8177280c69980bf1a2a02ec3ff818d19f91ffe38887ef8236147a05dc0db08aa280c01d8d05017634040e1962b0fda1ffc6f140bb9a0a021413b80db088203ec01f80ad009249840af93c10202044467e87d702a6346495c82851a2234341628215017654d40f2c8230fdd02fe5018d3308aa02b401d8d9d1a0a021469780bf00ae02e43f687ff1bc6340402493c111ce044468c815319f902fe5018d051a5e110422a85b10b6a105c32c85b3017e0afc6c48d110bb20b246918a2b03ca5da454c4a2b9a0a34040858a2a817f280c056803b1a0a34bc04280bf0fda1fd43ff8de31a0201249e081010222047c67e4d2f8396165c6974d9d8e22508a694c4571b3a035c06d8d291406351c68a4de382165bac6964d9d8e22367403e80851a52280ca118d049b3b36742d885b508ae105c23e80bb0fd64b3404f8d290b6216cc388859b0a1218cca00875a9a5334a40ce8ede9b3b16c42da8457082e0afcaa88d811ce60b1474a828b0cd2196425380f30621351e2d885b31a8d36062d885b508ae105c2848d8090e310fc4384d818b62115c2d987110c6650042cd875a9a7316c42d985b51c46115450184171a1211f4016807d01ae027c3f087dd25ba02ec15f8d392aa238241628e0d1a8f1b9c9a04d399c6e38a4666c441104200fc388965d0a3e384caf78e0504e65af46d3836106c6386cb2c8e08945f28bc7168a2f0bbe02b42738065033a3baa517c419015a139c21e85df145e3334032818f033a378a032c6690b6219642da84a7082e019450f8cdb825200da666cdd1199a0374684807d09125fa2666c0350a5528be0568a2f0b6a16c423e8711082e147c032803b2d5604a401b8e16945f10f406e84f311264b74b17965f01ba0214279889325ba02ec15f81cb035a2254966809f112e1fd40b5866b0e3228bc1d68ef11da615e41f24a2f8e2228bc7678d08945f06747149519033e35d23f4c67f0e4a4cc21c4c0dd015a198433485b3259612b427084f30a4a224c1c487e89457340469681c32bc1280e2d885b508aa280a01ac049022a00d2502d4e10139280662c8c1302de2a424f7c1112619278e0a58204870f011c1c340358b6e16d401a996893af09f416d930893530ac44d2c07f01c202724c5c4ad083526263f994f492f301f404e491585ba58a2486c489014523960f594069097010c13687d0823b040c08e4837831a044402493c08e2b4a2499742ef8cc219ac1779550806f00dc42546ed806e5aaa2fdc69b0d422cea2fcc5f70bea07ea1c4c3890a4306bc0d88d38871f1b2497e92ec80d701ac02586610cd60f5c48a806b8e3201aa1c4cda7038635021c3c0370b6e16d404781130055061e0c38e2085e30bc4226844b1e510bc6a5c8f3c85a7110421f8f3c830f38242ec8e36830b19fc392967b285901ae0359728824f0a24b13406b830a061c9864067998a579c5ff401d803a0b4c3d8801d05e20b4a01cc6610cb21bb4378936b051a48a200ec5f9007220dc472806b06ee16cc0938cd7003a337c2d88ccb27fe243443482d3106e28bc01c85f90cc216d46ce838f070e579403385fa870f00d41bb86610cb20cdc1c3838925d23cbc37782f5032e0fbc1fb8e01036656da1c7c8370bf23bd200ec127145e00e403582d30cc2196400e87550e2a03d4ae4401d80d60e2c1c7838d007217e416986610b62196438889791dea019c377801d0a4125e601c85f911cb067c77a4127807201ac2fc82d3143e23941c5883712f2143c09380671de925e61c6816505a619842d886590e2225e4377801d0a3525e601a837705ea03d450290b6906f01ac1698039143e23941c5838d02ca00d42d885b50e2218bc28d801d082e049c07a8067199a4ad4023883713c63b7c76d84b71aa12396472828d2bae52f438c85b10b6e5332472c71111ca146a4bac193075923960b288e502660e42472c6610b6216d403b828931fe105a3e6c5b10b660a343e641278cc2196437787550de1019e07a81970772524ca5840398072019ca2481268f9b115c31c412780d617e4aeb83b91de9019e2fc806b00720e2c1dc8ef50eaa3be201cc06b05a617e401c8067024e07fc3e680fd0f6616923e6c6610cb214443d986f0824f01c42d885b32bd258d41d88ef480cf049c01c806b06ee))) (q (ReplayFast.packedGroup 6 0x519c03a84210ac619ac38c85b30e221c9428f9449081e0e1ca7d81a70772284c97583af12260eec926991d28b24d721a9c03703fe167c2b180650bbe07c402380bb233a2494991884b274e098c2ef8063008e02ec03a842100760d4c01b81ff0b621c443d994670a3e5124207838729f6069c50992eb0e4e56cc5ee8aeb136a2f12425c03703fe167c2b185df233a24b443480470176103c2ef806300ca011c05d8075006e07c4210837703fe19ac38c8a1f29f651241318387034e1ecc1dc83af29260eec41bd3c707dd10863d78420895701942ef804701761d0c1314421afbe0e42131d4492bc907c60ff85a480cb177c031823f00ca07c2031c07700c602ea11fc5b10b6e08f20f8c0370202061c17885df03e2359c6af8d4d1a8609e43a38031248e07ce022803d1ab2113c05d41f1943e00dc080818705e200fc09281f103e637d47008dd504f200c40fad2d3114210120f9c2f1006e061c0808a1f024a07c401f819503263bd4098827925a622842028ee483e300fc75e8ec31d96377c7238273032600c43e88d19259a59920c3c15902ae3b02098c031005a3432092c03f006e177c2d981b1024a081415f8809101e4b74a5d84ad259604ac96980311ca658bc728412b84ca4c2471f412583624cf4aff410181ce356a05fc02f006235e2032ca1f0bbe011c05d80770e3216cc2db806529ae098c172836e80cb0e1c01b80470b6a16dc2ef803b025200ac04380bb00ee16c4a24823f081e01941a9852703e604041b594a50e221d7433086590dde570409280e7025602fc2448d271a5a34646868d1102b600c4c8240bf983202fa080c5b70b6208fc388875d006e198433587190cb20ebc1b689d70dde5704092812b020202fc2fc8b0d18a6302c544816f03e104ae388875d1e6a578c0fd41259d2a0fb475e41018912346469183e71a2902fe2d885b318ce31a43038c5c817700ec2d886590b6a1c4420b851f312e04a49864065808e00ec2d886590b6616d438892cb089e135c20b85290a3e625c4f740378bbe16cc05f803700ca52b422787ff01750286043808f0351019601b80bf0bbe287c2cd806480c3042caf040378bbe02fc01b8d41143e16c42da806108ae105c023803b0cd219642db8e290142388c253844901d6021c0158101022204940958da7264e573c0a7826505020a2c7028e091c1a00c410a80e9095502862da85b100c238a422b841708fa16cc50186e30ffe4abc6a38d090c6e38847098e0d106e0994022843f02b62892030c04703ea11540788061143e622c71485b30ffe01844eb81870262381471b85b10e22384c3ae8747014232f4119813317e90186388851f1406342470680e10262018471b85b30ffe388422080450b6216d422a841708fa38b40788e0504e600ec33483871c5202846e885571c2601fc0b2926f013e4ae40a787e11c12061c6d38821042a093459382bf0a825afc71841f59c6e04c470282730062011c01d86610cb216cc711844b143e38a40fa8e0d1b561bbc42580e908425af46d38111261a021c0308b3b06c616c432c85b5030e113cc4b8416884303a4023803b112e38b409484f9261a12240438d0883eb287c7118047007616dc2da8a2b01c63424043802b0222242c50f80471c4628ac0718d09010e04c470289d71c12085407783871c6e112c33587190b660a24960844f1c42061c210859f0b0207d400e8e1b075e0f043ce4a2b826238144eb8e09042a03bc50f8e29070e38dc711844b04e600c4023803b0b6e16d45158d09010e00ac08081111b4e053c2554a2b9c12010c7148e371c46112c7028273006228ac96988a1145e10147094a2f9c6e381470480311456085414492c1089e585c7104a2b9c1208547148e3702b6384c14492c1089e38840c3840f1ba201fc33485b31c5a155c2448c55013e04cc2a08eb50f521f843d9801d1042319cb7995349097384c71b87110e8e1d7451541319096384c71b81310e2238a43ae8747271a28ae33086591b561bbc0fd484b8b6216dca654131808e00ec2d885b508aa03c420b884b050a04c4adc484b8b661ffc71084411406342401685b10b6e384c9c68241257e383419b8e0901c2385c1a68d7502a6048c3f9884a944b038493740a18b6216d422a841708fa280c68487111c52147c1c38dd100fe02843f092df080902fe01b80bf1c7527763f188a090e30a3496048378b6216dccb880608fff134496540bf8bbe02fc6c08457017502fe2ef80bf1ad24eec05d8077289257949dd86590cc21bacae881fb1e663d3436292491d5102ee33485b10cb216d438880ba817f177c2d886590b6a115450184172ed2165cb4540bb882e147c0cc84a6806f177c01b80bb017d0e2633b977e8177177c0568389017514de79784b71e450e26388851f0bbe280c056803b106e177c2d984ad05df4b2c29540bf8b6612b49658e21096e388c2d885b508aa105c23e8a031a12598c3f087110a3e4b7c5018d0901ae00b422a85b10b6e04cc714843f017e369cb5e814f04ca14dc11f87431c0a65ec1398e36817f04cc4108d0901ae00b405685b10b6e09046668e051c6e351c1778e0d1c1209bc1629660806f177c2d885b30b6a00dc05f8e212596113c20b84fb0b6216d4227841708fa01343888e231c5211243ff851f20360e246e847ff8cd2196425340bf8bbe) (q (ReplayFast.packedGroup 6 0x51ea68cd39f20cd018e0168062826f06bc09b407981b201e268acf8d1f4e1d1c7d04d1184de0b0cb30443b87f210ec2034d0d837e0812684c02d01ae1efa682c4d1019934060a78fe499fb0ffcad44cf9a73e025c373924099b71cf43a08ca899a3480c80984b7240d3336397851e997b037cb244c3d88be1a7425f4c19858e0b148bb4b3b9fe63fa41619012951319f4bf2403d852e0c7c11987290d06246c48c891326e620b4422929d24d60ad4ca6939906820e6c223827502a600f23c8d39f0e2e1e448654a2f852e60a2515c191022a077cad5808f01da59dc06692830315191615380c70131153642e878d115e247c2a686450ef128961e886b3054a0baa3e5d35f253a1f2a50fc68b0c4a5ad250ed39f00924c82509c033090e110ca064a0592361de2501d50507dd27ce61e950e93df06f40e7907493bb1ea49c549d787aa163a483c7ab120d26661ea937892470cb41ba49158e5251a218dc6830635242e39587af0f05212e33b83c50d523d2c97b932e8f9b12248d34759863e5342388c73d283919ae1e5866a8ddb056c7f2466b853a4a32334c8d326b9196634d86c88c6f0a941e8952c8bbf1a6c98d45d58e5e1ecc3ab453780824f92290c37d2b01143634585d489eb19e43bc44e58d0a4fba255d3ad227910860ab904a870f032427296dc86a701f406b8a0532150c6e2d492e7104e4eca178d39328ed0b4e39d832532cd098e02580470ce21994179423facc612dcbde418781e2061a10ac44f3185061e22884d10a2504c6016803f2bb904aec7387fe824b0f1c1df8b708203226c29940bd8dd2049a05dc4fb29f5003696687f3001901e608281b1258d0196077891480c759b43e8400d801a027a01ec1050fad003e007824a80770a349934039837e537201bc729310100d622484f3133214ca00ec0370bbe00ec2d885b30b6a1c4400e8457082e147ca24812f08fa573c01c8a03032602a403180bb32f618dc95a8049008e00f402587430d8200d408080651e52395c78f8d5f1cf210f401884b709e901964918df12c2636fa01cc01d0b6a177c2d894490e22147c22b8417006e19a432c84a71a8e019401c8e9902b2177c22b86590b6216d420b8669094e16cc03c8509280101e62ef84570cb216c42da84170cd2129c6a38e9b006e02f4094847d007616dcafd802b00f6027c3f392cd10c2202c2b082050ee23a140d68a132d565da49e6403980ca00dc00e85df08ae19642d885b5082e19a42538d47017a1c4428f812908fa00ec2db8125009200ac03d809f0fc24b7c095803900f104ae22b85b10b66500428687cc8073351c0ff812b0eb21b8c01c412b8b6216cc319874300b904962ef801d08ae16c42da84170cb219a4ae984a680f301e41f68ec080f316cc9578f4080cb00742ef84570cb216c42da84170cd2129c388851f025e574c02480650dda3472032c0370bbe115c6a38d1501e24c9c14683ed1a31007601b85df007616cc388801d08aa280c28f812f024a0124032812b01aa039406f807919f234543ff8289143a5afc293412b8bbe00ec00e8a030e22115428f8129024a01942da85b7009200ac03d85b1082e11f401b85b30256016c0ac81871abe34b4af783630ffe027c72b8e79296a1f8410a97d48257177c01d801d14061c4422a851f025e04a409280650b6a16dc024802b00f616c420b847d025604c41c38d671abe33e4226809f03e7277429941318bbe00ec02484550e22147c50186610cd61c642d993c101e21ffc03c85272d7e54041b6828905d504ae02485df0252280c01b81ff007616cc1b0812b27821ffc29396bf05ba16549b5412b870e06546a840658bbe007422a87110a3e04a42da85b700760494024802b00f616c420b847d025e512450180370cb216cc120812b02620194bb492ca826304c406c803f03e6598c3f087dd0faa4b740ac818706c20d8c7838e79037a58c2095c0490cc2099471f812b00f20dac07e941083e704c46998d2d1a1a05641398fe4824b177c00e84552ba502fe0d78060817b039406f8d1480cb0b4c78f844d1e4500d60ac814b1b85007601b81ff0bbe19a42d886590b6a1c441788063047e019413181010b4a02f401a8d5f1a8607cc0ac803104e64b4c4078205003a148469e80bf082e648c28f401d809202eca2495e506c21ea46aa83c7003900d601b85df04c600ec01a81591b2e052c6e180492d563b9201ac0370bbe018c11f8263020201941788125006a38fc02580bb06c602fe227852a806b177c031823f017e00fc01b92d30fa2203c9668205036e06f401a8de906c2368a01ac31b006a0d846918f012cca3c2218dc7111b7e3714b328d010326147a05fc031017e04c40c98dd4817b00dc131810100ca177c031823f05e2359c79e8e5f007e0564018831b040a202440692dd0faa38fc095804b057e02ec05e844f0a6d0c6e0db81bd1b960d847874263806e01942ef81f1008e02ec18d801d0f52098a18dc5df00c6019402380bb00ea00dc0f88421095616cc1a9831b19a61ecc6678cd10b6216cc65f8063047e2cfca2483032e6e2fda18dc03700ca177c0f88047017612ac1a982630f6601c4031823f05e216c42d9831b109627c44f98b3119760c0c7518e991c863a540ac853b04e6039c90d484b8bbe011c05d8063006e01940f881ff0b3e0d4c13187b30b62) (ReplayFast.packedGroup 6 0x257c3a09727322224d22e0c7ad0f261a243d7872b005a00c4c93882b13ea4d442e088cb10620aec14b83b51365170601880330b8217cc3ab482b805a00c418182b31056209c41788b9110a1ca44bf924d0d3227644ee89ff0e82587cb6d89ad303a25ea3c9c7af280600b401889cb06060acc9e8882b138e22e439445c394421e8c2e189710e5e00742bb85290f26286c3d988e129e24eba3c9c02d00620c0c3c9882705651e4e4ee8a290d420074b0f879291871ca446195888f2731bc4df47298cee259a2e1c5c30e521e4c2ea8a1a8f271ca43d189e10bea27ec39687570f5228a43c98929110625fc9f189d092ff00b4019894988be19ec27484908b8727843d180310066170c50d894913f619dc2e088c1249a25fc3c98a2892931e8c4f087290b86286c39687570f5228a43c989290b4e23cc20c89911a4e25223c9d43913b5170e3d985c3276a27ea394c7a313c217cc4f889fb0b8748744a486a300660074018897f14521d041e3856b0f2624a49b985c10b8619dc3948a1b133e1ecc4708d1c92ff25fcc688a1a93e317cc4f087a30c4a286c4c889dba43a25224c8c97f14521a8ca1c892911ba4c6c4b8497f8d461ea4480946b1306267c17f92a9129202d42bc879f07aa26fcb11885b1ff6474ca554939a5ea24e2249c02d006611842ad8492918f00c4017894f12c2254c394831f118e276a4b3c031006617d42e0490b852e0c7c0168031005e11b41e0885b10b220b442282bb06821bdcb6a47a392fe283401987350f4640043c2935113e21a344b38a070f4a242c5088a0b0d360c0cba647a392fe28343d183b713211e8e4bf8a0d0f461c8c3948a0b324e27c23d1c97f141a00c401787a306820c7cb3947a392fe2834018884710824dcc416929d1a5a27c49e883b512ce1e7414b846d1b1228443d18a069a5b00cc935896693cb00b4019802f1f2e067c82e49db806200cc39485c4939320b4159497f92ce1a1c69689db005a00c473e891b122620b49268e8113ca0aec4e4829705261bdc393879d12fe48dc4c8981b1421272674089e51cfa246c41689670d0e34b44ed802d00620aec14b82930f3a25fc74289c930364c0c5084e8592ce1a1c73e891b105a00b401882bb052625fc14b879d1d022794489924d1232211469689db005e26441a083430e0a0ddc91b8a112cee524c4cc8197032a56d47ac4e819cfa246c41689670d0e00b401882bb052e0a4c3ce984912fd39f64b3927f28922642739c4150a3927261d88133006600bc2ad89c91cc6413420a89f09cc719fc9d393451cf1397e0c185569a5b00b40198d2d13921a149418e5f13c928164418a049a5b39cc6968a0709fa11a44b3868726ce27c473c88b91232398a73cc0310066399e39285c49a5b34b44e48e671ce74a0c4f24d2d8cf21b042348e790f3a39cc4f28967005a00c414b82bb104e20b494e891b1a5a05ac2ab4e799cfa246c73c942512cd39e62348679003a1c944f886931ba2259c4bf8e792aa60ada73ec469003a237473e872513e21a4c73c8dd112fd39f6416937308d219e4019801d006217144f886931ba225fc4b382b7805a00c415b4e798d3e19e497a85f330fa259a733c679005a00cc2ad84610926220c7334e73940e19e4016803112ce0a5c15d882d1ccf246c731d3a70ef227c42ad93e11391397e2ad84610ef24be42494e59858e2e923efc0e104d21f7c4d24e57829e055481b406ba73e01aa729d39f2d2939469cf998e86574e7c1954afba73e2bea725d39f3219391e9cf98fc9c874e7ca304e3fa73e5e6a71dd39f2e1915669cf85589c6f4e7cb9d4e31a73e4aaa716d39f2e1d38a69cf97109c474e7c94d4e21a73e4ba270dd39f24c1385e9cf96b282fb4e7c0be4097a73e025a709d39f277938369cf90b691cf4e7c4734335a73e0cd2704d39f266912be9cf84ae9c0b4e7c95c4e01a73e4ad2015d39f00551f3670087cd2362121c8d447cd89161f32700cf831f0212147bf4df5890e3d8a6f8cf930562455a6f7d93d25d937a69c081cf037a42226d3c69f1b4d34b63438d2c801b037c00649e381be278a468c76111a1378e1e49934900b0f244024ddf8cee5e0201bc683006d375634196fa987b13a461e4dd18ede50d2178c29705e116de39393988b0b16dc2c24d7d8e3e53e2682c7211af919160788d0488eb11d43224dcb84ce59825d2c0d92bfd16d628a8ba488d716d42354dc581ae642a6e1c68b2b250466198811892431cec4904dbf8e76559a1a8c73b06a107860f095aa9b7b1ceca794daf87925f3a6d5c73b2811369e33e957a9b4709bcb0c425d8546097232ac7650ca936763b097d89b2f1ca49cb4d938eca5f4a6c6c7232ab9362633e957e9b0b5ed4bd24d818e7a531a6bec73d2e0535e601996369aeb0d34ada4a13890e002c3f0809f000e00445094d6fa64649cc18f950d0c8f191c1ca4d69890e3d9a6b3d0ad038640b26afc1b11f71356e1da90009ab3040c0a495369aab3dcc89984872259354634895029a9b0ecc8004d4782b2055c3a644eb88be13ac05884c29a873d7c24490a29a8306f40dc8fba9a7314243d586af31ca4d4c1458d391a7b1294697cd2f0b4934e622b84150c7134ce27d93db09ba5b14a8e4d2f83321472696c29732e64baa1aac73b06a934a60ac82049a4f15ec9714d23a73e5e6c9964d1d864a)))) (q (q (ReplayFast.packedGroup 6 0x57d24add8bd082d21ce0ac8872928b19ec46e976f11bd1cde0a7853926165baa398c297316a216c1cc472b86060bdc5ba45b18b621cb438d422980d21d043958abd128a524c52a86a912ba1cf439b87010dee1d8c3988a3f12b61a1ca12829332ba0bdcbc2891b12264b9c06f8083105a3fec92682b526f61e249ae822d0452093c25d88212cad1cae3a089450e7a1cdc196872b076a51724a2c741128a1cf439b8e5318dd2576034873d0e821cdc1e28a55292659dc0ca8ccc92b701a4534443181ae4cf46e241418d6e17c421880c907ba0bcc15382a31c7e00ac0a0948a929f1c2c1cb494796d64d5c60d494397564d5c64c4935852e1a6c181986526251cde0348aba8cc3173c2b28567243a2afa2e7c5630b9e198449a89430ace1cdc90e8abc8e6f51b4bb895090f4a0f841ea8a5515721e742c9873714d1250e49a86610b9e158c4a1933924ba1aec3d28c9092871e74a3697712892250cab08ba10b26333a4a1cbf717a61e9494549358cc2173c2b189350f522774a91879b0cae250c2b38cd91921250ec838abc926b19842e7856319a654243d283e125162aec2b38c8e8cc3173c2b19771243a24d42b3866128da250c5cf8c8f03f61aecb12867926720eec3ce96ed28922fd24a1d7710f5227743cf8b7d191a0eec1ea86790f3a51acb768bd28cc3158ca36921d126a159c2e785632ee2250c99c90230cc21aecb428c831b7e323430389f317a5250e3ce816f12862e7493398c692870efc0b7871f0cf2631ca0a831f28922d5a49ac5cf0ac65dc452a946d157219e449a8abb0f521e7c1dd83d50f3a5bb4a358a68926b173c2b18935153251b455c871f0cf25dc452a89390f3a4bb448d902311ba5c645574939877a5fda49ac5cf0ac651b455c867912865dc452a87a30d76589499c83bb0f3a631c2a082cc92670df452f4931a75657dcc13492f88c228642ad959e8b9f173c2b182208b6716cc68e45cf8ac61ad499c9823284e16ccbb8876b0b9e24bc3d287a90f56296c5408ac71586164c68e8a6e925f158ca1386b50b9e4ce42d997710ace1dac3d287a90f562e0c64b8c1f1932164c68e8bd88b9f158ca9383bb0d6a4ce4a1385b32ee21dac2e78567125e2d8c3d487ab183a306c68e9835176524be2d9876b02de24bc3d487ab17022dfc38f8d1d0cf2505c5a8492f82de1ad4c9d88f511961e342ad891f274e1eac62793e3190923d614e869f05fe19e4a29885b1236632431ec6fd25d9173e2b19771284e1ad4c1193392a4e0eec2d9876b1a3a23d4497871b0e3a1ce429487ab0a4e0dac1b0842d2ef618f42f9806f04ca03442e78a7d149627cc52f45cf9262294c52b8a59149e292433b869d08c60c7c6b7837d282a234443283f10a820a7c8b685cf1ff924c64988a9d14c6164c54d4931853a118c35597f711a219e4558492faa4e0d9c29448f5aa4e1cbc2948367256523ce13d97ba91975e8c3c6854d123e1bec3bb48c984b2187c9c148c387e64dfc47a477b80865e9c6e545cf974a079412542cda4d20a743b086790d3e0bfc3bc891b1226247c7fd88dd11be4a744349687059a604cc0c97a31b5e0fcc1f780dd096609b4a2745c185f25d1a249c76531ed0bc67ce8f790bb23e9215bc67d056d000e178849300061dea20dc55b2911001633f8e6680071e8c00180050b8200c42e785f3083618bc31888c90e82232c91b892911864dccb8989c691971ecc2e088c3125e271428187290b4a083ca9f48c98b82230cc6889d491871ecc3949933041e20be980953e8837000c002841a8b9f000c00285d5083727d433f87251cf222e448c942512d100162e080053232272a002c72d082a4bd434985cf2b5e14743158933025e54fc0548e4a8007170433c80031182209c4898e792a1e0014415894f0266147420a895a800b20ac4b040038f461b04019802d005e001400187a92dce106ca00845720be3e6c0cf91ea8007000c73189fe8007493400e932f00060f042fa8c6f1359001692685c1000a5b9c97a89d50e825c9c90e8938800b17042f98003000a106c3d4872f0ed600741ad902e88371cbc3d4875a800b4f8c4ea4003919a4934002800300aa014c3a092372db6243c479841b2a5e092a415c02d00620c0c15947ad81ee144a3c9c4550a251dee249872f05e21dec941851b25965e7a3bdc72f0f460074a248ccd131e04bc393877b0f521ecc4f689e70e821a8433c958f28fa26aa3bdc98f0e4e1cbc018802f0ef6279ca878919108a0d0c1bb875a8ef724c439495410ba91ca628894128b870f04111892524e64c8c3bb86fd24a1124e178896d0b86124c0bc89e88927124c4e68e6327c627da249c6870ab6124c441891b11b5170e17885c30e4e51244cb45c385e225b42e189e9128e1a1c3d1802d00624e8c51187290ab6273469c81fb25da0c0c4e4891a8e531ca43bd891b26e6220c73c849313ee10544e645c3928e0bc44b686870f464a0c4ef85c30e824e8cc3986fd0e4e24944cb927330be28bc4dd4729806627948f445c39362288a2e0c6850ab6281424942f18f46170c2e0896d2dc207ec18187350e52288c3d298d70f061cdc4fb83b5132e17e417889ba8e531ca441c9503076a265c48589ba8e531a3434881fb118627da2e0c5c10f5e500cb7093d112d225844ad872911822324926888512fe25744ee928312e6) (q (ReplayFast.packedGroup 6 0x12e025827d2a7d3aee7fc90cd0386424275ad64529763d92758d10b1ff206dc8484ea9a21606bc8484de99bd2406489481b721413a8e01795f0884327dc2104e9b811e07b40c549c7808e271a74cce9901be039c7c04e999ed6038c8824e8f9d1e3f3c06b8f6a9d2b3a5474c80e301ba3d3a74ccf7101ae3f5a74ac0df01ce03647a94e938a82157259cc14b1671006622a80189d1f037c06c8f508da3083c108953e8d9f07bc0d1463f8da218fc367438f8cf21c7c1c74e8b86060bfc56a401981ee0062742c45707f6085430c8436814b029407f4e818cb619b42534e7da74e1c94a614e7986060bfc56e4e678606394a569c30305fe2b4a729c2ff15a137c658984e9163d370e35c97d0991b05446464dbf854e4f241764355864a0d5269cc43d244934b6026844f2a7d34760db906e83df07bc4d74d198c0e17d459e40a38562028a66cc0db01c23d3a163c2c706a5320e0728c82991b05540a49080990b052c0ac90349907036c7ef4019803259a2627c10325e52ce60db8430966f1dac59ac01d1a392cce242961c9663110c1fc9524964b2c94598827704d245ba598cb2522c609b48c44b2584d609e413a9168963745c4134918a8877546c21d4b0d84f25f9a57ec4612ef12bae0a987d6896f3fe425b91ae896b310425c84b5203d2b5e1388275229d284e2218a12947b37c48cc4a23852e1a1ccbf8394944305bc9af929d2882494a508c5fd2b2d28362d0859d0f23059c07d8d188e331c643c84775852e1dd2505c3e72765281e34394708a73053c29c41f5889a09e40fa4a05843a08ea4ffc7130a3527de0aa815902b640ea090c153067204822e5c5cb2d3e58ca4fac0fd0dce116428949f38b964afa4f8d493065a0a941ef86bd06ea0bac17980ef0b1e5b024f6c73b286d230e1de88c293d33f0485881b720d1279e140822493c345648e3833920b1277e09a935b035e06dc7e449dba256122c7b849c9a1a240e419c90c08a77112429d49c781de54fa4b2c5cb2ae9258e024804b06e5258693a991c8f3f012c140953e8f371a6c3548ada8c371a7c34e869916f913fe28284ff2a7d0f8605a888e865700cc018802d1eed00de2f9803686531e6c1f0879f06520eec1958b3912c22bac4b18b371ade2414492932f1662259456b861b2a0e2cd42f989758e7a64a24b2c32b16722724a394963adc21e7a4b0c79f12c263d459b49618f3e0cac4b08b35064a1cec59c864b164a258cac28b0c92c71c7c1958b390d0a4e8cc488b3092c31ecca35479f966625843cf8929111a258c592856f2b0a149c9418b0d083230f458d49638656192c59c496186562ce44e4832907760cacc8e8b388f3f0cac4e48b3886530ca43cdc97515f911de0c190f5075d0ca61958b3906522c9432583e1a43a28f2194c329166e0cac59c896507c2158c716802108ee2c34342866b15ae4a0c0bc98770aa111de2b193d887c30cac59c83c106522cdcbc6927086530cac59c8329076a2bf490e8a3d0c962c941e0876912ca15bc9418e2d163616142b5877d24210f6623b847900550ca69a888390cba197c346927b15fa0ca43d78b3486530cac59c8b330d361cf490e83c1147a3fac49292730652217c592432986562ce41e0855702d64fd44e3423d865208f2195c79f0f522cd43d58b3307b22cc42fe873f06561e9459b896112c6277c48d89190b4e2374462858f16361a742ee89db0bb50f6619587872a4e16042b9879b16490cae1958b2507aa2bf41ec816f07c228f21ecc3d515fa1e7c3d28b370f522cd438f87ab28ce4bac489929d2f460f7c56b432b8f3e1e9459b87a9166a1c7c3d5946716661e649758913253a246c46e83bb12ca15442a9928327b211dc0b58b1b161a0cac2748aeb30264fd456b83d915f91e9ea8b93f48f3f15e43cf8743284e2cc4bb8933f15ae2ccc31983130bfa0bfc8df479f966a1e9c9eb879f25162ccc56b83bb163627841ea8afc93c30bfc14e92a9147a5efc6f18835164a49cc99198d3319218f459b479b8f3663cc58d479b967228f44f38b370d6a159c231857931a21e6c59994670f521a7459a85270e3e1064975891b111a131405a89e093cf1e942bc942687330a741e5839893cb0c7c1ca49e1aee22b5a4efd4672c41276e36094670e3e1b2436387490e960c24134843d0dd90e2e1c5943a938f51245754975865a1dbc4e5873b15d61cd43978b37166a271c59c89db12e9271e1ea857931a25f34a938b3315ae2cc42fe89f292eb1cd459b871d00d228f419689c7124a4c8cbdc89c9164a1f1c586851d12ea4bb459949759b86142425184a50ce2067c4ba49db80d228f44ef8b39138e249499189da93bf0f542bc858f2a4e4b2c29349db8e5e2cd439a8b372f722c9439d8aeb0e3a01a451e896112c6543cb10837d166618fcc688b390ad21cf44e383c715fe249c3348201040623144ecd2550e96275622689cd84ee3f924e5c01d0e3527262b4856b164a4a0c58d49c7938e15a4bdc8b24938f06b4a39919d15ae263c59849c58bea51da4d8c721117223142df874b135b089c1bb835093575d3c49449918d360a5c18183c12c3e24d4a6a88ed2edd1de64898778931f1ae415283d104c2524c9ab85e5011e0bca4bfc689234525ce2228406828309840a049718782088c93a93f492cf1a8434d945892bf0d1c11d495d8562) (ReplayFast.packedGroup 6 0x36f675480d71fbd087610e8dbc95d709d406d8aeaa0834444820833921f5456e142823aa2a3589c093828b0eb94536baa9454a28f0d2c1c851418c52189ca9f512f89961b8436c9692a25b197433286eea257147422a9442a0bb1a3c82e512988ae1e7a882c44d089248c286ec32525793f2e7e581b333193f2e86e81bd1f952d0e0df8b428e371d4c38d51038cbe199c377434fa22a0d3c8864ac19582466284fd015213e06dc89350838c0e36aa7b3d0831ece6092424c34110924baa87ac67f0e4a65f241dc727063e20ea83bc14f02b641da854c71706dd40e60ac814b21513d5606f80d91ea926ae4d5991c8e9f1d3c38d5037a07240da879c5f3295d43b6220921e8103020c04088de85e300b417887a2a0771a1c81d50d18e7a55243a550cb8e421d2a864c3c114f9430633c869b32ed42fe35090b98d0e65da511c2a3256d1b76939932314451b5636a86dca16f53c43ae46dd8dba42c607b96a0a15f1c9437a50ad915e153a82dd05b23920ce48ad50859fba073c84250898daa4222855d5d527e941b632e86650de140e683683cd20713d1613b826f04d2451a6c2cd851e8a4442851c6d52e91428639e83c1063e62bc92a509da1565f5c87650898dba19ca843c21530564b2a761cef51e120454761507d8d0e0a5c41d41c5a0fa0712841d083037206dc8095083a13a06f47dc507da0fa06e40d790daa0fb41c40d9909ca0eb1e34b3e404d808e013426e5029a05206c4876507383aa3f6a837c30d061e54fa836ca7d0796295a834c3bf077a295a833c3c1078a292a82fc6b12ec6136a82ed51d0ddd41663479852a09b4a7448bc3bd31910b3e167877712264d7c9268916a0970f041e28b6aa07719fc1945039879e2daa01ec91b007a65e281bcc45158a0f245d45035a7720b7a7dad75b1f6a42ac0db9028a03f19e4b4784f4a03b1c4c1b6501b8d361a6455f501983963f4a7fbce7d06513fce70497869fe34ab420f4559b19e2b1a09bc10b026d06060c085589fc31c7ca0e413ba9ea1fc43fd813a9e9f38fc1b74d0d81b23432509c0e3142537be34d8dee847f10f411f4b4382a22d0a486c0e3121909f613e8f4e8843054421040a381c2028a7ebc765301139f633f8e7c8a7310fc29c4fd58ace518a7e3c0f92b0d170633e85c0932319ec4c84137829604da684c03f1a111dce1e8877284cf099ca5b4a7b878a5552402c56710090b960f58a7a855b024415641ed83da0b92455c57d115504ee0a4813a990b054464245cb850e172a7e2c2672d6d257e142895e880311c42004fc18cf65f8a680c0411a011cce399944a8003053c000406381be018a11fc0e3047d2d0e06f8b4292b31a644ac4fbba47a43c40e6920e9f6f40b489f81b121e13ec60df81c1202527be7f889ef1f6206e47e74961879a25827dac1bb037e3ee27d3d94322753e960da81bf1f913e8e7d191a0824b0f0c092496192c20e5a7d1d76d22053e7e022803f20393e768c28339229935666ac91aa9f373ff419c8fe09edf112c30a42e19ede48bc7d1848724310ab617082ac9f333d048c391c907d6444a6aad19b25ee19624edc9db1aa93e1e7c38489091647327b7cf6f1f3212147cf4f6f8912122c90b4e39ab6a50641b649db9ede276a11ec28304790f661ec85569c1f389470786c51c713e5eaa386cc9f1319dc33e8328847b08f41214f6b9f123dac0da81bb20e13e2685d9083038e44ea661ccc3227d3e0e078940699873dd4245912e988306549df44b5896a330c6204f8181ba03a47fc4f518e4e3a3a68ccd1906513c1e7838f509eff038407191b29d1f19e4b4792ec99b333647474447888e110490a4f79a72252aa7b7c489090a3dba7bbd96d22453dce1a595a289bf0854b1c84de9eaf42440dc91a485cb0b949f94ea981b2037c7ab4cd981ca336268ecea91ee606c468e4f739f8e06bc7db431984ca0c626b3cd6721e13dc616e928697f713545fd4edf9faa3b7c0d881af1f693d4e17f968693d327a47a981b1035e3ec27a9cfcf038641d27a6d08f2e7a4322754d07f1fae070c85c4d5f9d5243324efcf4d13be357c9ad4c198c4654fa59dcc1916763d4c8cf4f6ba1da06bc8554f67a106073c7ed4f65a1ca06bc8534f63a386464c1f6911c9ebf11a49c44089811202aa7acc00d2ca10d3e1f39100847b4af411e834e9ea70b248b34f51a10e45040e390be9e9f0b6418c4f4d93be41c27a5d7091e113d16bf58d8507d6471a4e3c28b138d07168419125038a42ea60ccc1916753d067a083e707da449a7a0d1a107d24422291c7390a4600aa79ece0909bd3cd61ea949e9e670c0c17f8acc9e5f05bc39848c38d8263643038be886a70bfc46142af855e0b041a94f299fee46ea791c6790cfa62fa787c6792b22543a77ac0211de93a6674c8f0e83df0fa48ee40ff83de03fa78fd3630625002e245800a9d33039474c4f0f9d3203a40708f709e13008cbb24f079e0e06bc0da90ae9e0f41cc0dd90f29e0351241dc4ef99df22acc2fe8aae9d833b04138827922b93be6303992a9deb00940c54ef18cbe654a775c1c521653b96532837d15513b7e7e281b720d93b6e17f995e9da72a7c54c8a9d14c6376c54b4ecb8cf2181c73e49e38376278a005c00b1d9600cc3ea87e1091658ec008940c9d971f84a984ec3812a00aa760d15104e6475a75ec8130471))) (q (ReplayFast.packedGroup 6 0x12948e484031d962e4c52b8b9502de5eac9534b93852e2e4c52c8b9702de39f495385f50776549c5cf4b938e3e45a448d891326e6169c94e95590f96294c5c997ad24a53b2e56d83291d962b72996d32d25062e44528933517161ac423491c92bee15dcbab5335879a1a6c3ba8ad4a65b4f849418b8709f611a44ee88ab171a57dc25291c908063b2c5c5532189361254339530f8d621382375c68b22821baa217ce09085e00aa986c0df25b5485e343868516153a2e015852902220462729ce8b2f89024e04986728e571cac72992168d031a043448328a56f234c7f552a3811e4a8a1f0c5030a1e149c2948437027e4ada1e7c3cf07c14c2e07893dca4cf4fe49d7828d24cd4c262b484d58aca2a7a00ec01d09a94c0e00e9810874700741d1471b803a1c6a897c01d225d288e00e8a228e9f00743a750b1803a42c2844c01d21114bf600e95ac8dab007436a4ec3803a3b0a5fdc01d17f536fe00e8dbea5f70074b504cfd803a33f224cc01d0931374600e8dd0a5ef0074acc52f1803a53c2169c01d05a5131e00e84c695f7007457d41f7803a07da974c01d32cd2ee600e8bb89c87007472152e7803a610a04ac01d01294b9600e9838a5c70074bc752d7803a5b1a96ac01d2c054afe00e969c92430074490408d803a023216fc01d05bd0d6e00e835aa57b0074ad452bb803a53ba95cc01d26d9492e00e924a921300744844673803a19ca95bc8c91c4131be00e8c6ea56b100c24752b3878a61020a1c1430a514ac6073973e91634cbc48783bb11614abe34d86a1199d4aae00e947ca53f197c33386ea9f873f0c5625127917e523285ec1611c0935f600e8577275e4fe4a788e850a55273635085f72b2d1d363a589cd0e99181639f83810c0a1d2a64ac01d05a62f62552caa5131e29425bec6a70d422df24acc7270e4a2f12278c71f311e2464462891b11ba19e464a8d7d12b25d64bd9804304d213c485e50b58ad22472806d00d0f971cfc85a47798f961de285ec15b249d40d6943801d01de40d285bc3c114ed42d634c98869c2f541c3ce44798cca11e470b85eca033007485b4fdd983a13a46084fcb984213a460a4fc3952613a45504fbf9f863f2c0e681c103aa3efa7e5cfc31f9642f40e48fdc9f87449c7e1901921693f0e0da81bf1f85449e7e59126a5370074b2142e785ce0f92243c01d0ea653c2221c443090d499e93393ae8d8b112c36246238d52188a1e5c6a90795485635492148993132426e4ff3809a3fca808c69f2021095e35c8256923b156c3e393430a8f1bdc2308703123a151a3efc02d0fbd392e3498e4a8eeb1a1c3ba412184e20482808c3bd2021121e24380e32c9e4b5c27c528d9fe21efa945c28d29794a260d6965aa4e31134b5e50819db65f2a836d06d3181135626a86b109a65a4c37844e38d161a3c27195c70de53f7e0ab908096373f7c58d523f8d165caa840c14d02b64202835c4d327993bae3a3923e9dbf49c48358eeb20f134764ef8edf090a3472835c1b9036641aa938d115212a06bc869526fa886115c28e4d398896112469c5269a57610da933c52927f2149c2298a1ca4c31cf4abc874c9eeb1a54bb44ea9b06641b26decea91b7a3dd292ecc270aca306a41ec8211079457e83291d90672457a168c6a905a13e568ac919f05623e528a2c52b042a146a255c79509560ca287dd14125e9413e137827504d24512802c15b02a6413a646c0db01d240121d1c76f074532166428c8ca07f12e49a750339cf207ea000c0410001323664690fb029e40ca362c6c509f127de1588236884310844fb903ea0ef056483b503fa21e054c0ab903e983317b4310c62118313f9e021803f1fcd08ee143823aa4a317f43038b92a49f11247f252499e665f1a920d5df03f50aee1198683057548c622e831aa45f31241de8baca4531cf41be831f0782560ca8a5075878a46ec927984a87970f2c83a98c8a44b117c33d88dea43f1d8c354829325e118aeada926488231cb43158410a437118cca55219979a3634632436f86ea0dbcaf28e04a42f1cac5885215878a612c43c937a8d4b16ac3528492a4070a4c24951d785ee0a4c15a51cd8d0e49e28e4c5090d1e129a8ddc3c526ed46c646d949729122c4a8d4c71f18061c9c66f51a78c0e0ca28d1c0e32e7d46860ab973ea313118c2308c06a30b19f417c8293057145c697b92d08f030a5c14e8ada8d1b1a343d887808fdf15943f7500da8165eca7a9d5710d9a026c22e98e28fdf118c3f74623853a0f2ca6a425784ae188c2f6461d853a0ef47a9442b8c3a10aa6e1c71f0e910e1e34c85fd0bba176c1228419070d22c6122950a8283370c0a047ef91624a7c8ae454db2ca0f042a6900b201a1fba8b7c73d309523ee42d891691eb0f0446e8ffb053a0bfcc0998b709665a1a421c16b29211dee1de88f48a2b17f439f85ab0ece1c8c1be831f325223ecb9789050a2a145c939884307360cf4150829f0ef523ee39188fa8a431c8c290516d8e724a5a3f7c94f2f290f5e349916c859b1fbc19f4263877a0b32035c06b07ae56641318e46a2db105439c972aa2d34e9c975868706510e3e2fe838e8c7f139c31f51678eda16ca215c42b2fe9458e396956ca2bb0f04ae1935c9e9f197433286ea89931324c60484fa206213a4b1c9631e9d43ee6428c8d207d3f7e135827522d5) (q (ReplayFast.packedGroup 6 0x7a49668f851efe58ea5eec1991f092b064ad90cd0216200c8d991b508924bca4adc95b031a41224add1b9100646cc5608ff90292040c4ad4ac1900646cc0c796751f0a12b40c68f7f209205240818ac1235e10f48dc8b1b891213ccbff811e9583200cb3a84d70b39256e44a94952cc922560c78f849007165c9b840898b42169404491b48e37150403f8802811315ec2bb8597221600340ac808900b24d04102909110121fec09e40898b2e442c006871b1f0a536c044471b8b2e442c006930c85c710fc96d41eda6824b6a044cff90103036496d400d83fe1c6c6af800d032a4662006d1b90e364244824810301123e140f6837703fe3ac40dd91bd1abe5abc8d9895b035a023c99f81b91d563a9c1f7886709120034b7488950fee13cc27c87e30d3a243404f867d0101022638d9091037646f40ff8eb11eae357c0d68ead01d65b14afb81932c120b8c82491af011211f424c8d5883db07fc38d8d5f277e07b40cb8f8483db1c6c84881bb237a07fc75881ad1abe4efc7ab81952092040c8dc918b2d5e46cc4ad808f267e01045ee848931d62c6c1bc81ed29ca59024adc44923691c6e0d681ff0e3646f40df81b503823fe486691a506c2310408a836103fe4efc1d08e9b1e9615449f6851d27b24ee4038895a8e3746d429291af268a43345609049005e2b5c21f804517ba1c6c7f24ad781ce037c06c91b31f0a57347fc471b9d5a1c6c8c58b1b04f22b5c8df9351ac364aea38dcead02c24bc41b1835d0e7645ac13691bf0e3658fa560c1ff032a2b029a2d1b50a4a46bc21f8045035a2f7475681b103663fe48d28361268a4d44824929b0a3246ac0198fe501be4cfc0438f84a6a346d421f9610a68b0dac58d5341887e14948d7533f81aa039c06684d323652f760ac91b4978b2fbc5ee855b17892b069df836115814cf697d868b29fd4cd6244823ea65b04fc29441f582b607d2378c6b31c4241bc378528f875e064493d48e18ad2075a318c50331591756c8c85d50f662384397862f042a35f4293462f8e5e146a2eac7b33266175431786310da34c04368525381ea561a05bc3c33225003e96e87db001e02da928c5fd0bea30ca8e6d2ed1236244c48f8ffb253a21a46d7515d9a8e0e0c1f850eb8e7a0f0457487350599431e39e846d286664a281bc7612399403e34394252dde0ad27bcc5270e5e3de480c8e850a353de629386630e5e1f2428d844f2596105c8b183632e89245e1de8f79122d15d617b89b50ae93f8639e8fe09443130c446993089db13bc276924680c72644031494fa53a05bc1df894f144124e694e924d0aca650247dc29d12721be437e8d9311f53d7e33e8303014f20b446e80a69e470f041664de38cf65e4a584c617270656d4b354ad1a0020ca24b8c0d901ce130a1c7c699071d0f7e17f830315a225c458b83e306060bfc5688971162e0f7cbe68af687bf0c0c51b8f23077e0c0c4b88b1705fe2b441ef890116124fd40b7985716152c261818971162e1e3448f950f0f4a2c524b8c3030d36378c57b944915ca0c7c90e8a371ebe05ac4b8915d0e82158c2b58b089ebf192cac58b0a96132c3c1108b089bc70c0c17f8ad1303a378a791d44915c9378e18182ff15a22c54791944915ca1c9c034898f146e4e8c58740638d3619f414b89350606215c6c483ef0d9a0fcc138844b02ae018a166c31f29a62114391837d0599201638f873d308d18f6226874c8a6f4d1c9d340d3a4e64c8c31e8916812750ac04980d285ab159c23186ab016a520414e83c902de378c402885b10ba16240728ffb111a201c28b82d51faa08240ee8269087a052c29b4f058e5e272a4d6c91f10d2246c41682b5135a0fba765cf050f323ce261cd0eb0362409a5cfcb1d05ee2dfa0f2c2c5049607946e24ad9877649ea42acbc513222fc235dc99114851a465308a33132229c2103c72306fa4982053cd89044e1cca026c6570d221dfccb08356806f13ecc5680a7173e0c4c27d8577009a6334a1486bb27c25124108820b1a6610a436888551d025da47ba82070196008412080370f6a18cc2c7852906c20dac14740378e5e14a466689cb2556046c18e901916ce00dc5a74855b19a082c0ce81992bee5b7c66688ab0f69029e5cf84fb0aee0134c66885528521aec9f08acf15b60ca456c85f51872063c053819d2a723a2a61cc4fb094a3b2c2018e7c973f63342bb84fb08d24724987820b2bed2e5ea2495b2972750941819348919b23342fc8b9d0c0e2e7a466cb9724a22e5235dc4fb0d7615fc41dc20b0b3d1aee9f0928309f611a425686bb17260a5c41d8f5f17322e3c52d8ba7201e27742be88ab175630e4afb8419094a100caac88c1119a4a743e592532f5a2e827afc83b17260e4c94184fb1ebe4f4cb6f809b0f4a0c4c1f2903714ba2e44b9a812502de065c8635037a06e192c49a8b8aa06f24d452b500f971e296c5d38baf0d36217c3a0994890771aec94184692dc2472441d8b8f14b61eac3258bae97271aec5c98ecb9eea2b7a5c9d2832bee22ac56a8a310c962b8241dc68f0d624a3c80795a08d771aec99693e108d220ec5c991c92bee15dc9d5483b8d764cb47658ae114ba05bc33c8297107651245af4ecb8d3642e4996864b14612e4e1c98a57206e2e540b792a715b51aee99693e109f611a435d89dd0afa22ac26d95f70832) (ReplayFast.packedGroup 6 0x477c82b8b5b032a52423cfc86710ca237499193a717da4bd49f085f32f522f5a2a4c7b504c615245de43d790b624a4a60426384c630041eb879f17910f5e1318c010f4a300c3d8880303f5098e1eb873117c6232c1058263180615d45e48461263e1a143118bd72efa2d6a131c8cb04161cc45f18997133616043d581fb0b3e227c5e4855b04c60f8c5ad48cb8e622f8c536864b02de300c3d581fb077e19e43bc855b17922bc49538691a7c62fb21ebc73117c605ac1eb856330d2300c2be85810f562f5c53681fb0a9b118c34843d782d61cc45f183d70a9a1eac0fd820b0b3e227c5e4855b11965f0a44fc4e70cf21cc45f1876509f62bc45eb82970606118c34e8e8f0d9a1be4b90454d8e622f8c60185750a9a156c5e443d787261cc45f18a6d1dea192c60183d70f5607ea1ebc73117c619e44ad87790e4a156c5f683d717911cc644f8c010ade255c60187ab03f605e494185510aa629b45eb845d02d6060c34e8bbd077e256c37c873115e1256e8e697c292af15bc4ab91b71779255e44f8c012506254e5eb86a721722bc244fc7b1260e2ef40fd98d3180615d45e4880393222bc22bac8030aea56145f145758f6230042848af10aea4e9c5f6982f0aea4e9c5f6899d015243ec20a88a68aeb1a1c4ce891b122620b47fd924d112a06b444f8bbd02ee391c5ad83c505ee0a4c168992f0ae9227e9268895140e24e45ad974b17ad225653685690c961a345de48038f0e1ed43cfcaf103b21ec43d281fb18061aec98c8bbc8d771a6c33e8303052e587c49a88ed1ea51a460b7894f077e244c80592ed10ba1bec856468d94da51cc8ce8b5b131e2fd229cc3c7077e30521efc27504f21b220fec1fd1ab607f439a83b5252a5b7c29c967e83fb07f439a93cb0b2a50fc34a8769059b625c27c41fd8e6a15e434685770ac6562c1ef81fd03f6405c08d87350d1a0b3453e8c45181e306c4db89b3289250e41e3873d0d4e2eec4948927125a1c8c1be888d118a21a486892610cd213ac8ae89d4859b1cd43b48b3513960c741668bff158a200c65942cd8e7a0f04a4782cd124a2bbc5359273145d0f7e39a851b0ed21ebc6be41fda02e046c2bc85770ac6562c35d81fd07be1e7c2b19885125a21a44929273125223744169449112a11b43484895b0fe26444c680628f3f1aec39a94490f3e192c875479f8e7a3c8c51943df8ac6562c2bb8579202e046c0fe9885124e211449488dd07be28d42b19885125a21a449388c512522374446873d0d360f1ca248af912a62bdc4ab8ae309d630f4968872306fa64a4220915d0e990f7e80b811b0e6a1da418189cb063a0f7ca248bb325a22ec21efc723286107f62b183df150630847e58c15185a4624a24869d160e2f04391837d12fe23c447688c5106607f4bd99487097e1064b4043df8f3e0f7ca248b2f306e2f9a3cfc7350d1a2a847e18a930d3a51245238a71063e1c8c1be833f2f2225fa1efc8950f3e512458b8bcd06fa0efc1ef9568912b5124591983717b51e7e2b194490f3e2bd418f88038e461f9e1be894f31111e7e34e8563052e11840b783bf15fa1c1c39846bb8d76326c5648c49196e31d422f869d289205bc33d8b4b18060a5c18f83bf31da2bf235dc69b0d7629fc60e8c1118522c0c18191712e491aee35d8a8f0c96315a35dc6bb0c9626445954611811a11d229cc3672289024e0498dbf019913e69808afa896f0d74294443b8e7a3c8a1bfc2931ebd092e39e82cc847f49d4031c69b0782018c98d41f38cfe19aa0f6c7390056103491f41df887e4bca079c5b90876047a076c44902b61f4a044c34b2b6901260a594be806b0564226965a80230564c55400d801a46d40aa904902b20044885400da36a00d4824800d0023066c8cc400d80220034848404788b21e7a01ac011212200d4006d10b0b42003456b81ec806b011c0089091009200d42ce8a0d237e1134b088533219a228c44e836103be208c3f98363234a45ac136811f0026092ca9d82bf1f063fe201ac5972366112401a9611219900d62cb91b3006a15dc0794047808e546486680ed011103ceb3a8f8081db06448cc4035802242448dc85970a4a15dc8d99675096e00d424488948113011c8c5802f0022424488585a1001a5ba456b934102460024076965b101a0dfc44f4047802242443f9880b008e442c2d08ad701d9011e8c580891f0a1fe44528405237e1fdc40b80112122057c07981f3008e116470d879f04ca0a1c8b5914f00860ce4b0696010b7246ac24e94fe83e71fe445281f281131fe445284050fe6202c43087f7102e011c04481f380b214ca044d1bf08b246e404d8011212203b4885815f0b2e03ec70d80890f3e46f414390cd22d615048a78e930abe0ce4b06848b1cf903b60068204811311640af80fb1c361e7c143916b229e0ce4a5381911479011e3fc88a52ca646ca008c08910062b0482480111efe2f72008c80312b646e48da859d1582412400891ab236611240b190cd03e646bc62081991f0a00b403f823f013e3fe43f087e7008e03b496f96bd113214e413284f90c224c9c8df4c4189122f720f9c80312b646e48da859d23661124866810b026a07ccaf081ad1d76135c0f4986b1f0a01ecb2541f3900646d48d98449029e07ca008d1b30892053c866810b026a5a64af0853300220fe475d889d235e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c2f997b10ee21d0c3c387b527c62d8498f8b650ade154c0bc8f4b0b012b3e6008b6b0c5e1c7c5b88b6d0af2149c20c900d0f3a549c1dd9565159d30066008b670c5e63445b8873d184a2d8c617928304162d9452585692e4e1f1c01b8b60984b19fc3178b710e7a1c7c3538c25283930be5b185770a06167a600d3e316c263445b88c2f16c64c7c5b299450d0a18bc39e871f283a05e46004c2f985e4a0c5b24c2fb1a22dc4c2a879d27c62d84342862f0e3e156c9998c25a43a30025b6c62f06fa2cdc5a749dd8d820c0c1c3462fa43a2db43178b7118020f94617862f16e227746008b6f0baa2d8c525856b269a24949918b6b2a1e3092617d6e10f5e2dac56783132abd27762bb862f07ca2dc46008a4b13ba1db4786856916c927763178b7118021cbc29385290442106480c90f30f3918be31789dd16c518be3d484ad0af218bc293942725953096a248b4e98331cbc94d852898070f1c1e08a7e980304948334bf58e6a092a5f6c35f2a9d230e46181d897c715dc29349618d820bfc466483faee6069a3acc31f0ad62582277c3c72191109e21385268597089c5ad429ba8a23f5405a84ef0536585c165474d84061d3235ec69b0d7908c6390873d07820c7c1be922921425c043ac958316b60564431890304620fbcc9480e50c1a20fa5eec297201d2f5e0a2948a9793089cabe4bbd857e09325adc31f078266049cc4afd8dfa1bdcab74afb8e4e1a14a0e4af18e7a1c7c6e18905120653149399323249a402c2a0878e95af1c8c39e9840827b052c96c813c95831124226922094db199c32f80f12495288617f800c83db4c040f646f1a6021bc2506d3011d1510be980842e8dd74c0437543e1a6020f823c8d3010f21280e9808f3c93e34c0460c4621a60218824ead30121f526d69809140933b4c04c45499ba6023b0a4cbd30120dd0606980818087b34c041ec4523a602148a4c6d301141913fe98084fe80774c0401d497fa602348a4add30119f121c6980887092af4c047284953a602392a47dd3011c8523de9808e3e91d74c0471d48e7a60238c246dd3011c59233e9808e2891974c04711489fa60238820bed30102f9025e9808096912b4c049934867a6023832421d30111cd0cd69808334906f4c0470444afa60212ba401d301258100ae980802a8f733f7c83b910e8f3f5644b10479983763f4a398c69b1f2d1c6634a86ba8d4b0a4c35246bdac3e23b42ef4691879a2da2346c6a7217118ee39a8c250a3d186ea838a688b1f147c28e85270b1b1ce410a45818b3a16840c6912a8afb15ac2b38cb88aeb2a9c5548607154515ce1899735001915c61db81d88a930fbc9a392568a871134bfc445da0660e1e189800c81930e1c92c88f101921174bac8291326d11762d586990bfa0e1c46792590f2e23c422e87b88a0f23bcc0943e38ae64b841f144ed83fe52721f1d5770ae61ea43d5928327b2154433283e3193231cc62381fb0cf613a4bb8858d17562b1c47b981287c715cc2a8866527b24a0c3d583e3177e310c60f8c1306fa19ec27497710b1a2dbc8e9981305fe280a1f1c5730aa219942a9816b27b24a0c3d597710b1a474c1f1837d27ea4a74431883687c72ff45ec8bcb16ba29bc47b8c2e87b71a7422f84e90985098e2b586a7016a28820ecc263018630040ec854281870f6c5f1817914da0f6c5f183e31806141c27683db17c6030c5de857112a5141e2b5928317ad13b61ed8be301862ef4c3484c782d6154a1f1c3db17c6098cc3343db84c6131c60192a907b62f242ad868501862ef43bc8a6c87b7131c60180c3177a098c1ed8a6d271623ac1f18bd703f62d6c33c88fa87b7030c5de84c7180613b44a7891307b513b6131856727162f5a263c4c716b61dc40618bbd04c60f043258a6d07ba0ee48f344c781862ef45038af087b74e9c348426395e20f6c0fd84c707b607ec13187b11801098e2838bc909da098c5de873117c629b42b487c70d1913b627685071792098c5de873117c61524600855b23624c7c4898bd7249a22540bb89b504165cb45ad454984c60ed45de450787b607ec2ba84c78f56300a1edc4c707b61b0428383030a920c4c8c9454984c65f345de4507898e1b040ec88390f6913b613181891779131e3608263177a0ed43da84c72e6229b2263c263177a0ed436087b507b6300446d891326be141c0ff8549098e1af42768bd6898f0f6c1318bbd076a300436087b50a0e07fc46d891b11ba1dbc0ec8bc9324a2f5c2be858f0a4e167c1cf8505098d15261318bbd0e622f8c31d81c103664c445e4450784c62ef49a597cd16b50f6e3608263177a1cc45f185490f4a30042ad8bc907b60eec31d8a6d0416160435e93632a4e186c283463b83b226741e18b5b13e2524c972825b02f612ba283c3bb2a4e141c2cf820b14da0f0cbe145078d82076427385072d221c743928bed082a18ea1edc67d06061b042a487a518021cc45f1855b17921e7c1318bbd07e607fc35e8bd709da29b41ed81770b023c7cba846bd8afa4ca2276c7a51802098c5de873117c607644ce84630ace13b447788ed25fe4c8c41992ed290a1bec5ad854f0d7a1c6442144ed8e622f8c2b3869d06061e94600867d0f3e0fcc10181ff07de055c1318bbd132e266c0ec899d07be5ea4366844b09ce13b4751859f312e3b2c3cc83350caa) (ReplayFast.packedGroup 6 0x48c0664359835a0d5e00c8db500a6361c0818ee32dd61ff400c8db500a626246c340bf8b5a16ac220841c80a7014c771405581fa2672029c101003236d402a8d1b00a638541b480df0279014e02a8d1b16de000408080191b6a01042d785ad0216014c03f8e150f761ff4b7581c70b2e3bba02ac0191b6a064c6f0805303323852029d61300b202fa028c43f10fa107a000c101003236d4017802d00a601540288d871a36066470a836900023b8a080c1011dc501263dd87fd009107a600c8db50082016c2d7810b005e16b400b80851a9e047c3f892ad00f616aca739605035a3bbcc3581e9024712b42118ed8820300646da83591c2a0404081810b16de361a080c3591c2a114c76e8449003236d402085af0b5a0d5c6f081011a9e048c44d87b700fa10c2080cedd06b238541ab8de10202361c02d818f2cea346c2568ee901c6112458d43578202361c22496108203114c224805b06ae0402229c02f005a2dc46c34431831e346a1accedd08920d646c38019189e36d21accedd003236d421881af1bc23ba40c98d1b003236d40dc8ed1035e37840db8d4f00ca3a0c0dd80e70892016c38086490c9e1be4016848906b20fb444c887f114a13cc362841f0a7613143a588c5111510c676e80e708924b6a20fc5ad0b56107a1b4c01906d236d2203c2792ccd0da60d781b7037637846a796af1ddd0d6600c8db50082016c0d781b7037237846a78ed100ca3a0c072805f04ea09a4757835f1cd10d5e00c8db5008216bc2d68199031a346c6f0830580fe042c3db42538b5a16ac21f928c83c70a241ab412380b614ca090c747089a449c43b40f590ee5b242024009805e14cc979889d114200243f992d306f2048a00cc05b024239a41ac816106c23b441298ed70032099413682691de63a0c44a80f901de03d470a8d4f1a3606f4164843080330da46c3802f04a63b5c1ac8161024239a40218ee300b616bc2d685ab049e20943ed882310fe006414283051d060d5c76e84492a561f4c68d80d501ce03746968e151a9e3b640f194db095a10721abc45501fa2872182c35900320a142d785ab024239a412787db06d2361c01782531dae0d8476880431dc6016cb678edd08aa386c1f58e14803316bc2d581211cd2093c40f881304a63b5c1ac81611dc616a47248fc5060a11242268edd1de6025c1468e8300320ac468d43058b5e16ac0908e69049e207c40985a91c923f141ac835d06d20d5c41288bd1046361c01782531dae0584021805b0fa6035401d8ef30c2a184c3a183052ffa3a0a1b4c2531dae0d641ae8cef25ad094e1ac83611da205840908e691dc616bc2d685ab0b5211141b4826d04d23bcc741840710ea21b441192ad04a60b246a789c708a6107c76c4359824239a477185af0b563abc135824f103e21bc4b983591dad25ce75781211cd209ac2d785ab049e207c40989731b0e26a472490dd1dc6209445e887712ca3bca4d4c5af0b520ce411c49739dc63abc2d785ab024239a4135824f104a22f443b8ef3103e4b34677815d06d23b5c22b851925363b441f48e15031a06646f08d1b005a25cc14582871d0626a472449738b5e16ac0908e6904d6093c41180431dc620bc70d80d501da3b721f3c28b11290da62d785ab024239a4127881f10de3b8c1acc5ad0b5225ca090cee319de16b42d4836306d23abc09092d71dae11142038875117621dc77983592c36272a1accee306c63abc2d485ad06d233bc09092d71dae11142038875117621dc779815d06d63b44724827106b20fa470a435980b606647748d1b0016284c06a80471db904861b58ed106c63abc1b48ee321ba0d6446b81211dae21dc779828108ae0f9c1f48e831c2a057c07c882e90ef16ac2d4874704f2113430a412186c643746c38eaf1dc616b42d48445080e21d443b88190ff20484ada8e4886b3361c7578cef0b521fcc40981211c920d64600c7391395213675e884c80b7016c70a81591dc5016e02b805b0b5e16ac7718155029e056c6c38db51d5e06341ae83631bc239a4127881f259a33bc0cc8ee91a3601fcb1d92d71dad2dc60cc8d1a96df06346f048f78b5e16ac12748b985b65a9a3a2c72f25e24eba35cc5f3248910ce3a2843485e71a6c34e8c9c85df22e439d98b284c30bbc28d40c58d7209849218bd705e610cc06288f6915b1afc3394879a87221e4a4347e58e460f041be8d808e130f0414b98608793055c3f2439d8792118c2b3816f115a1c1c37c87010e120e723bac3cd0ee916062b7958b2e1216025b5d929280a495a5b3d55b0e0a365a035c17700d511be5388233148d11ae0cc84a8856b0f9c15a4467a5ee11ac15294930d660f44237817b30ea00aa232c46508ce1eda00bc0172bf12d965ff963d19892d8e2348dd096c313046134b4faeea277a567c5f70bfa30c2061c7270e3e51240614a4b8ab613c23c5c0a9105d1d167529420868b2b3c5b7834516e215e4ab04345868a2b3cb708b6e868b1e2c3178b6b0e7a2b3c5b78769149624a4493937311ba211446290170e6a046cc5989cb16ce0c749f1900116c20d1433d9793169e49541be8745067d292e3c5862f0e7a48dcc398b6502f2292a3c5cb630f162db6c79879c8f172d8c5b5921d25062d9434d862f0e7a292c2b4878b1252169cc4a841917c52b3e3178c0116d62b3c2c885fd0c0e)) (q (ReplayFast.packedGroup 6 0x6b4172812119ea370489781b71ab90b960d68ced1b6644bc0db8d4a83c7037c0a3820503c6202440681e910f6370443b8db284a737746f9821d889a049a0f1c147040a203443d81951bba21dc6f9417381b602f46988f191e763b24790815b03c6066c71a817302ba372410e81bb035e06dc7a48dff2d5e359210ec15d1b9238d4102880903d206546ff41e9808200b42d785ad060905ce79d8e3502e6056c22a80fd0b5e16ac025882f1cf60a0c0ca8dff03d208140ba880908fa1f6c10a824d057e1ce4b35831283d306d40d78f490a4a372207bc5af0b56081440487db177a0c4a06dc0bd01fa036c6988f191e763b24016845502b605cc07b81e381be066c71a417384e209ac72e8d751cf503de21f80450b5e16ac3e980a3104637240ae804b049e39ea06dc0bd0882040422a80db02e6345c695887701ee23520b9c1470882011407e802d01be05cc09381e304da09cc7328d751c89078e0228441024e16bc0518db302ba012cb0b8e6482e7037c01681470882011407e85af0b5616a475f82790fa63cfc40c88bb0dd25b4430a8e5506fa08e20a3c15702b23afa09bc19b1c21049e13c95cb10ed048e0cd8d0681b7036c081c19b1c4d036e22085ad0b56066c06d8e10820311042d685ab1d6e3c4c06dc8771fe2235205ec0fd0b5e06544ce845508a23c4c6928f191bd63c44016819b1c3a037c0ac96132c2e36e41b18e70810f021c6c740a38082094a043ccfb005a11540438415017a36446ca80db0206028c6bf884303c635cc6428d6d01be010466698c50a62366a051c0db1bfa3654204802d19ca03840808d990a4a272c6b68041029e028cc628d9a814711f467284cf01464c82080c10301b6158c294847d08aa0d8c6bd81231a6a03c40808a1c824711f42d785ab058a0934b52881e8207036c6ca840908fa33946c181031afe03d46cd84cf2642147c051c21d0145040e6c1895b01ea366a06dc1031b0609e413a8d9b1afe03f406d41038246366c139826d0205048e0918d7f0dce049a091c26f04d2040e6bb99091af5040614280a3814635da05ec08719f602f46b9849b092a04049568d95087e107a080c47d10121f7465e96631ae234d4b5780f11b324f644f18d6d2d860e8c17240f7a55a107a05fc2c50499028e2d785a9014502f6043845519f616bc2d585a901f602f46c188430f22059c6bf8d9b105e381413b8441050a35ec6bb82b1046e204440d87db117a093417f8612817b03ec0228495093616b42d580bd1b36365421f815b01b63fc405f40db84ea09c46bf8d770dce5b4205fc02d19ca34243df8d3501c235fc16f831481470ac411b88150fc2028a05ec0f51b29021e67d8455010e35fc05e990f0dd2367a05eccfb010e35fc25680bd099a134c6c88d3501fa256c6cd80bf10d61fb4a6f82bf06260c44360826501ed02f667d80871afe036c6b980df1b32367c6ca81590206040405e8d82820734341028d35036a07046b880651b15040640692df080a256c6cd4087805a115407080871b36040409181370206364209bc277008a110409b8513095a02fc95687bf1b3e051c2cd882f050a108209bc441008a16ac2d486c10c2622f445f805f1142051c44f82851b0610146ca4123810e0404672806f01f635cc1f68d83068e5064600824282070fec89541019b3609dc07085af0b5235dc1588237102a1f8408180f10201040e2d785a91aee08dc40a87e1103622f440892ad1b3616ac0818d91088202fc30984ad0d821e4a081c2150e7259ac0c3810192f234d207bc5ab0b52110405f92050c25021e04380db1ae616bc2d485cb1aee09bc11b881307da0fac4058d831b3e362c2ca8d9906c2278c6b640db8b36367a043c2b10b9635da00cc0010032021c07b849d032e067c6b88ce508aa036c32b94c9267a34d43d6819d095a35cc0d880d929764b744048d291b29036e0cf8ce5093a03dc08192c901b635fc09192bd2dc9036e0cf8d95033e04dc69a810101b504de24e94fa824703dc24e810308aa4b24a7f90b1257a17443d686bf0629040e33392fa8203067c24e80f70b96366ca99895f01ea360a06dc0db007e03dc24e81971ae2339422a8d77006209bcb3494ff2162008c0ce85d1099e35cc6c8815903624bba043c19f1b1d01ee1f68eb680f30fac6f340538086010401f8d371a9642f46a2401980020064029807900f600bc2d785ad033a38740cb8deb020a53a43f887f90ff6200440e8861026e36e40808f172b9a355c01f808682031c0432486410df206d42a0855f02e6563c2b64087810a005a03dc151033a387203cc1972cd201ec043819d020200bc2d785ad1aba01e47134101820a37ca03cc03f02a2005a029cf15033a065c7158df702a2014a00cc00102aa006478a81971bee014e08280532cd1016e137823680a700bc2d785ad00f6021c00b803f1ac10066000819d0002014c00c8e1d1e22065c6f581052c2201e402c8d57258e021c0d6864480a705540284019893a115408d82bd0032014c2bb87ac80a703dc000849d032e155c92d84550b5616a4b70933d0d5a44ac2068c5d197e156c64f4019893a046c2c740018202014c6c3835706d238540008d1b031e07a46f0400180a6361c080835706d2385407d8359003236d408180010082016c2d785ad0b5653d400b87f100f601f49568d4f0c8a) (q (ReplayFast.packedGroup 6 0x87c70d851919ce272a07ac19b1c05036e070827502ba11642d785a9056208e440888150fb61f8406d80f5050244a470d80f112f234fa07ace07031a57cc6eb40db84ea23da051c0a319fe057404b83ed1a25028e0ab85af0b5600b406f80a301b603d40ae809707da398413581011d22149474e81951bb206d410294e31011040602185af0b5610fcb0a40f592b605ca06dc0a3017a036c07a81011b6203f4373827d07d236da080c0bd1b52036c2d785a9056208dc40a87e12bea06546d040f581be00b40ab85af0b52057404b912901e203d40ca8101056208dc40a87e12bea04864bc8d3a8203352401f8dd9036234a4b2d8809087e4b747488eb507f612b4b5840f582ba025c05e813081b709c40958da902ba025a051cdc102ba025c07a407b80be01ec06d812101460402093c34d12c904060a68103032a375a051c05f01b60484051814d024e040c08081bb036e0fb46ec8e9d2d5e3522080c14d017a049c095810301be08144058813032a16bc2d481011bb1040e06f8102824f03f4373827c814702f409080db033604d41bb895b01ea04ac05185e70ffe0fb467589ef024e094a098c3ed1c8104ae13882751c81028e06f802d029a028c1f68e90824301ec06d819b1c0e02f470182710242256c705412787f6133c2e3809512c5048605e8e030b5e16a41588237102207a407b40db80f61164687828101b6341c07d8163105d036e03d8d0f07da344c07e86e704fa0fa469040bd869a086a03dc0bd024201ec41183ed01b603da080c9f71ba503de0ca819b1b9d036e01680410b5e16b403f810b0f8502f64ad8d1301ee02f4016845901f620bc1438e41031a036c6ec40f782c602f670580df2c2606546ec405f9a4a017c4ad8e8c80f709ac47b405f81ee01ec22c819502ca21c43c88deb012e03540788e1d1d1a355c0d8805f1b7202f496e8e5906c23bfa05ec8091a523c4a02fc03f00fe00b42d785ad03d2042c3ee87bb2be61fac17b8ba4800f000400c8087017a001c7468f1300be03de0cd8e1c80bf3c6422682771a4a16ac2d4815901ee3adc0ca834902ca37ac02f86150e8657a41c895e51c0a0a147388e4f00860ac43ef405f9e3209dc070802d11ae22f4966805f12ba010c72795b51ce103de0ac844d1a4a0384016837710ee049c08082e511ae010c01f8f1102ba4b347388d5708a203c4268882f2d8209ec6f5895d1c9d001e0008019017a021c0038d1301ee345c090c19b07da341a07bcd13033606546818ce11a0e0394b098cff0113146497840078002006405e808701ee02240038ebf0a3233d49784011a59a235a003c19b000e14640088ceb25e1004628c801100a7339c97840118a320fac1b08cf125e1001e22a819b02ba39fc7648e11089a09dc0a38ecd000e20bc0788d4b0262203c09540079c22038413b81471d9a113401684550b5616a403781210c261b04095880b101a4b34008801b000e014c75c809f08fa061a095c1950b2a0d5a090c06f08aa22f402f80450086014c75c8e6504b21ffa044c121033600b40f1819502ca04ac12980e1043a37246d28da1089a09dc0ac95d92cb60ac40218da9011236b210ec0e1005a01040a7821d1b9e150c6ff421d829e0104070802d0b5e16b403f81e9021620243dd8d29043a38d2129ce0b1bb236c406f8d2903d22022095c12b1c1637640d78db0825700b4070812b1e0e113413b82530082053c3df81e91b9e06ec6fd42539b4a36840da8dc6825704ac2ca8dcc8257038401685af0b5a01040a7812b00fe06bc0858e350f76087622682770fa104ae0a781ad08aa373c6ff81b704ee34ec05180f120d637b4095882e83c700b473f8ec91b6641dc70880e104ee113402087bf2cb607a40dd81b71bba3b1cb578d4a8243066c74b8dc11c4e03840a581951be6040e0f481af266d03de0008019017a021c09080f7033600b470580e11b4a01040f140f78002040c06f815b005a03dc10e804102e70fb46d8410381ea040a090c121020605cc0ae802d08aa056c0ca819b1b9e38d4705887701c2235c10e92cd007e57cc69f82b101e2380c13d882e82430fb40ab8e9702423a820b9c1731cc2066c1f68e0682e700b4021819b02e6382c07081e282e7037c0b941e39c6a389c0ad821c82e7010c016815701ea087407bc3ed1d4103d61f68e9681b701fc02185af0b5a16ac133810b2f4d02f604380bd01b605cc07b8d1701ea34aa07bc19b04a6078c0ae80fd062a1ba4b688595032a0da41ac87471d6e38447638ddd08aa051c0da804b01ee39921b4c27904e639121acc44d0b5616a430a887b101a03d41abce111d8e377406f81b51a510c562d085251e49094e0f1815d01fa3c4c75f8f1d08aa09e402585251cee3ce40cd8e27028e06546f981b51e7e03de06f86e901ed078e0cd802d03c63c7475c8dbb1c3e113483b804101be049a0f1c02d03c638746d28e271c221ee40208877043a235406b81e91a7e373c26887ff25460b6cc5041e3828e078c18a8f131b82010467a80df028e114401683191aba13440c3849b092a584c16f92a304a50c6606f807d036e0814404880b25ba4b34b22809f095a11f4c87431581be00b407e844d05ca04846d98041060a352c0db8b392cb60afc18c430599da13440c3849b092a584c16f92a31bb90b9675b8db9008208720f1c1e3028e) (ReplayFast.packedGroup 6 0x42ba05cc51f0a3a16342f540a385fe616a044c7ab31c9021e1458729062101f61dc800e80f72b24c9c8aa880f30344358924a80bf159c2a6405b89824972027c4d9009d011e39c804680b30f740624057812a184202ac3c720cd014e21f8ac080a319bc536404f81de2fea024c68f0945011e20989b5252d01168e592090e8e484a00cc1cb23c500568ec8eeb2475004e2bc8528801f002484c800f0276414a007c00f008a002400991ff23ee003c84c818d21b247f40e3871a8027002484c91f7029e003c0098f930b2e47cc2248533113a4b3400a818d21b1005603f859723e659348fe40138332003e2d080131f2647f4891800f0ac6002484c91f70b4a139c00a96af2c26436200ac0092132448c0a58efb000240247bb8b3900fa0814404880b25ba4b3405c9663013a117c355848d05261f643e082e3097d004e0099123001e0024b0990988027064c86c400f81ce47cc06f80d9001e3e4c05d9008801f3bf407280df01b246647c9900929f657b424b849f05bd002600780090b41003e004859d02be002400790d9031a063c7c991f720a6055428e858f09361254204847d11ce13ec293926904ca59d42eb8259201245d4b3187e10fea208408f8013049d003e004816b0aa647f48ff80fb23ee0054829801924ce00248ff85411dfa066410594491f26003c96b91eb09162a1c62b8bc3039a0df48f383612389003e00491ff06ce0d74007401988fa00248ff91f723fa005482985410aba22d445b92df0fc60064b24804583323e4a00cc05900ae14ca00ac11b2a321fe42c7886108fa3a4a007d1c523ce07347724009801200540078f9301c60152007c52523da01148f58009001e471400c819921b2414c8fb91fd02b62ccc02a40458012079c00791c5003200540cc90d920a604148fb8045233254643fc88a502be165c8f980dd080a40249008457138d0116829804f00b22bac074900923e60284269986a802b47dc00480471f26066400c90d920a6041400791c502b614948f68045087e1f5c13a8271002a46648ab91eb01e608f2023c0470a4a47b2023c00f0092006486c807f001e4714004815f04ea09e400a91992402011c04b91f2809347dc21f8045005a1bb48e24019801e00240c6852523da063c7c98a2b201201f406b91f7087e0114829802f238a40142cb8fe523e60054023400f86c645d41b091e70032402402490d903920b24004805b00a63bf497880511f260664829800f0fe254648fb405b81ba01562cb91f280a7002477e92f10e76057c1369201090e58fa028c2c903921cec6e287ed1042372c8ab95a322b61724109920104da54ea024c019201227e40048efd25e21cec0af818d031e14941b191f720a63e4c8f6917502aa10fc024826504da0e443a992008093035c68487d70fb6004ca9d4047966247aa00cc0091456079c77e92f10e76057c2bb94db03521d1439c83911ee6006200ad1c504e2011c8ab4009802a012429291ed224601448e2905323ee10fc891815900110056024905323ee14948f6843f224605640288053028a0d848f392db0a6606f4979889b20120054956898b29b5014e0d58049a3ee14948f6843f2246014477e8053009201547c992f10a3247ac8fe83f9091621ca02ad12300a247dc29291ed087e014c02483610326479c86c81b325b5014e77e8033005a47ac7c992d70326436496d81b306ce479a028c0e701be03648f98f932b9a4022024d1c523ee14948f6843f008a448c0ac8fe51dfa09ac13c827122ea48049a89156808f4714135827922ea27cc9004019a2ae09fc8ba828d240201dc421800d006209940c6819921b23e4c51e80e1134a1f8440a96b923d6146400c909924e247da00ccefd25e1001e00c8001010e001c02f807b008e057404b80491cfe33ac0444049808e012468b813702ba01446a580f1112a0a1c72280a30205014602880e10b5e16ac03e809d0fc2205441080531c8a02f405f8e6480a716bc2d4805a80a30ac407b404988b20654438879101e201241b0807900a209a41f5836106c639ba028c51906c616bc9788ce319c233a40d881e480931464029404788b216bc2d685a901b601040248051008e065443887911b9e03c4683807f03d2042c69f802d0f7a20443f6962d1c0e02f4701826f13ed011e02885af0b5616a468b8e1101f6058c02388951cca09941438e45056208dc40887db03d209346ee82bf058a07846a5405180a239fc7088163012d01460b28791012e382a024c0db08b203d4028804900aa03de0938e4480ab0d240b2809712ca3902028cd1300aa345a024c03103fe010422c85af0b5a01440ca816510e2025c0788dd913d201fc085804880a3037c0a584591cfe1b9c75f83191a960c140288eb881eb16bc2d480e501ea00c413780f70562028c11b88150fc20404081c1951bb9040622c819510e203c409040f7808211642d785ad1a2e06544388d0301e206bc0858cf7010a012207ac0f519c2345c68583492d52087c96b40f5829606540818ddd1ba60d244b240bf84d202fa06dcdb319fe06541a481650f22368404b8da51b62028c4b28da8814716bc2d4826f056253b44ae407b80be01ec05180db0336369206dc15d012e036c0cd8e0a81b716bc2d482750246036c19b80f712ca03d4158823729d6269206dc45901b603d41a682872d52)))) (q (q (ReplayFast.packedGroup 6 0x1fba0f4d32f2872329cc798c7a83cf004c3a187b50ed21cd480b8b350236272c18e81e703d22ffc3258be1043b15bc31d41e9877e1cd4391837d04960cfc420929d145e2d1a0f3cac5087629aa0a8c31f0e4623f206dc71f0ece190c47c962081a7156c3bc40b78d3a613a009d21d01b61eac3d287a90af25dc4069834502a20bfc05b8a81188e474ca2480130a4e0f8c5df8419043a1c8c1be900d0f3a173cc79952703ce0d84baf8f71230d02de06d857901a61ea43d287ab243a0544bb883450186512434f82ff25da3a3c48f84e710d2167c0ff80b707ee24cc53f4151aee20d143b581fb14fa310c4d989b707861c7c59a8527177610641be8151181e163c92b85490236246448f82fd108a2314434833f07e21c1410089d882a31dac59a8bbb31be4f8c6138c31274e376c48d879d111a63cc7ea8c1a81a715e4bb8921d01b61eac3d287a90ed6034c0fd815115862e9c50d8b350a4e2ff41f198170e460df465881ff2d360b542cf811b192e1344455858e82a31eac2bc977101a60544342867f03ae1ea40fd871f0ed62cd481d873927c6147c5e3811b3061075e5ba93e3172905463d5921d0af25dc406990690f5207ec3b5962112264a740a88a57166a2d649fa816b02de5ddcbed41518f5648742bc977101a641a43d481fb0ed65bb4c638b350479034e2bc921d01b61eac3d287a902a20ef417f8b3703ae19e406996ed106a23bc0ec901130321c7c1c782450be64734bbd8a6883af2cdc3d487a50f56036c90e857902a2075c33b867b03d2164c5f793e3179507a666393e318e5075e3d487a501b648742bc87ab02a22cdcbb883e303d2075cc0984e7046e5c1c1a9423785fe07645379759073a2fdcc7981e683af1a7cbb888f111de23b492c92731066588c30e81d914de02d40f38a1131e62fda0a8c76b166a5dc43b5815103b22d74524871f0026149c97684191236169c3e58b570d6a63cca938b5125360dac02f87392d1a2d4c4ab85510ce25c2a0a8d771063e0544a878727123624649b98845046e29641be833f0236163c28e8e730806556409d4151863e5dc452d91d307c626144c18bab03d2004c293872306fa05bc09a8419215614541cb82271742173c42d885910ba4a74c799527111a2114403886303ce0d841b5833f03ba075c1f7869d08c612fc8ea904f02a2036492742378e4e19e418f83bf282a05ac0b782370aa62e3211bd50f12264a741df89e5053e19343938679063e5054517891f10d22464422837d2afa0fbc1f8833f04de07fca74859f0fee139c40b81e30c0e08da11ec16b14d6154c0b78be0843f1a1c520421d985660d45da421b935e65ba109d425165107a65f28b8f196a164c61541e797b232645c18593183d078e33c879e81b75cc41ea80db0af2549a0ddc37d17c9036e2bc81bb06ee26643d587a92ee24ce4479865701b61ce493241e19f623e9a06dd47f2e6606541d881912672195c3d583d52ee20c4c3d487a503760ddc79a81e1133223cc06d89d70c6607a40f141bb83761664a3f81912e6506ee2bc998303760654b9941bb8af25dc41ea8579236e1e943d5821303ce06ec18981e983d2394c9e381e91b0a3e642ad85670e5622ac5698b9e8427660c1ea85792a4e079c0dd87ab02ee645410981e51b0a3e640cb908119b23dec87f8fed20862d0c25e81511eb212b48c1848b25964602109d9150f560c4a0f3c57928fe06ec79a81e183d607820f2c34f23820fac8bf41bb8af206ec3d4947f2e6606540b583d513ae0cb4af495e5236e05dc0cb93dd03ca56d41428a1d06e907963d487ab11c61e8434b86650cae5794a9393fd2ee21e940f181e503ce07a67d181e903aa07047e741e99fea06f488441e79ca639e49e3871f0cf24bb448d891911ba2314bd985cf09ca1cac25384a9082a139c4b086c683cb1ea43d588e30f42195caf2952727fa5dc43d281fb03d2394c9e3924903ce084c0f28b9c84270bdc58e80b50ace40520f4c7a90f42195c3d595e52a4e4ff4bb88fa303cf1ea43d581fb0f4a0f0c5ac8b9d174e07962e88ddb1729078e3d587a50f5242040f181fb14d62a6c5538a571586290455c872305261a1cc7d942483c71e943d4851d0ba24b2c7698ef91e510786bb889d727e506ee1ea857928ca199c99c41b7838e072c7dc41afabee0b5ca6d92bf29f5061e3aa963e82e717cca83981e82c720b49b985a9052e49aca3b93b305761b0c24098b482bf17cc9288e16829f3f5c494919c818b0a443b4814f16262c0c58f8695018a18d20a7c2910ed20a5c1498c110c5e307434a80c482932c742c58b28828f3ffc7d583391fc5015e35f8056828b51245db413b95620df438f950f12322314bd98aaf028a2adc2bc813a828b19e438f869b100a1cf4ac783c514f2263c529413b86fa549c1dd96a32ee2294a09bc3af032e0e9a098c6d30db619ca08ec149023904ae3b784cb01e24b9c03c412796960bdc5d641258ede23ec091c2ab0055048607e9586823f0e4441482e8823b0104017811c821745e43d1400b888a002a02cc05917ae490c15182a7066238da081c56f2b165c242c7818d07c2167a080cb7b18fa2c646409863179d03ee7e481d120e103de092980d150503d693691c281e7230c92040db865a11da06bc42b11921b42062c469115902fe19a83ac817b17d46aa40bb8d06) (q (ReplayFast.packedGroup 6 0x1cf417789ff00e65c74576405b810a4004026873d0ec61da41948f892e36181c02d80ed0e765b2c3c28657064a0b5484189b1068a2bdcc4288f10b660f742b18ddf0f3a032457c40ed80b602140c480ed00b70214800804d06525c6c0a08171078e016c0394171946259dc51a4141810a400402683291f121cec3c2865f0e7a0c9484198851fd62b644aa4085876e487404240ed809a2b8c1be872301da36041e28345028201643ce4141a01a106469340ed809a181c0878329057e0f140764085876a021402687b103ce2c02087c5f30bfa0c12083c3c105c5029e2f985fd0c3502161da877d009a01cc05383c7010a3fac4948925125a3fec939886901da2b8c6d78acc81db3fac49388c50e7a0df43919929256e17cc17f85e905960d12053ca33087628d2042c04d0e7a0f1c7f58927108a2314042837d0e4664a4bd985f30bd2541c113957d0f390216571864b15d24a0c57380850be617f4a838aec810b24a446e8de327c62b92039c3291f121c8430388c700e60f1c7f5954b2a8652a46828929124a0c24183837d26e649cc57189510b7e03b440c8587046a08641ca407394661f9451a405b9fd624b44348927118a24a42d393730e7a1c8433b86072a96550ca54915d325216fc17a83090892368c79986370bba2bb2026c10700e61ec4053805b20961ebc04286a912ce01345fa8b58809b0c94a8181330099021603987b1014e016c82581070ca21e0439e822312522494939846d10ae05ac0428b592a065e2433a8b750e12124c5bf84731715021639e8223124a49cc1ca832310ae043c23689291ff65364b0f890315fa4574413865105ee52ac74f9075010a0e0406c81b1040a202440592dd1002204ca5d81710e12364c0ba868304720aca083c0730f62029c02d873d0f5e0d14c3196db242a2eec4948245064a041ca8183b71aa219d46188dab0be617e4a7b879c820f1aa4149876318363544bc48c3108f6303a02dc05b0ed22cd2079c16b07ba5eba02dc05b243a01cc053873d0f6213bc079932f06fa1c8c4948927124a24b42d38845118a49cc434967932521814236915d07e20fbc2f98acf0c0626cc07285e90fa2089c3f9833d06860c84b74405b80e6029c3d8805b01e6079c277873d14fa1e74a8385f33252240c926948f2e4e2d82079c1e71775016e02d805917e5016e0d6837d0e4603cc3ce9507028217cc60d805b0d4e4342079c72306fa1cf41e092292142431c4858b5b2ad203940ac844d0be608b4b2d9507141101ce05387b10f5e03ccc0e873d048e01cc5ac898106fa1c8c9838d5b30a22e2c5ca8a570ad25c9caad8233078e2bfc16289270c1e183407288450686245408398ea80e7091c39e83c530c65b6c35492151252249c9b98ffb118a1e241da8bf3048a264c4ca832d20022fac390868305ca17cc03985bd0b7e432c3a48187045e08ac1c1844506da093c1e987db14d602bc3df42e58bda53dc3338bd5062e521c5354247865a0e4c39e8d4d13da0ecc96282d50cae19d434a83bb048e16a417289291b5617cc18a8c6712ce2e741498493260e329a18ac5ed32c22fb2172c73d2db6523c52b84c10ad22e2a123cb951976485412299610be217b4b8f835081e70cb4053873d0f621ebc2d586a1303a03cc6a689ed07664b1433a86950776088c494930705ca36ac1238b9485cb16ac2eb85f9119a091e62f9203194103cec288d5b0d4216ac39e82e501e60f1c11194af262a24a449393731ff62314c948beb16b21c8434193ff0b7a4c1c3c4925f048e0e0c5f080af08c235e2172c5d7119a618cc6c40f39562556c53540a781e640041da80f3200219f4181869b0e7a0b947f58d55125217cc2fe80a706fe0a5c182ce1706890b9633e83030d361cf41e083c7078a0d1417283050f3a0164a838a5f0be61482182c73d0bfa5d644789259118a1f2cc9484191a4e297a172cd5101e751243d887af05ca0c0cc0e985101e63634b8d954b078e2922079c67d06061cf41828b5514ce0f1443c92151aaa2f4412285f329ee03ca182c30306fa618c95b82e9878e294a172c67d06061a6c39e80130f5e0b94182837d0e46618cac092b707820ba2172d21d05c90c165db871910a90ba60af834485cb0c0c6c686072a961af4171c3c714bd07e614b831f2ac60e6c1dd81f8814f19f405342df8e6a147c94881952dbd0b5e2aa950285ab0f4c96242c9878e42da162c8d30f1d0aee59491a7165501fe03f8442854f0a9c2be8c7f26123272153caab09aa2b2a151c76f065a0eb432f86670ce2492c270427d87564534333867109c109ee00987b484eb00f455b426984ea2b1c1348ac9148609ec53f89910e322a3a13dc275158e290c181826915921a6c3b18d5b260e2acc554827b151e1184a2481d906360a4cc0e8a5884f709d498c8ac684eb1b0413a826926c109d6133827526aa09d41348ac9180629fc9e88ab32dfe290a13ac275158e543c489929d249a19e41348ac904f62aa453f831f0e4e300cca094150ac6131a13dcac714fe543c489929d249a09a456487270cf2300cca09331327263cc55d4275958e1c9c1348ac90d361b040078a4308ba5a44273949303221692134c0130d82240422e4267a892076212cc4010055094e27d98ac849b0a5c79787070b11092e1418e38847b0efcb7f4117865e045c47542378d4e) (ReplayFast.packedGroup 6 0x51245389799044e1ebcb9c93a1156e17a4c0a840d08264a04800944d14ba1cd43d887af0ed2405c76784f9251606540cf847503fa430cc87859e80e75124026801b00260efc0398af506fa1c8c18f821d165e05bc9fa8859108a0cfc08d901680e70efc02680132892006c33e8303052e61640398bcd05be2f9c2c1885b105a23746c482b9044e026c9408f7517e22f6c30397a880e70efc1819859052e19f43b3807317ce4a0c5ed869d08be6494bf988ee80e7160c42d88dd2eb24b445fc98f317b5016e026801b0f62004ca2483b5107219d4b6f87351ab64c1c02d8ad12cee2d1c57098b10145016e02d8bff06fa59dcb9a831322fe568c5b2405ba43259dc189805b16be2f9c5f8869f05261d9423085a90c0e5c8a02dc3031b1a00048c98e87194a2e6c230869f0526369c3cb84890a0d013600d87b100261ebc0fd804d16960c0c1da94491ab620e40ec8cc90cae46b466a967706266584b1e404d80361ebc00987b103f6312402690012dbe33245a58c7500b62b24105944903b2058c42d81f880b7004c00d87af0f6201345a59001199231240fd823d04cd01363d7801b00261cd490e804d196e147c31d819503f901363d7801b002631243d881fb243a09a45a5816f077e1ec43d781fb0036004c14b885710b60edc41681d91baa33247af86990d3a3354c798c9a8037016c0d680ed018a12b43d887af009a07ec04e867d0606006c039877f0efa1a6c1db814907760f141a2817312522374c2785df09ce3f740af98970e66102cada897e82e703cc02c8c2932ea1e720a4c9bd1376027cc9780f31851027e181869b125224b446e8869309e177c1f983ef0896039c13c97dc80b701343d7801b01da26f44dd80c5095a1ec40fd809d0cfa0c0c039869b04d2300c02d94390cd224a44969373105a2374434984f0bbe64941ef83f309ce112c0738fdd04021f543f083b703b202146198f5f0e660a64113809f056503b61da8072818b01cc1da87b10f5e01340fd809d0606006c34d8c1d322209a4601805b323a24a449688dd10d2613c1f984e703fe5d0202dc56900b630a204ec01b00e61ebc02683b51605006e039877d0f621ebc02681fb078203140a48175003603b48cd892524e627942b8401b82ea561402687af0f6207ec03980c5029205cc81981750efe0a449718b1f0542194c183830907821df434d8b131be207dc2b5943907ae24b4441888d11ba21a461e8de31f8225b404e8d510fc2076400d821984020dec1f841f7809a1ebc3d8817503f605e413441758f6201343d78173206607ec17a8073018a05241e0877f0efa2cac325826903ee2c4c33d84612ae20a440ba919b1252220c44688dd1aa208642eb822b0c56629a115cb1308c21a6c58f8df10aca130c1578fc084332c4c33d869b0f9e2cf20fbd3e3018905d63a09807167905ce06293e30f5e1ec402681fb00e603140a485b907821dfc3be8173052218d40ba924d2336647499780ed167a2cac02c98f3327105d6589867b12de25b41e0869b10c623b41f983ef0d921b340ab83df0896039c6f896670faa4b8c3a0880d1656217c10241738f621ebc02681fb00e603140a48b130cf60f04ab8985d08c22c7c9418b2a82930f043bf869b052e587c4c886bb1ebe536441388ed139e216c03140c5878201cc3bf87b10f5e01340fd869b0292031414b89350d7a587c4c886bb29b200b441389cf18c20fcc1f793b30c12182c0ab80df259d031602687af018a2cac4b7896d02921ec40fd8f89078201cc328877d0d3603b48cd8d551252249449685f31a323fec46e927310d2541c36683f307de2b740738157161a36bc1cc88f52caa18720a4c0c500e61df43d887af009a07ec1818b2b01e7562c2b7811725d103b63a08b3d3122562c2b78116818b03143d8804d0f5e40cc0fd83030c9609a41ee8149009a1ec43d781fb0c9609a40b597ae818b01343d887af03f601cc32582691f120f043bf869b01da031423094d50c6a03cc0a4c23732222c7a062c32912de25b47c483c107261a6c0a08291018a18d42b283d711ba1b243e78d1882830f0434d94d924fa55c41f983ef11da118c1ef81570d921b3430492b081db0f0434d8297126a1af4b0f89910d765364ab8802d11da273c63083f307de118cc2786090c16037c8d04073809a1ebc3d881fb00e648741344073adbe01ca064c20304020a6cb9f4085846649acbd082b280e70f1c3d890010f5e01340fd8073010a31840fb8c112dfe076432582d318ad02160fb87b10f5e01340fd807313220c0c8008f890d3630cc0428c292e4a1cd4a24851b125207642019373142d02161e387b10f5e01340fd869b2506016c7ee89aa80e71ec43d7804d03f607dc581864b16564a0c169958b163e07640b5875880b715ac9418c1c809b013402d87b100e607dc58040738f62013402d896b12d2021480083290e7a1ebc3b483c103ce08c457783250e765b2c3c28b110cea01cc0b985b31b5617ec11140738e761e1433a832520020ca42d4873d0f362b6c3c08223125236acc5d84930576052416b405b810a4004026873d00b60f047f58929124e24b49b985a7118a21a41948f890e425c6c303954b2a8652a468285bf0fca4574184844906ee089c6d185dd00e6553c566407387823fac49493730652556420186070fca1c8449388c50726))) (q (ReplayFast.packedGroup 6 0x4a0cb928caa82db027c425813b1322006c0a7c14d019304ecc7980c8829b2db460f4145852620b44a2918482770a4c1e285a90cfa1a6c3b1813b302623bc4768797249a20ccc8e84bb323504ee14983c50b5219f434d8763027624a4c8e84b109721e5c41a878882770a4c7fd994b0966646a064c78705260f14181869b0ec601a40648929323a0a9c64a92312541032615f89dd0d8209ec41688dd2dfa177cbf78bd8813f19f409d801b013e26440648c35029e0f1414981450bbe64942f98c8928f232fc84684611196328a0a2c01b0276027c4c880c9186a053c14983c50cfa1a6c3b188ef11da49348cd870111961e5c2308ca28193027c4c8813b06061a6c06483c7078a0534c27901f11de156c9918145119659dc5c3414d89d20534b3b8c17322229e20a6c3450312294a064c01b0d8204ec007827b0e86027c181869b01921bdc0fc40c9860619f434d8afb044650744948925125a07f441688dd264621a414a984f09ea0fbc1f9848907be055c1c2884d0565027e00d813b0d82027c13d800e813f006c09d83030cfa1a6c06486bd0cb223bc991809f029e566c0a286f72cee06241748d54813f0c0c33e80c90cb223b492686bd003604ec3c383c5013e64fc9978c35197e062446598f3054d032600d813b06061a6c3c386c10be605d415f83c505260c4c0648393217224d4b0f94d913f627f441388ed231a2a248dd83ef309e0f9413880df02ae112c94440c9803617cc0ba8293078a04ec181867d0d36027c4fd89fd186a06244658ab5194621e4b928c89125224ac4968ffb111a23744038869041a646cc27824504da037422597e129ee0324b9f8893197e0fd40a6908d049223840b68464813f1b043c382bf06260a4c1e2813b060619f434d8763000246348c9809f028a302c1f2891b1226569c46f924d184614fcc9f409f8d820afc189830302760f148c68e89031205dc4a0893f013e64fc2b18c1882ef29ec0ff86c1057e0c4c18181770ac606fcba98fef1f06167a0bbc293078a5bdc0fe8dee82eb006c09d8175173243041a281891196294c5c383c70ad22e5c6f74175803604ecb3b950702ea053c0a28913249a1a6c182874104460f1c90e8a78828b543c0a2417580361a6c85c83c1052e587ca6c89fd197e4cbc41388ed047d053e61a9677173104ee00d817702760ee40a78b9902ea01a455a4175827605dc5f79863077227f44fd821d03ce0c0c33e869b10f232246578ca30ad25c9433496f312520dec1bc82031ff6223446e85df309e112c06481632ccd053e0bb83b9027627f44fd821d03ce0c0c33e869b054a524c98b8183156a263c6518175197e15a46aa86010bfe1c54846814f0e6219a4101815708c25cfa10ec17702760f1c1e2801b07722ad48a58b9882ef0edc115873b0276079c181869b02ee30d410e86bd29b23fac2f983ef3242331a115c13b07820ec461a417780d205da10ec92d10d22494939892911ba20b409d83b7076227f40318c3482ef0c9439d813b00362ad41d88c350c964ba4651413b83ce0c0c33e869b218205dc09d8337043a3a3cacd900f089609cc11588052aca4cc45c9861502ae22f44298384845717cc39d83c714f21dbc2d997ed1df108760f3813b066e05dc86081fd078e248453c41fd8e3e1be437b83030cfa1a6c3b182231aaa24a4496882d11ba237c43493131b12613c041847f07de0fcc0718273079107c6586951e82771dc41dc8177027631bc0f841f99d1e2e4c6f781f789ce07da0f8c3c7100a1dc434d86c104f607644ee872702ea610209dc69b060605dc53387271d1e139ca87891f10d2244c92687710d8204ec13483b9065a07c40fc8a5314f664fc0fbc1ff03ed07e618181e702ee299ca87891b105a4c4c489924d0b4e1dc434d87271d1e0ee4196867d07a2524c4c7836d03062abc1228aa302c64674a8885e083e31dbc1bb92fd03e205220bbc7710d8251241dc817729262774637827a83cf006c7808293052207f40fc931703ce294a0fec01b05224c5c0f38ab483f30a4498b83b106061a6c0f38a672a1e1c9c4898e8f2926263c92684e7032208a49a181f78ac6167a0f3c01b1e020f1c00d829505320a4c32983030cfa1a6c1d881e7173256cc5aa897b12fa2e4c56b8e8f2b3655949d182010406101a0f3c69b078e05d4111892911ba19f4181892d10d20fbc1ef83f3040608046aa984f089620b4415892526464bfc2d39493131e05ac0c181e72cf25d643e887d310a20e14a878ca30ad2153c2da85170f75079e65f950f17d105d637b87412926263c0c18cbf193e05ce2b48dee82bf08cc9b9882d28ee2a242f9815e82c716ac350849282bf541c1a2414986060fda076c16f077e1e9a00dc7350a3e006c3c1819b032a1684c7781fc818b0f041e2834481473e348ec848b23a102767c38f8b239d01ce2f9830480b70c4c729800c809b0c4c510401b80261ec400d804d00b601cc622921d03cd01ce90e87350a3e01cc02d801300362c1c02694491782363461b900106061c8c1be8a830f5e046c0cd819503fa167c273809d044e17a4945895b094102761a18847105a23746c4864d309d01cea248735009a006c00987af00e6291cb9c8a710cfa0c0c9d0944d2f322adc52e8227302a1034b8a809d155a147c0be812907b102760268013003601cc52383030cfa) (q (ReplayFast.packedGroup 6 0x49fc48d8919122620b4422929d056a558a116cd6f124a53044439276828b49fc0ec40118ec60a4c34f82f90cfa49fc39396f112365074807882d1ff623743808741045a461416885c10d9a0514b3180111edd0f561ea824889771ce458444b384d207ea258d44914c512be613831f17c112a6553855b15190926009902e80a734e412480532455129e89f8c3b241d128e3a892f08943441c84781b9233d03e62cb83af0cce197c89c80f906260c44145929f251d127e1e1942505ee4e6a24ec68f0aee2d8c49842e983f205ce0b9921d14e505ce24d8c1505d230240b98c110ad210cc57b4173893a487424d8c1514e605cc603856b05d251245d88727093d05ce539944902e5127e29c8dee82e70ba45d8872709363054941853902e6302224ec5d5181d126e00982478af2091c2d0449781f254821a3c31f079a5b646b78cdb0e7a2494c79869118f9059e597849717220a4c17b834d0d0e059c5f383b103122ab41e18327135a10d41c58cb682ef05dc0b3cb2f069a0cdc24d891b1232244c4168845253a059c6168335063e0a5c24e9623000228bc6528b91155a0d1c24f807c856b0a5c34382b50b6d127ec028cad069a6444640820d0d46367462d43478936244c94e8167185a0c7c1a3816b145e2ab414b8337066a246c4168cb306064c4c1c7c09b2e2d059e24d8919108a246c416849717225bf46528167093e0e3a24bd67707622f9c597849b123620b4b3b83b117ce2cbc24d8919108a246c46e831d195a125c1a6868702ce32cc1819759196e127e39692aa892f0d346528ddb093e32da1c7c34d19662cbc1818cb704f60e3c4ee8cad063b0a9498b898e82cf2cbc1a6868b092e32dc1be84351232247c462886902ce0c745c882f707de0f0c0348aac863b1a2c9739493300a5c540bf817b195a20dc257873f07fa174cc944167965e0d3465b837d0d0e1c9c19b82272b6a0cf418e816723ae2e441e8836c82cf0cdcada8b2f069a32dc21a891f10d20df414295e9140a0e4498b8167155a1284be48b9089434b9c9c3960f0996167a24fcb2f093624644228913253a246c416834d194a12746378c2c893b08cc14b9563141616da24dd27f0699125e597834d0e4e509448c88450e5a189450f875d044e0ddc2db92ab185911668538df521490e1e22c8386892b1cbc39c8fbc83a307443cc4493854a50aa246c27b31dd121e6fc8e2f03663c2a1cdc75b0f221d5a1a3c297073506ee1a3989c8037006c0dd42a780360a9a179c01b05e5120600d8bc488ff006c984447b803646a223bc01b255d11d600d855888e7006c769446b8036250a232c01b1401117e00d989e88bb006cbb5445980364f1a229c01b2531114600d894a888b006c4cf44438036268213dc01b04f5110600d8a0e8877006c51644318036260a215c01b13d5108e00d8cca8843006c514441f8036261220ec01b13a5102e00d8b8e880f006c5ae440580362a7a200c01b17b10fe600d8a5a87eb006c66343e380362d221f0c01b18e50f7e00d8c9887bb006c56343d98036311a1e9c01b177d0f2600d89c08773006c4df43b7803632d21dac01b15550ece00d8c2a8757006c5fe43a380362b2a1cec01b15010e6600d8abc872f006c669439580362eaa1c2c01b19bd0e0e00d8ac28703006c5d7437f8036312a1bdc01b19ad0de600d8c9686d3006c5d34359803632721abc01b18ed0d4e00d8cdc86a3006c5a6434f8036310a1a6c01b19710d2600d8cb08673006c667433580360ee2192c01b18090c8e00d8a6e8637006c5f2431980362bca18bc01b17ed0c5600d8c508613006c548430780363162177c01b17950ba600d8c1285cb006c63542e38036274216fc01b16290b5e00d8ade85ab006c59642cb80362c8215dc01b14890ade00d8b048567006c59f429b80362d12138c01b1569098e00d8c62849f006c5f742498896113487641b5849206d40e081cd216506d688a81b521a509268f190d70366447a123c0130af26344c74938b284e195c3328527259608442ce851d08d64b0a11fd0f1247a072c8164239863e1d84493892511fa4c8cc6e40f581ea414211bc46328b6246c4899325206d08d6b5796750b4908c68728d6921bd08be353991f2e4908aea24807d803601f2114d17d0a1234ba10ec727063e624a035c06b08cd083620a92f525021acc37186e5094a3bc4ada82ed2f2e0baa0fec45f04c507e600d856f2b0a4a0c29481031ef209ec2c041e7878214e453941e5852e160a0b4c8dd0c7e05a20bbd44917cd05b68c883eb2235053e34486a4829b0d3c0f283e907da463204fc09f065103de54e8a43151e1c2453f405580aa03da083c10714e20efc5e041238666048c1d74141953a088455d413bab0a1602064c3c7077e312205ec741017900e604f816d0072006c0a040398036027c0b68039078a1a6c11192151252010c41682b702ed00e604f813b10960c0c34d8705029e46ec064814d126a245c01c83ca8193032404f414f82760a4c42583c50d3653640a7414182760a4c425971b060619f40018a0f192231ac0bb9283319a32ac0ff81412de61e742b4822882ef04ec1e283030cfa1a6c1118d5520ea3a7c494860b0c12055c41688dd230a468cc274175a6561ae4a3c416d813e212c09d89910ec61a6c18185a9028a24a41e2919b003605340b68c910452) (ReplayFast.packedGroup 6 0x5124533927f06510bb6453878b12a50b4ea248a710e4e5a4452340db94c24c7c5324089a89229c2004c08907aa2a8400483c5149e263c196876f166a3c1481184728013002404483d515420cb43b78405153620147828a9c811310140048a9b01122a84009890113ba0942044ca750962002454d84050782201454e86790cd6293c393822d2662158c54c85290a4e095c9968f79085a1b44473859e801310141768a850012004c12486af011264cc1dd82f505a607fc54b853707e500261768a850a1210142ea8a9d0e3e2a8439e80db0ede0becb6d8a4f0d660bf4c7f92f505ea2a5c8b4800912364dcc4168085166a298a17ec2ed150a2a842ea8a9d0e7a0becb6d8a4f061e036c2f986e505fa45f4a6d80ce85fb1014201841505f90c3e20286b30452568420184150be60bf673e8a9685f7175454e89252646101438f94251471036e5508a750baa2a7439e84050782659406d831f09610bb62ea8a9d08fa63440818aa1152a101438f8a191226493439e82cd123e21a448c88c51236169c441893d12760bb42b1932d0a4e0bec54c898f2a0e232453a85f31c020f04578874b01aa4574c7c995a85f7106439e85d70d4227342ed92cb152e17cc8b642eda49a4a748ce993f32822a64527898f14e90b36b6d9237149d098631686d084bb07fc0a44251a43a038a0bec17d2521086e0ca851c83df0ec400740a9882a45f445380a913a9059e48f892d24ed038ea24804d0936038c389825104ba07bc39c871d22d2247c4348913253a493448d888d065240ec0b381f916d24e8c10d804d03f2098458193cf1655098602681f90e7a523cb938955068e2ba20b3caf502ce2c1c9fa816b02de562c0bb425d87760f1c1e1847927ee2b82128c49b03de038c39c8329009a0cd412883c707862bd45a58ae11bb6263c5a04251809a126c0f780e30e3a1ce419491691226493448f8869066a5ee448d888d2076059c5b493a3043712f4026873d22de5c9c56a898f164d059ebdc8e6312ee059c57a8b4b06fa376c72d83f11682080c10098f3063a2c8cb9a8ae11faa1b0417e82fb041210f48b040e3893607bc026851f01e6086c13d92ab066a11e407187171daa3b9c1f282510a5215dc130812f11920e44bc542518936013423c83351daa0f9413d815d02220dac1b08e6d1d66010c135815b0982094437286e905ba265c1878ef71dc2354c21c80470e8e037481d88c7248d0946776866f0cda198c74482ed07da3a6c70c8de50332166c0b78d1f23923b842448b0a81c74aac19a851f04a24a6c95d92f10b0a477c8e0917302b6010c135825d059a06642cd8f8f23ba00b4071924e859b167c374814c84bb47040ad85950b32477488a814d0892080c29a8fe50062454a128c51b0a5214ac2bb85950f92113c1308b09082e1a3c166421ba55601f20f7c72f2556126c2ea872f009a0cd428d8ccd025e11e40f78211031a066410d825100fa1664294852718320d843e4844f1a5a3a043ae862d082d09462cd839a84371d0c8f091df21a63e3c02e889d259a2694486918d22a247720f7c04d093611e466681290e5e03cc19a85d50e86094412e8ed523c2477c02e889d259a07bc16c901904363b7a16ccccd0e5e146c3aa845710e226342d2850b1af907be3ae814d2382454414588d903de24347c7425d8e5e146c19a849b07ca09742bb852918320d8416c425d89360f9415f872f0a360cd43a1832f0cc61c5c773805d1146208c16c835f06c239b41308dcb2d060974ad88e4c85b31d0c773805d11462064201872f0eba3acc2f9896507da39f47268e891f8a0b64736432f89360f94397851b08064a6c1ad82610eba5a0c2f98ff684a31cbc3a18e19223644544e5832f00ba4a6c1ad83e506ca15dc4518261221a0afc87e88230bae09ac1284479878e0efc583432f8e5e272c2ea859f183212dc8a8814c85fb156ca44891f10d20df41e183f10402152417e82fb1232231448d888d0d0a1c9c2b3959d04121c0c927925485a7105411441638936291a026c009148e058c5208013120201345184163801263445234009865e28dc004816314764c7c2ad8a39098a131c51f87410b86408c51a4163865e28dc34297b905a6562c0798a35146605ac38e83c1282d00261978a3706524e9c489929d001228e498f8a3b2f720b4cac58a35146605ac1e093f4801300249418a3a80130ca400498f3147d00269d3891b0e4a0cbc51b86850e821a843f481632b1e0eec1488a35001251945218ddb14650cbe23c8a39065e158ca148d33147e10642658329274e246c2d3800926d2290a265c47927c228e2197c47914724f8419744c7a8f261542f986191482164452144c58d361a845209855147d0cbe81d832f0d521a845189357147d11e63539585147615949f1903b065f59c45218009801228fc1978a3b08f231bc51a44798d421d041e085c30fd2156c19493e3146d0cbe0048a3f0d421d041698a330baa5614bdc872728ae563c51a4009898a28ec3b682d30ade63c446d97b925420cd40a1970900120cbc3a78478898b63cc51c8565289231bc5198a35078208b2260cae306fa2c0a25ecb1f31e62cf211fc3c3068906de0db82f8839b08fc7e481cd202508fe0ea81cb21b506de2cd823e81f742740db80fa85f30be485d8fdb039644ea17ccfa520510b46009938a856b))))) (q (q (q (ReplayFast.packedGroup 6 0xe1423d9023199264042e241e7844e08ccb8a85231991050615f81d9070a11ec12881270526403c1199023199103c628185770b4501ee07885d5159203dca248aa903b2079c393807b0b3e158c2bb8009263e1a9c54780a9156619fc9d386f512261d049268939157664fc53f877314b101ee2ea8ac901ee2aa40f3944903b21664108807b095a05043a086a104ae1274547858f15f6066c0c683bb04f9095e3938a7f18065be203dcaa91592002403d931f151e02a455993a71226493449c993f14fe119c52c40f18baa2b2407881e70c62003c2d280090336067498f851d151e103c34791c92a3a3aa436841e78a12140c547931f0011013600498d12c42246c48c891326e620b4926804d017315944dc404d918a211438f874328925ce4538804d01722adc39c851f02360cfc811831f150502e6549855b289229c43a197390e3e16e46ed8abf0d5a079c3a585f32cde02e410a811b025e0d0c2dd88c90722473a0f3c1e714e10136a248a710e865ce438f850901522adc6ed8abf0d5a01340f3c70508de0cf2026c68f0e3e1d2c2f986ef05ea0214026410d886a0942081c71f01e2004c556873d0206002435381e725d659c4a0e891b0ac60f142d39023021a2a92081c10303cf1a1c51d410d939a2a8a081c0f100262ab439e871f25d6244c92696db14a2140c5529677292646742b181910b3d03c6318800931a2043423e8103155a1a9c07881e38b1e16840cd800e81e304340f1868501e2158cb3841e3821a11f408183b4821b043418495850769043607b8a87319604342bb98e0821b2ab4c99850901e234f408695a131ca04f614584570da1043600485090d661ab4a5192cb096a158c4dc8925264610d451d40f7ab0a040a078caa901e2561454740f19552591c0078ac908fa14bcbdc80f681b710b429540d5b22a63440098386812f2cd41914081810e568201dc49b012e1c743978739096609ec2c0808100761174975891b1226237492680d51526377c55b40d589661cf42c892370ae9025e24d80f3010212b4a24851f023603cc24d803b01aa4aac04b40d5a892126c7e182fb152500ee2568309054e00ec187409781b603541be8377012e12ca01dc06f0012126c18482a709d200ea06ac0db0e4e543c48c8913108a493419f8705063e48dc53b409780de00242ea849b0e5e1d7428d80f31d0a149c2b192ab2892020401d8fc309d2079c1848a61045a0ba2040c383154e12a41678ac480df175424d872f31e62f8c20c805d0eba01bc2f98ac515724aac27794ae80bb15dc5f1842900ba167c1c686d080df15dc2948be30e5e1d74666851b02ba020427d806e810315dc2948ccd0e5e4aac28d875d17c610a424d859f03321b4414582810c5a066c10a95292a3a0184740830325364634175805480c3013415d403b8e5e00ec004857717c614a403093af0eba0434666851b319a167c0ae806f842a18b427f406197c610a42bb805d0b3e043491a405d8a0a219a01dc4ad00ba33340ff809702ca00ec294859f1ef20e34473403b895a017404b803b27f233340b2872f0a361654030844f25961494037865b0cc619b404085ed228a60ec702406f999a0594397851b01aa01bc144825704fe27c432b960b228a54740cf8edb231d03563978d2d01aa31bc1ad9507027a015484d40818cb63cac798960b089a4b6c06a8d2c80c35124256805d012e00ec9fc85950e5e146c20180f30d3a14ac955836306c24bc403085ef1cea3c0c78d85d907d6041c7a88398807733340b281ff0e5e146c3aa828d00760b642d288e701e23d0c6b58e85010210fc79340978e5e1d742f9851b080603cca2492ab00c31a740308f0f1cfa29c406d93e314cd018634e83a3076a0c8c1ce831f078264bc1eb892511ba49cc32386c680bb002434e81e30e861cbc15783a300c24ebc3ae85f3021a025c2ca91312266017444e88b30ac231bc6f1839d11ba0f041eb40978e5e1d742948e330b3e444c09f929b012e3d02086cccd0b3616640cd91f080c31cbc07983b505821d54030859b0b323cb480c852880c31d54397874300c214a471992f080c3118c2ca91351c4a44c4978852b20fe106439b8061097e0434454888885831cbc28d875708ae0a343688e3d05b10abe00481e30cf20abc16082d3123624a49a186f725d50b4e33c80090e5e03cc28d869d111a237436686c705ea17cc17f82d308324b2c25f84632a0e2942169c72f0eba4fe4293852b0b2a166470792f0858319e439780f308a6146c201869d15262ab49f18463156e1c949d3891b26e6223446e986f0b7a553425f84c30d9a0b042f98abf0832506c52e42af83c61cbc0799449055e0b4c17dc3470e4e29c2169c91d05a50abe33c872f0a36100c666811b0d3a220c44688dd12920f6c61e86cd0d8e0abc20c85f30eba367429592f1000e33ca169ca650e4e246c97641e38d3a1b04259832f03c60b4c17d89b8868f146c0798403155a123c97c8a1885f71b0425989252646495a0f1c6c109660cbc33c869d03c60bec39c93e3152626e4494888d11ba1b1c2f985fd151603cc5438463097e10642f7852b0bd6198c95d42fb956e26e4492932305f5078e30381e2865f1b04259869d074626e449488dd061e0c249f1978304e10c3e36084b3074626e449488dd25a20c0c15d42fda54a543c9d38a6685f7) (q (ReplayFast.packedGroup 6 0x1c0c08f40bb800e02ec1e3805b0ad214f405a864b02e64f8c618822f274e1fa4489879d249a51cc4a340bb823a249499180b500b6001c2b487c702ca02d49d3816d03ae1aa4003805b0ad206b4071814b01760e2c061416d816a001c02d8569035a0c741e8816d29361a8405d80e282db319c9f18cba82cb1bdc0a5411d800e016c2b483c718de047208fc55b290622bc9d4403586265cd401a4007a43a001c00482d102da02d40b28a7d0ede047c38f872703f629ac1938f0482db087c05a411f958a001c00498f3157215dc05a816514fa4bac48d85a718de408c08f416582ca09ec003806f0011059602d8ac5016a659429e8165151a12a4a44891326be4ea42b181e282cb001c1298008800f001c12880b482c7016c05a93a708360562003c163000e004c90e8ac4800f058c003822b02ca295cbe68ac482cb30fc8a58ba8829b512419a40bb816a1a1c37a80bb0e4e05320b1c6a700b6159405a86872ce207ec90e80b50d1a31bc53e400780b6118c05a8761000e00ec9f18ab13296246c9d34007a89215ec41d848d02c6100c666811b000d058e2bd851b0e5e082c13d85a0800f139c14986ab016a1a1c02d84630ec2234400387d924f2221448d848f24fe05320accc7127c6331202dc1f900b5047e0fd89cd1561016e90e805b184e2a9c1df8159124a058c59b811e82c7016c61380b517c212bc393816312264a745178b28823f047c659405b816a31bc8118069124207ec13d8ca117c2376c653898f00b5058e10980b482b302d436e8b28829b2f1c9f18bea829702d4975916927c6515a08fc1f9078e07a206fc3bb0491036e343811b2502089c393831f109102d605a80df01b60d3a06fc0df243a0e0a06fc0b500260d4c0fc864b0691036e637827a816b512424d80b531de0e0c1d581fb06fa05640fc834906a60f1ca10892524e655ac1a780db070e0f44b3b9211239606442bb8235023e04fc6f440dba9260e1a05ac24706a602d419c874108ee07e41a498ef070631bc42f834e816b091c05a835301be0f0402c898f069d02d60fc834931e60de4231824706a61a9c0ac80b50e0663bc1c180db0b4a139c0a58419097e222444892ff0d96153c0b7834f131e05320a5d8f306f263bc06d85a10b4a139c295838303f20d24292924306d2082444886cb0295036e10782110c421d7c433842d01b60d8c2f740b5b1e60de40fc8349048e0d4cc52892b100e24a444684630d4e0564c778383016a169427383cf097e61341b440b5b1de0e0cc79837902b207fc10782110c42541c3af836910ce02d40ed80da82b307e41a4815906f2159424d835282b307e41a482d106a615a4c888382829b0da40a5d4870535042e2a8818a80f701ec1ee40338066042a09ec335034d04ee19b807c8273108c1a8823306490476c8e948f03f5013e027903480a3014422c40df86a60f141b440519a86122c2428f60806b09ec006400b829a002c0b281aa8017014401a814d1eda440400582b121f20a140dd83908017002c01a9101001e09ec3608f6d01c2053406f95e52bd20e447028265050a43f487c82c31a2220f418540df801600d408e80df20f20cdca508133207904760d680e305760efc15b405181be00d4005814d072659dc93d8f6d220241e40c481390276073c0e98fd1223e124c028945509ae4464af49117087a047407182d6823b0cdc07082b1060243e408e834b207904ee0b882b121f20a1450283370696528481e4139878a0bdc1e18162824f03541d140df8276068400580352202053406f8f6d027200d4093814d22023db470c8161056243e414283910e764bc209dc00b006a4404093814d01be3db40b081a702720ac487c8285228d04e61638fd103d60182093c035001e053470c84a281bf003c70c84a3035a003c70c827b01be447c0da81d51fa22cd4047811502c257a41c888e52d865b04142813a81bf003c13d8f6d1c32058497883630e7643f40c3839122421494b378285222e43e42ec82b101c60aca01ac00b029a0fac007943d006a06b40d981c1037a049c86291951fde1d4404795e90aee033201ac14d0272002c1f5943d001e05840c3919706c6459413680431efa037c016803502d904eeb8a8503085d04e6a1e800b07d63df406f800f029a422c0a5820510121fec09c813b232d04e60c381650272411209dc14b00160fac7be80df287a0814407880d005a05b49389499229209b4ada9164824f0fac74481b925e2422a005d115231a003ca24814d035605940c391e523be09dc8f08f8f005a3b540728159089a002c8ed85191a024bc484a40c98d6608a4c7295a1027a64ca060c1270726030456480c9070a0294061944903b20c7ca0a816f027605da093c3850cf2095c0fd40c1b1de0296133827b04fa049c12b838503ce312419b8727063e543448c8845014a030411382b51695030639c85e30a1a115c31486d104a20cd4c10907c814b1ce408d812f02520d0411397150bc6143437286e3136a1034108802b0182029213ec38503ce31245138cc9274e51240ec803d1695095e1c286850cfe31d40548cc8824f079c9178bad070a312412881270d0e1b74b76886503b20fbc099837704ae089c1aa42578d0e2f748eb86fd209a209a0f3d44902830e1423d8141175a59dc128942512364dcc3439493032a05fc0bd81d903ce) (ReplayFast.packedGroup 6 0x2abc119926b0686100c08d851c817b00e4030927f12264a7419b807d0f3a11b40098abe812f018419b809700fa004c01c927f1232231439f99290be6376c489929d249a1c9c34380f7017a5b6c2369331233a0b241a28a790ac601340e881a1071a4cb40b68413064e053205ec03915062adc1da82b4812f00e40308687012e03dc0268102812f00e4030927f1232231439f99290be60df401c806124fe247c4348337065a05b42bb859f03fe084410783f107ee0eec17a836f04920d3c51583ae8073049c01c83dd0e7a10f404b8223077602f4b6d83f9131e0e64a4d82bb06460df4aab8150817b049c01c83dd0e7a10f404b822307820e7204bc0f3073a1dbc04b827107f2049c01c80bd07b909c614e827106450a760799845073909c615d80f3073a263c1cc892926e600e41ee987102a3408c13840f382a2249493980f282a324a421e803907ba049c3b1844f0be6114422a800902a2181c18682712a0e4bd41fc8309053a48920a8c0f702a10ed6113840e82a3115400481270ec600e41ee873d124e1144227843f02a203541da82a70a8a00e41ee8929111a10f409390a1245211344b892da88ab00e41ee8927089e17cc21f884528f20e6418685f704e22f242074451824e1904327844f0be616ac1cc95070c460fe2227c43f024e249c462803912ea0f7221fd449064510f609386a90d4e1a841fc800926ae0e620bac04703420d9441785d105060532079c1270782215c03040bdb0c60aea01cc03912121c4c079803880d70fec295403980720f3a031c1b516c601aa01cc12700720c2415d8991087900e60938039078210f201cc2bb02ea0ed42288127007202f4004992f12522494496882d11ba49cc4348063087b31bc1ce4039857619f418181270d3603541fc8293007242341cc98f322c60a9c1bb866882eb0ed4093846300120aec181843d017a0fe40ba84fb0aee0e642cf81ff0e2902f61818451024e4d5c1cc80bd265e09c44948925125a1a4c41688dd24e621a45b18063073910f609383c1078a0e741fc898f16c60e6434982712b1246b42fa88f111da0c8c92c924d116104ce10598ef0af6084c0c0859e800b04cc0024027804e0012216d8a90009047608e800480df1b0403740c38d82030a01dc6c10075106e483800481ef03dc002404d809a0012078c0f10009040e0818004815302a4002408181020012064c0c90009106624e800481f303e4002441789760012207c5e30009103642780048093012400243878d820e1a106c20d000901ae0358004835f06bc002413182620012092c125000904ae095800481af035c002407980f20012202d29f00090f9ec058004808f011c00243d7a2fa0012043c08700090f563608572879f175400241ed83da00121d8c6f100090eae99d800487471bac002439ba61e00121c6d16d00090e2e8e480048707138c002401d803a00121bcd66f00090da67a7800486cb26d4002435bb18200121aad12d00090d4e82e8004869f440c002434b944600121a4d08900090d1e36a80048673421c002432fa1460012193c99700090c4e82f8004861f4164002430d8d8211d2185c6c12c4d0bfe394800485f7232400242ebb146001216cccfd00090b4e9c1800485a34bdc00242cf944a0012163d0f70009033e06780048587626c00242c1ada60012158d95500090abec7f800485376394002428db2660012145c8fb000909fec68800484fb4b9c002427bb04e0012136c6c111c5099ead0800484af227c0024253a57e0012124d6ad0009091e95e800484734df40024235a70e0012114c6170009087e31480048437189c00242138d8209ea102c61f000907ee3d9800483d71b9400241e98dc600120f3c6e10009078e36f800483b71b6c00241d78db200120e9c6d7000907463598004839f1ac400241bb8d5a00120dac68f000906863458004830f1ba400241818a1200120b9c501000905c627e800482db140c00241658a2200120b1c30d000905662878004829b1bbc002414b8de600120a2c71f0e4e0762099c503041e084435886eb0266085483641338d621bac1f38215099102ae26f93e9082d009e6fe851d0192009ca21845708aa1694379820b30d659d447f814d0141009e06487290046009c01480cd119e082c8a580ab0d9e1682040c08131c9047627e905925265d9a08bcb9b04662d7a07ec435028901be00280fd00de158c8db8a51081615ac33c8b7b31e62e24a248b530e4e4e8a037c5690aca002449b83f9006e63cc526806f14aa156c278826881fb126c0028381130e29746378bad2f722e442b38b85006e63cc5bc8a4b1745030e24b952101fa169205ec677017902ee393823880f701ec25940b583a60742049c1170301011e03a804680cf219c1b64017805e005a02dc1ad169d00d6196928e800f40d404940058176001c0028035166e311201ac00502660ec406140058176001424d8bfe800b126c05d81631232211448d882d26e6001c622800500b605ac63794930069016e23e80b50e4e016c272892f0ac61c2c2c7811b067e0df463781fa800b047405a80bb18e205649f18067168e475c0028ba9023f100ca49821b2ced047605d80b50d0a19fc0ac40078176001c02d816f28920efc24d816317fe244c94e93f48187003c9f3827a8177001c02d8569016a0f1c05d87c70f1e))) (q (ReplayFast.packedGroup 6 0x19e40df8bcc82ab126c0828b1709364874004810518ea1c7c14b942512264a742c1814983f2316a082c1550292059c1e78105124a4c8cc228172820b08cc0b38149233a0c740aa83cf0466077c0048105161e10cc634423383be00240aa81050ac615a42b58093242e31341e798f318ae315438f93a282cf077c004815502ce158c2b48093079e08ca0b3c1df00120f1c0aa810501c610cc0b383cf16ed059e0b386cb10621a1c354947305ee0a4cb7b91d726f61e2449282b92cc64c8c3f093a7102a5832119c1df00120f1c0828b73242e315c3548fe082e704140a2817283bf01a40a44173820a50941284155829205540b98149075205520b9c2132296544c0b94155801208cc082815503be0f1c0828def0ac6024a119c00902aa04141e3823318a61c943f48def18aa15acc798c4c84670f1c08281550ad237bc0efd44912b1070e1e3800882e7399c006406180c264b43344155a04605260a4921d00120ba4082864b03f22dcc90b866a829348740a4856301260ba408280090ad215ac626935718aa42fc071414985d2041490e8009079a059c3c69941124a1b740714105a43a0524082944905de07e4183815500125c944929273305a0ba46378213070d0526a2482ef020a07e418381550292487400497251252249446e9273305a0ba4b3b949303220b7c9b2984e829307e41838577062a118c2bd80090ac65124177810502e61dbc1969677063a524c172816b02920b7c46089c500de098c2d8821282e70c1c2318009083a0b8c1748465063e0f343489475124a16d42a796d724e6145c2b08911116a0a7c15087bc820b04140fc8307243a00242b483cf07c20f1ca47892d10d2249c462873d02aa1074171837d0e4664a4103844d15fe45743a6866882ab1a8435382e531e60c52082d44905dd03e6a6d825329f501ee120823b03420532027c1e3009d01de88891c70372424a013c16d073500760b9807a800b003c11f859704561dbc10782110416066c28e8027039e00140ba801d01f24e14055802300ee08ca07cc191292608aa013c23f033637f40c8819d0b2e08ac0878525004e524c07c836b06c2041491d922d1f42409c99a9226820b27e40e1902d20ca48cc87891d922f603740aa8449020a09ac3eb41c38386077c8318fad20c24cd47ae41df820a58440ef84492445070e0e18f68804f082c01394a2847f003c0cd858e84670c441c141f7850e279a0e1d0e31f9a4cd487340f7ad760e8a049c0f72f7200ec049890881ab070c06a4013802664541c341c38026240413f801313ba038a0e0c1db2ff6492a026c4351232211448d93730e3e0df4119891528ee01341a183210c1a4bca0dfc727282d05a61df823e82bf05bc1264151828a1dda09ed09721aa070c80340b5a9f604f203ac0b500e9051e19a8e1281bf272482d81c9028d02d606f80b4821f147429583fb288902d605a8fb3037e41ea03ac10f213d01ae03a812f027e14740359442829315a49af924d0a9e1c0cb934127878e4e8c5b48ca931e631f2087cd412109040e230849081e70f941b5842c81bf02d40e081d51f5d029e7ce9046812f0cd441f4089879e20a2037c07d0606277400683d1065a524c0ca819100de3334136406f86da095418585a480c34c749ae403b842608aa01cc51b0b3e139c95a400980de029c0798039014e512403080fd123620b401d806f0112002404b898f02062974b7e80de8207175c01c80a7289203f4489924d12322314c3189750be6626439e803b00de0b3407b8aa481bf105c55b4009a89200e4053806101fa244c926808914e21cf4b6d8a49007601bcc249493131e59dc5328a69017246740c880090ac6036e0b6859e811300ec037841a809b0df442288c5067a1c1492a403b8076029c53f806f007203dc044944914be018404b868731e60132061d3230219029e1e7806f80725124061849b00de29c4a878919118a1c9c0538ac904265ce4bd98abf131e0f52037c06f014f31bc061406f8d36030c01c8679289209a440285912ce20f1403780a7007219e41349621123e21a42b1821306fa16840ff814900c1030e01c94490076297ca878913249a246446280c314fe036cc94810f2db660d406f8a8281b700ec39e849b1505030e01c94490076297ca87891f10d2244c926891b11ba19e40618a8301b60f14c9f981303ee644a06dc03b01862a0c01c944914be543c489924d068a036c53c872d2d061e748ce856300c21a6ca87891f10d2246c46e87270bbe5a442f984e70eba167c1bb825c81b700e4a24803b14be543c48d88dd00c256240af879c8187004c48083450186288205ec303274e246c39281690c9a566a044c039020629da03dc02b084a13747f980ca807701841c9803b002608aa01dc127007201ec8608abf00761adc1c9822b04261dec52e8089007243044a6950f007a5a0c55b403b824e00e403d90c1157e25341c980090456084ca248ccd007629c417e80db04e901ee05e815100720024346894d079e01ec21a8687009a2ab48b38a71082e09d20a8d8f3017b049c1c980bd289229a2093c127007242fc2d585d7052e1d8480d8303289229c4a8782b5235a246c1138ab7105a4a0498989451525049e01c90bf0bae0f3c0448097812e03ce13f807a812f025c05e837d0072018493f8919108a246c9b987272046) (q (ReplayFast.packedGroup 6 0x102c218841f0ad25c9c1628aff124e039410088c512ea18f492a40db8022042401880692cee524c0c8811f0ac6036c135411fa92605ac0768009078e0df4391873d291e0b1457f8927125603941008845118a201c009897524aa0a7c31e403180220424a2481fb076e07641f1805f002203b40fd83c70ad206fc4949373105a408c1fa96fd24d6047c1ca401b80220424076944903f6018c00d81d907c60e540188741072e01a4c79800910f20f7a018c01103f6018c1ca82f7030203b4b6d892926e620b4042823c80370044084806301da512439e803105aa102c00d8e9e8063042402f801101da04240319449035a00c418c840710f21064200403181da1cf4b93892d10d2249c46288451252169c2b48109002203b439e925512ea11342f9837d0e46018c0378181036a2bfc10c82c505ea05340dd801304561d32009c02f0062004a084c01101da51240fd810907660f4c1ec8155078e0a741be80ed0e7a0b14b938927118a25d413b83c907722bfc1018201318a4952084c0ed289204240168154821303b41e0831f04f61cf4391922921420df4ac1870d16b621044318903067e0fbc4ba810901ca09bc22692c731d6192c215427b802207ec1db801101da192c00483c103f664441ef992f124a49ccab183e2847b02a41fa421793be166407d4213802209ea0f7c25102ee1a1c39e871f274607bcc798b88829309443438177078e1cf438f941d0d4e1aa4350814916f507c6489924d2e4e05520f7c6a9256609420f0d8f31951077e0bb8c2916561a3463e41c398522cac5038b8c837f03b48ce9473291e4d3423583968273276c1f6809c82371a9c3508c78820701bc8a5800881db51240aa8011037e040c94181c303be07c41e7816d0aee085c2cf837d03fe03b2081c011079e077c0f8821703f24874a2481c304d600240df816f077e040c855811b0a3e1ce409c41df8ede31bc0348b352046085c00481bf047a077c1be85a90d060a840f081f903861954109831d2aae07ba150cc6f03be408c11e82170ede2cd40df837d16ce17cc2fb947903dd01d6004807513363efa115d67908810306060822a853f010401f81dc853b158c2b4809307650a1e082821509ae347213fc365071909d69ae946f16f909c6193840c84db0ff422d41038936040a08bc49b022d03ce24d80f2814b126c05241418936050209cc49b0271030624d80c082ef126c0bb41078936041a02ac49b00a909ae24d82a68203126c080426989360b9a131c49b2285098624d845284bb126c50a424d8936269a11fc49b134508f624d84228477126c649423389360f92115c49b1891088624d8b5e842f126c1c2421389360e020f8c49b06fd07be24d837a83c3126c1ac41df89360d420e1c49b069906fe24d832482e7126c5ed417189362fe20b3c49b1781057e24d8af4824b126c5a040d5893630da062c49b191502f624d8b9a816f126c5f8409f89363302041cfb5032203ea039c19103c21f12037c0c50385018604e89db07da1f3202fc0690011017600883ce807720dc0da81712b4a049201cc68923ad00b61e9864b0635004e19d86fd06850046a24802d0072004490e800900260f1c18c803b04260f8c1c3837d0e46263c6c085fd056500ee6378010805b00b4008403980224874071802d837e07bc037401183f248740048013078e512411582130e5e00b401c8011060600ec082815f013e396cc9680bc805b0024016864b01c60b52008c67b0e8600241e3869b007200ec85a8bb50e4e00449d180732b3500ee18183c70d360ecc2b48060805b0f1c34d83030cfa1dd435e961f126a264414b886311da00b4325957107e60fbcc27842b0106080410181f080275124009403981c60ada009d21d01aa05cc90e801300762f04a87891b11ba00e4610805d324a038a02ec10502ce30dc08280391842543c48d88dd105a4dcc90e80e3060602dc27380848073543c48d882d11064dcc90e928302ee00e408293e109f6038c61b8303010900e64e1847d0ab615dcc79879d09e23124397805d0eba149c28d803908ae098410a403b8076487400483bf002619e40fc81770ef2017c0b7855b17b604149f080e3254e2fc201dd21d0012004ca87831f12264a7451780e2802705cc009921d00120dfc192803b02be108c11e835082e705cc90e80e3037e01ba0b9c49b02e606fe637821282e70d44037c06f001d059e01d815f88224a0497a8415050e0bb20a4d8f3171219ac3ce40c580d20312059c0690689004e00980b30d3e0e04179869926ae0dea059d21d00260414059857704420dec2d5837f001207e41a68461077e3cbc1a840b3a89200240fc834d06b20a9c05984030a361474397811b02060e12059d44909d207e41a680b3070a0e2421187390a3e046c081c3250e460dfc18f87e6816713a41bf9449064a0c7c0b78461084210ec33d8ccd02360efc9fa894f02be216c42e884111022234457810309d60f6c2a785b5016625e437d87070a2e1f841a095eb042e1ef2082c149020a126c1ab4149a89205240b381730425052624d8105179a1c9c0a482e9079e31d458b837d037e002424f8b79063a31b46ed902318c906fe0a4806905d105ce0a48c6f05d1059e24d8105001e01bc58b41498292055690e80088293126c08281490726126c29c816f02aa126c08283cf2892) (ReplayFast.packedGroup 6 0x71cbf84077810606b4047809730d6536c9f981f900ed025e0088019010606b4941830f29f6039403b8599032259dc06b40778022020c04781ad066e025cb3b82cf07a20654ada807709420fb482040e580220064187808329f64a0c04781ad066e4e1404b8f630742361206bc143135d02ee008816d26150256008816d2799019603288b906e5020e04180ba81270cd4ba14083802203040d68337012a035c2cc82170126020c0c680f52b6a14d47e382351de90256008820f0182165c12b808301f60a0c04a40d78182035c07281911acd039607a818d0279035e19b80c38022083c1088283105e03dc9ac40c18022006405d85290b2e16640a540bb93be3d9c19b974307420cd204fcffd039206f48678191222102560c680f481230044a7d8248811b004412981cf09b619cc0d0821480db00440c0876f068d0166008816d09ce0b2c16a820905ad015e076876124f2045a01dc11b0e2100ae8b78c288033004419b83cf005600640a080c08033004401581f9079e00642f9803b0e0a1d0402b83b707be0e5c2b2822907ea01641ec864b0796027c0044059863a0f8c9ca839480af004401d874100560f3c00c85f300ae036c128927f1236244c9b9924d28ee0164c978c8f0452321a02cc01103f20f3c63e80692872002202bc011005607e41e7801903be004401d874100560f3c00c80570c960f0411680090aca323c1148059190e07cc5c0405780220f3c60e879d263e08a40828c33026608bc004403b802200ac0fc83cf003200ec02b806d0012087460e8c29263e022e099810480db00441e781f900ae01b46148c7d32ca02ec348406d802206b41e799392e4e192c3e38c1d020a08bc9f18c3280af1c9c06d825124fe610403489130d4e0024926972718f900ee008802b03f20f3c00c85f3002e0edc1ef923712524dcc2d3803b07c651dc1fa81a10436087c11486d1072e243c1228069001221e41ca83b104fa0a9403693b90b4a0a344fa842c807700440fc83cf076e005c1ec864b31de0022015c01103f20f3c00c85f3066e00ac076801712ea240c926807d01da01a406d800904d606fa015c5f3005600440fc801902ee015c2b1803b01160b0c10286d10b4207a42cf408b8e7e198411d403b8be600ea02bc08b0be607e40bb805727c60412045c01103f205dc2f98057020a0f3c0998009021a004402b810506fa1c8c48d891326e6253c1289477093e035403180bc80af156c2a38b6a805700ac4ba403bb25200ae06189048033004400c81eb002205b4c564019802205b400c98ac803b524c03e401980224a0c19b803b066a00740108025243a00240c58027041e08442cc83652aea5c5402a8233270a434c00c9002804f00440b69740803b004401d81db039e0cdc01380e5050200ac02b8095003a0044941816d039e167c2bf8f090316025c08992630a3e49bc24a846909320ab41ad401d8416007202bd25b031a0044387928302da496c28d859f025204bc0c980ff225100ae008802701ca0a0419b803b066a0f3c0b684ad243a00ac387925b1dce3b84744851b025e03a422484f708ae58fc44b86d11d664b7c70c81570a6500ae008828103b605b40159741003b004410782110b321b4444a801d02521472015c011039e015c04688e901ae069a013c011066e00ec19a81db0e2e0cc4145883701fa00ac048808b004e16640d3402b86621c4c01587c917c503f600887170e264a0c0e7991117710396008833700760f3c0b681cf243a15dc99681432c7e20dc217836d004e031c119403b80d20cb419b80fd00760aa40fb82252046090a01dc01101fa1dbc0ed83cf066e00ec0bd828b074a0cb4491976106d900ee00880fd03b603943b7833700760a2c094811880770044196876f079e19c4155803b2ec24de41cf810303520694afb8599004d040e09492d704b100ee196803b073e0dd201dc01102da00ec1088599054500ee00882ab0ce200240b681cf034e0694afb8129004e280c0f6803b050d03f600881db01ca03f415498f311d103f6008832d0ede076c07e9305051503f6008876f03b6039412f80fd2a720ccc1b59023002204c42388253020a00241e7816d039e0704ab9851d0336347207ec0110ede04c42388253020a0a0419b83cf02da408c31c95732bca1474931818d00c10396008876f054a0b3ca49825b02f60a2a04fc059072900f6489903b2f3a04940b8825d007a027a06dc3c70205031600881b5052e047205cc0c5016e08dc1944031b1b652c419683708037004400b81fb289203f4489924d0e7a5b6c00d800900d200c405c80db17662d4485f805917a5036e00d9911001100c6034801728922ed43469911179d006e008873d002e07eca2480fd122649343438145078e5c9c9d18b6917be63cc5e74017a892042400d803101b60c6c02f810506321a242308443088a03b439e83c70ad25c9c4948927124a24ac49688c525fe201c43480e5080e59dca4983d1063a05ac0ca8197062e153ca1785b5211a1bec28b8299052a4574087858f0f6e005c09a85950fba41547ad966503b9039600883190d121184076925f029e16a418b8417049d036e018810901b60b5400880ed0e7a01a40049727124e23148118975065217cc2fb82b3063a63cc16b82c10595036e018837d0e4603b439e810930c601a400483c701b6)))) (q (q (ReplayFast.packedGroup 6 0x129a01fc1ad012a3e9c0c8859b1f7500be19b89e12b6a0db2010c1ad012a05a4119919f238e0fb43e29125039a165c905401d80060074010801100320d3c19b83ab2b6a03d419a804b1b0900860088019000600741a7801f004a0cb41d781911b09007e93d8042803b004400c8003002606b41b58b25003a008400f91ef007e464c8e191fb20a23f9c8038c8d089600bc0a9903e807f00440098367035a0064001834f0296007401080f3003e0eb40b588cb06d607ec3b7842d05a60eec1aa91f900620414187804f0091007e00880190006052c0d6834f0026007401080f30ede0dac21682d306ce0eec1aa83a1007e068c17c809b0ac6007c082830f00925514027c0110806158c11381fb066e005c0a881851226272c92685cd04ea05dc05c80bc803f00440fd833703f2005c39381510d0a246c441801f0d0a1184c81403f833a004400c800306a6052c2cc858e804300441b5836700320cdc01f82111456013c012876f059e01e49c28657004201ea027c011029616641a783ad014206a4134986b055e024201fc01100320cdc01f81ab01d657dcb6282cf055e051a01fc01100320d3c012876f074203e40d14025866e0cd200ec003002606b419b80f5003a0cd4008904101ea000c053801306d606b416783a1034657dc02781b107da433a00ec01100320dac147834f06ce08940a58355066e08442cc8191033a1b4419a82cf003a03442148312803b02642138a0c8007004c19b801d00060844012819b066a012c188828322be00fc00881ad00060844009801d066e009419a876f0096066c188828322be078c03c85990322073406f403f80060cdc1dd805d03fe0bd40fc801726920542012c013000606b400e8211066e014c01f80f50506030c29a83110b32008401281f92cee47e40c58e3921aa0b740e59006807f004400180530422083c0c68199007e52b402d81631a5a01da02dc0430006014c0c681990ede0cb496b8076807f004400c803e80a700440c3800e809f3e6c7d4404b9cd659da021c1ad02d208cc8f0403f880a5bd409d4031802e1c9c34293d512264d7c988801f82ee336ca2f400380220064009805d003a0cdc00f80310096524c0219111227a44dc85d8fdb04f2056c3a381c9007e44941b582d300064f0c06e80b1015e44cc0b68b80808700440098019066e007c018804b0ede00740278ffd20563f248128fd904f21d1c0d9901306d60b4c7f4800300864f0c7aa80e7204201460c081e703ae42c2027c0110026006401f81bd0362036486790ef21b643a413c815b0e8e11341b582d30006491a025c335200e43540d8911c80630044009801d003e0104018804b0b4a078c0e98013035a006429281f91f3e17ac4cd8ec51ac63cdc7178f4701b21d1c00181f48097004419b818700f90106008859f030e1682018c011065a004c00e813f006205940ac818700960db41d0800e806300440098183003e00642bb852506f24aac09f817f003a16940f18031009e407402082a92061013e008801f030605fc0098577027e14942d281e3006200741d0804f0326494c07a404f80220e84009836b0032007c29280531f3e0de4196876f003a0cdc74a81ab05e24b5c1eb9023020a4d648fa89db013a3b040ab8fe48083004c00f832d003a0cdc1d3824b032a41044f083e9013d00c6008801907a2018c138826d04f9007e0088013035a007c9ef808f0176045494185a50b3e062c3b7804e803f00440d6801f05ba0cdca498487066a06bc0d3401f812a5d04943401d80220cdc1e797fc80270cdc00e8013003e00c42d28011008100c600880310026007419b81fb105257a41078f6706be52c411a80928063004c00e833700620cd40088289294a478484b81b9223a010610780888063654414494a51245007e008801d00260a240d6833702ca05640f3801f017604ac19a8030803f0044009801d02b2210c0b2899d03020cdc4ef8f671c260e840a34013818200440d6801d00ca0cdc1e7801f2bd24f74a038019061e04140a59283002e1c9c9ea8919108a073c0a681a12b4653ec2568377002659dc1e88191094209447ca83eb0f29004e0088019066e0cd44d7915523ea004c8c9909723f63e448f7811304e6441472b804101c24d3a00fc011003a0cdc032801900b6073c0a681a12b460c3ca7d83cf2bca57a40d6807f01560cac065801f004604140a59283002e1c9c9ea891f10d212b402887cd00ee0cd4196812307760d7c7a284ed1d323dac255961309ae3d9481c928521c101fe00880650032016c0e7814d0cb60c3ca7d9283069e0d540a581ad066e524c0638335107e01dc2cc808c80ef00448f48f9121aa01fc8f7405b80220064032814b066e00741e795e52bd206b406880cd2a0e524c0118335086e016c2cc852c80cb06b404a80bb012e524c09d403190061b440d2401d8022020c0d68019066e0194018814b012a02ec00e4031835a020c077995106e60b74018823280cb004404181ad012e01dc03281e303a64ae41b981c521520b6c9814097835a16542cd80bb1ed501de008808300320d541a78077012e073c187814d020a53ec32d80b50b32023402882e1038e08c205ac5771ed5025e0088077010606b400c94db06a6041404b94a31e9a068c0e282330ede0cb496b8138812f020c19b9493066a02d484b90d503fe) (q (ReplayFast.packedGroup 6 0xa340b6810503f21a1492b8913249a007439e801f179e1a9c4dc801901b6088a00fc73d03e2495a00ec0010022002c02e81d9001e083c009828d020a495c48d888303f216942738177256a229a00cc0010aca1a9cac78bb4802701ac008800100160174007814503b2083c0c0859f0ac6004c00c821308d215fc04d810d04a20024489978500364a74110817705a207940b3401980020044005805d03b2003c0a2820f0302167c2b180130032006c128401980220004005805d03b2003c0a2820f0302167c2b1801302ee05cc45380a908c6100c05b85a90cfe4e9c73e90f5123617cc131950700ae057a009c001002205e41f382b10012038c04d84332f0a0884204834b02f9003e00781f9002d003e008820f051a01aa005c20f0259001e128843300bd000e02a82330089000619b800100fa000c3b78001001e001c0ce85a500220142003c0110002003c003833700060f3c005975d10520cb41c58005002616940b2983d06d9004e008838b000a1dbc1cf82470b49001e008833700060f3c005975d10521dbc00080190cba19c43328369057a08e498b826725aa05940ac812104ae0414c1e840f04ca0becb1c82d9001e00140198cc30146055c9bc837d1b7a27e400483a10dfe111c9238c388007004400c800105d6397c008800100320b1c98b814b02da002c0b280d103020414001800d000a320c009855b000d004e008800102da002c0b280d1001227e41e780ed08be09ac1e3935d1252249c496888d118a21a402c821905ee0c04218839512ea6314103400b8002004419b807d07a20a94a49914b009605fc0788011003207442f28255001602ec45c814a801700440048de90b4a04fc12b400183f2004400183cf00320cdc00b872700020cd4003855b020a060403180a9207645a448d891f26e620b443480690012094400580a500260074252835308060bd49358c0d078602f200ec011079e0294031832d0e4e006404d81370776303417a801f065e100c93597850179004e008818100320a44a949293069d001e02f801104a249fc489924d0d0e05dc39383cf00320cdc009801d000e541c06d803a803b00441e7872704a21a1c93f8913249a004c0f7804b004d004e09381768003004400b83cf066e00040c496770012004c0bb8251078e49fc489924d000e4cbc0f781e0802700440048003079e156c08282510016029400880090e4e0df424f80a9009a02f2005c01124fe244c92680030ab604141e785692dee002ca1c80371701002e2b484328003005c00582510022005c13083cf00020294009921d24fe247c434800900aa008400e83448027004493f891b105a4dcc001855b020a060400c81d1055e0bd404280130012008405480d480431c9c18f816f20f9004e008927f12364dcc0c0882d010a1a1c393820b3222004c18f907d052e05acc0182b88027004419b820d01a90006008927f12264934001855b020a0604000801900260afc0e882af05ea0084182919d0ac615a441d8008802749fc489929d1236004c004846d002220b434380030ab604140da83cf003202cc354829311be364c08e853f30f63072009d27f12264a749e785692dee0d12005c011002e0f3c0bb825124fe244c926929d0046070c005814900260022011d27f12264a749268177057e11b40bb8019060a4cbc90e82c8804349fc489929d123620b43438727063e61fc83e8297001205ac1c782b8803f004415740038006055200ec2f71819004e0bc801704a2558c008817903f600ac059400b80de05da003c17728720402001c0110006004c0d68019003a0d841b1835d004205b40b2815900ce007c32f866f0cce0b1c00385950b3607e47df8075004601b4005401f8022004c00e836306c2000c1d5801f0022004c00e836100060d8c01083ab06ba0cdc19a81ad012a00d41d78043004700a47d340218022000c00e801306ba0d8c1b081ad00320cdc0a5834f079e0eacaf4802106a607e40828023006a49ec1d7816b280e00942b180299f6241cc03940258022005c393801900260d8c169803109ca0f1c0bb4023802200740018337002600641a7836106c60eac19a801e8043004400e8003066e004c0b083cf07220a141b0836300320d3c1d5835d035a04dcafb81691676467c9069207202645dc8ac844b01d2372c412889909ee12e46688525241500760088003002606b400c801d02ba00841a780230b3e15dc012819329b6067cb7a80f31b0900960088013003a0064010800302ba008c2cf852506f215dc2b181f90296005c39383cf06a6041434293d512264d7c012816b262205dc08d8cdb0de90096009801d0006008419b815d0046069c19a801100320d4c082876f065a4b5c0304023802200640a58211031a06640cd94ad06a601dc19c8215039e05d2010c011030200842cd800480430044009801d02ba095c17d816502da06b419b81110006006401085a10a4e0ffcb4492cb004600a43e4827f019a1c3c17c83490326042c1d28fa704823ec4255402180061654c1f401d8022007400181ad004200bc01280cf0176524a010c021005f004400e81650302384c2cd800e804306b400e80950006008401783a1007e165c2ca8fb6807f06b404a81b6805f000c00e8021065a06b404a802f009200fc7d881cd03aa06447ed4049835a02542cb80438b2a) (ReplayFast.packedGroup 4 0x246c00d882d02ee059c00e80c5052e05cca83803c803b000400880a9289207e40bb80b702ce088433f93a7077a5fdc48d8173105a03141284015802200040fc8017015206d4a24903b021a094448d801b105a05dc05b85a900160884149811d1b2605ca005c01100c5000e0008011002606d40c098972892002c02e882903b203241468081010e082c333951d000606740c780be8027004400094490016017441481d903f204140098327003a0bfc002800f00fa16840b689f503ae079c090876f0ac6005497d840f0902345434085a90906007c0768319080e1cf490f401f800251240ec81f90ab6001c0bb401d802200040058013064e0414a24805d03b207e4130801703d6495c128891b003620b40bb822108c2053c01c8171044e0bec20786d1016e0104ca5857702e5004e0088001020a512402e81d905ea07e40ac800f002e07ac92b891f10d2004c0ff820b07e600241e18107078e0066025822080270004a24805d03b2495c489929d249a1a14020856300266504a10987b233a00240348304802700440008563289201740ec925712264d7c48c88c5028a01c4023843903f205dc11f824d0ab60b0c2bd93a904c605c40048703227a48e43028d4704063f92007c011000a1692005c0110002083c005805d03b2003c0a280130b4a))) (q (ReplayFast.packedGroup 3 0x17400394490016059c0fc81770d0a034c0aa400ba43a00240058105002a0062005c00b00220004054944900ba0764086891b04a2001c0a2822100265e1404d8212803300040fc805d000e05dc2ad944903b20434489935f12363fec128802702e6521c2a597c10441005600081f900ba001c0bb81050ab60944a2481ff041600249a58018800f00040088003289207e40ec81450e7a005400380db04a2158cc20801b0d2e0a6c00285a0802b0004a2481d904a20004a2481f9003601f2009c001289207e41308177016e088490d817280070044000944903f201740ec80130152000c00b81eb028a005481d810d04a2) (q (ReplayFast.packedGroup 2 0x5c006800501920c6417b8406800b00040089449000e04140fc801700ba0014013840101da63bc004800f09ce07f420381d1063611840ec873d078e11fc44780ad00064edc0164007802200040fc805d000e05dca24800b02ce004c08280a9016e4e9c489929d002a00240f2815e802b017404580138002) (ReplayFast.packedGroup 0 0x11000207e4a248003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39143 : (runProg 6 (evenMask 217) (s39143,get4 s39143 0) p39143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h86 h91 h96 h106 h107 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s39143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R Z6991 u64 64),(R u1 Z5 1)⟩,⟨(R u32 Z764 32),Z4690,(R (R Z7768 u30 30) u64 64),(R u32 Z764 32)⟩,⟨(R Z1706 u105 105),Z5415,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2673,Z6286,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z181 1),Z3671,(R Z7197 u108 108),(R u1 Z181 1)⟩,⟨(R u68 Z1006 68),Z4977,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z5731,Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z6450,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3854,(R Z7424 u30 30),Z387⟩,⟨(R u32 Z1193 32),(R Z5111 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2062,Z5962,Z2062,Z2062⟩,⟨(R u57 Z2920 57),Z6578,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4239,Z7635,(R u78 Z634 78)⟩,⟨(R u32 Z1412 32),Z5265,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2437 112),Z6122,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3205 u110 110),Z6823,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7023 u110 110),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4721,Z7821,(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5541,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2700,Z6322,Z2700,Z2700⟩⟩,⟨⟨(R Z253 u14 14),Z3729,(R Z7264 u64 64),(R Z253 u14 14)⟩,⟨(R u53 Z1043 53),Z5011,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z6485,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3880,(R Z7451 u30 30),(R Z464 u42 42)⟩,⟨(R u57 Z1245 57),(R Z5146 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u108 108),Z5993,(R (R u106 (R Z2186 u105 105) 106) u108 108),(R (R u106 (R Z2186 u105 105) 106) u108 108)⟩,⟨(R u57 Z2948 57),Z6645,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4307,Z7657,(R u78 Z699 78)⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z6169,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨(R Z3263 u123 123),(R (R Z6877 u64 64) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,(R Z7078 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u86 86),(R Z4917 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1828 4),Z5581,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6353,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,Z3775,Z7317,Z310⟩,⟨Z1132,Z5051,Z1132,Z1132⟩,⟨Z2000,Z5856,Z2000,Z2000⟩,⟨Z2859,(R Z6514 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z531 91),Z4099,Z7486,(R u91 Z531 91)⟩,⟨(R Z1313 u30 30),(R Z5186 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2299,Z6042,Z2299,Z2299⟩,⟨(R u57 Z3010 57),(R (R Z6686 u64 64) u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z715,Z4415,(R Z7688 u30 30),Z715⟩,⟨(R u32 Z1557 32),Z5339,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2583,(R Z6213 u108 108),Z2583,Z2583⟩,⟨Z3324,Z6920,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7157 u64 64),(R u68 Z160 68)⟩,⟨(R u91 Z961 91),Z4940,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1879 53),Z5695,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6401,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R Z7379 u110 110),(R u4 Z346 4)⟩,⟨Z1167,(R Z5072 u86 86),Z1167,Z1167⟩,⟨Z2027,Z5874,Z2027,Z2027⟩,⟨Z2901,(R Z6548 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),(R Z4165 u86 86),(R Z7565 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1373 91),Z5223,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6085 u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6758,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z733,Z4545,(R (R Z7737 u30 30) u110 110),Z733⟩,⟨(R u91 Z1598 91),Z5393,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z6253 u30 30),Z2639,Z2639⟩,⟨Z3375,(R Z6955 u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R (R Z7000 u30 30) u64 64),(R u1 Z9 1)⟩,⟨(R u78 Z786 78),Z4695,(R (R Z7790 u64 64) u108 108),(R u78 Z786 78)⟩,⟨(R u106 Z1743 106),Z5524,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2678,Z6298,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3682,(R Z7201 u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z4996,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z5741,Z1939,Z1939⟩,⟨(R u53 Z2763 53),(R Z6456 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,Z7431,(R u1 Z396 1)⟩,⟨(R u32 Z1202 32),(R Z5127 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2070 112),Z5970,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2927 57),(R Z6586 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z641,Z4250,Z7641,Z641⟩,⟨(R u91 Z1423 91),Z5287,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2441,(R Z6130 u30 30),Z2441,Z2441⟩,⟨Z3230,Z6833,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3528,(R Z7031 u110 110),(R u65 Z33 65)⟩,⟨Z869,Z4729,(R Z7831 u64 64),Z869⟩,⟨(R u107 Z1796 107),Z5563,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2705,(R Z6330 u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z269 78),Z3735,(R (R Z7283 u108 108) u110 110),(R u78 Z269 78)⟩,⟨(R u117 Z1067 117),Z5033,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),Z5829,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),(R Z6490 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3884,(R Z7460 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1270 121),(R Z5168 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),Z6006,(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123)⟩,⟨(R u57 Z2955 57),(R Z6654 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4312,(R Z7663 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1496,Z5309,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6177,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3296 112),(R Z6897 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,(R Z7117 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z930,Z4921,Z930,Z930⟩,⟨(R u4 Z1836 4),Z5585,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z6361 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z327,Z3782,(R Z7339 u110 110),Z327⟩,⟨Z1146,Z5055,Z1146,Z1146⟩,⟨Z2005,Z5861,Z2005,Z2005⟩,⟨(R Z2881 u64 64),Z6525,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4113,(R Z7502 u30 30),(R u4 Z548 4)⟩,⟨Z1326,(R Z5190 u86 86),Z1326,Z1326⟩,⟨Z2318,Z6053,Z2318,Z2318⟩,⟨(R Z3073 u64 64),Z6701,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z719,Z4493,Z7702,Z719⟩,⟨Z1567,Z5360,Z1567,Z1567⟩,⟨Z2601,Z6225,Z2601,Z2601⟩,⟨Z3335,(R Z6928 u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3619,Z7176,(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z4947,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5699,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6409 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3809,(R (R Z7388 u108 108) u110 110),(R u4 Z353 4)⟩,⟨Z1176,(R Z5080 u86 86),Z1176,Z1176⟩,⟨Z2033,Z5902,Z2033,Z2033⟩,⟨Z2905,(R (R Z6553 u30 30) u110 110),Z2905,Z2905⟩⟩,⟨⟨(R Z595 u108 108),(R Z4173 u86 86),Z7576,(R Z595 u108 108)⟩,⟨(R u91 Z1381 91),Z5230,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2417,(R Z6098 u64 64),Z2417,Z2417⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6778 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z740,Z4637,(R (R Z7744 u30 30) u110 110),Z740⟩,⟨(R u32 Z1612 32),Z5403,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2658,Z6258,Z2658,Z2658⟩,⟨Z3382,(R Z6967 u110 110),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z7004 u108 108),(R u1 Z14 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4705,(R Z7795 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1750,Z5529,Z1750,Z1750⟩,⟨Z2684,Z6305,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3688,(R Z7237 u64 64),(R u65 Z213 65)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1947,Z5745,Z1947,Z1947⟩,⟨(R u117 Z2784 117),Z6465,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R Z7440 u110 110),(R u65 Z415 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5134 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u112 Z2076 112),Z5978,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2932 121),Z6601,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4293,(R (R Z7647 u30 30) u108 108),(R u78 Z681 78)⟩,⟨(R Z1446 u96 96),Z5291,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u107 Z2445 107),Z6141,(R u107 Z2445 107),(R u107 Z2445 107)⟩,⟨(R Z3235 u64 64),(R (R Z6844 u30 30) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,(R Z7036 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z879,(R Z4904 u86 86),(R Z7838 u110 110),Z879⟩,⟨Z1803,Z5573,Z1803,Z1803⟩,⟨Z2710,Z6338,Z2710,Z2710⟩⟩,⟨⟨Z290,Z3741,Z7295,Z290⟩,⟨Z1088,Z5043,Z1088,Z1088⟩,⟨Z1979,Z5833,Z1979,Z1979⟩,⟨(R u117 Z2835 117),(R Z6494 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3942,(R Z7474 u108 108),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5178 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2263 u42 42) u43 43) u48 48),Z6021,(R (R (R Z2263 u42 42) u43 43) u48 48),(R (R (R Z2263 u42 42) u43 43) u48 48)⟩,⟨(R u121 Z2976 121),Z6668,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z707,Z4404,(R Z7674 u110 110),Z707⟩,⟨(R u78 Z1532 78),Z5328,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6185,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3304 112),Z6905,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3586,(R (R Z7133 u30 30) u110 110),(R u4 Z148 4)⟩,⟨(R Z942 u27 27),Z4929,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1851 68),Z5661,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6374,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z332,Z3787,Z7350,Z332⟩,⟨Z1153,(R Z5061 u86 86),Z1153,Z1153⟩,⟨Z2010,Z5865,Z2010,Z2010⟩,⟨(R Z2885 u64 64),(R Z6533 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4127 u86 86),(R Z7518 u110 110),(R u4 Z557 4)⟩,⟨Z1336,Z5197,Z1336,Z1336⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6062 u30 30),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3091,Z6719,Z3091,Z3091⟩⟩,⟨⟨Z723,Z4505,(R Z7711 u64 64),Z723⟩,⟨(R u91 Z1590 91),Z5367,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2608,Z6234,Z2608,Z2608⟩,⟨Z3351,(R Z6936 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,(R Z7184 u110 110),(R u68 Z170 68)⟩,⟨(R u4 Z984 4),Z4951,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5704,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6417,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3828,(R (R Z7394 u64 64) u110 110),(R u68 Z367 68)⟩,⟨Z1180,(R Z5085 u86 86),Z1180,Z1180⟩,⟨Z2046,Z5918,Z2046,Z2046⟩,⟨Z2909,(R Z6558 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R Z621 u14 14),(R Z4181 u86 86),(R Z7587 u64 64),(R Z621 u14 14)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5234,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u112 Z2429 112),Z6105,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩,⟨⟨Z748,Z4673,(R Z7756 u30 30),Z748⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5407,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2665 u123 123),Z6270,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3412,Z6973,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7008 u64 64),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z4712,(R Z7812 u110 110),(R u1 Z819 1)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨Z2694,(R Z6312 u30 30),Z2694,Z2694⟩⟩,⟨⟨Z225,Z3696,(R (R Z7256 u30 30) u64 64),Z225⟩,⟨(R u53 Z1033 53),Z5007,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R Z6474 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z436 u105 105),Z3876,(R Z7447 u30 30),(R Z436 u105 105)⟩,⟨(R Z1233 u96 96),(R Z5140 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2182 106),Z5986,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),Z6621,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4302,(R (R Z7651 u30 30) u64 64),(R u78 Z689 78)⟩,⟨(R Z1471 u30 30),Z5301,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2490 112),Z6157,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3247,Z6860,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,Z7065,(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,(R Z4910 u86 86),(R (R Z7844 u108 108) u110 110),Z888⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨Z2716,Z6344,Z2716,Z2716⟩⟩,⟨⟨Z303,Z3749,Z7301,Z303⟩,⟨(R Z1100 u30 30),Z5047,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1986,Z5837,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z6505,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u43 43),Z4073,(R Z7481 u108 108),(R Z515 u43 43)⟩,⟨Z1302,(R Z5182 u86 86),Z1302,Z1302⟩,⟨(R (R Z2267 u43 43) u48 48),Z6034,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6677 u108 108),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z711,Z4408,(R (R Z7684 u64 64) u110 110),Z711⟩,⟨(R (R Z1548 u86 86) u96 96),Z5335,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2560,Z6201,Z2560,Z2560⟩,⟨Z3318,(R Z6913 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R Z7141 u110 110),(R u4 Z154 4)⟩,⟨(R u91 Z952 91),Z4934,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),Z5685,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R Z6386 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3795,(R (R Z7361 u30 30) u64 64),(R u4 Z339 4)⟩,⟨Z1160,(R Z5068 u86 86),Z1160,Z1160⟩,⟨Z2023,Z5869,Z2023,Z2023⟩,⟨Z2895,(R Z6541 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),(R Z4136 u86 86),(R Z7535 u110 110),(R u4 Z564 4)⟩,⟨Z1340,Z5204,Z1340,Z1340⟩,⟨(R Z2347 u105 105),Z6074,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3100 u123 123),Z6734,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z729,Z4529,(R (R Z7729 u64 64) u110 110),Z729⟩,⟨Z1594,Z5371,Z1594,Z1594⟩,⟨Z2623,Z6245,Z2623,Z2623⟩,⟨Z3357,(R Z6941 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3642,(R Z7192 u30 30),(R u68 Z174 68)⟩,⟨(R u4 Z990 4),Z4973,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z5727,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z6430 u108 108),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3833,(R Z7401 u30 30),(R u68 Z377 68)⟩,⟨Z1186,(R Z5104 u86 86),Z1186,Z1186⟩,⟨(R Z2056 u48 48),Z5954,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2916 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4188 u86 86),(R Z7611 u64 64),(R u78 Z629 78)⟩,⟨(R u32 Z1405 32),Z5257,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R u107 Z2433 107) 112),Z6114,(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6814 u110 110),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z754,Z4683,(R (R Z7763 u30 30) u110 110),Z754⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z6280 u110 110),Z2669,Z2669⟩,⟨Z3420,(R Z6981 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R Z6992 u30 30),(R u1 Z6 1)⟩,⟨(R u32 Z766 32),Z4691,(R Z7778 u110 110),(R u32 Z766 32)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨Z2674,Z6293,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z182 1),Z3675,(R Z7198 u110 110),(R u1 Z182 1)⟩,⟨(R u68 Z1008 68),Z4978,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u53 Z2760 53),(R Z6453 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,Z7425,(R u1 Z389 1)⟩,⟨(R u32 Z1197 32),(R Z5112 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2064 112),Z5965,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2921 57),Z6580,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4245,Z7636,(R u78 Z635 78)⟩,⟨(R u32 Z1413 32),Z5266,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u107 Z2438 107),Z6125,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3207 u110 110),(R Z6825 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7026 u64 64),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4725,(R Z7822 u64 64),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5560,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2701,Z6326,Z2701,Z2701⟩⟩,⟨⟨(R Z254 u14 14),Z3730,Z7266,(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),Z5030,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),Z5826,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),Z6486,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3881,(R (R Z7452 u30 30) u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1253 57),(R Z5147 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z5994,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z2950 57),Z6646,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4309,Z7658,(R (R u78 Z700 78) u110 110)⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6170,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3292,(R Z6878 u110 110),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3564,Z7107,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z916 u86 86),(R Z4918 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1831 4),Z5582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),Z6354,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z316,Z3776,Z7332,Z316⟩,⟨Z1134,Z5052,Z1134,Z1134⟩,⟨Z2001,Z5857,Z2001,Z2001⟩,⟨Z2866,(R Z6518 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4103,(R Z7488 u64 64),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1314 u30 30),(R Z5187 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2304,Z6046,Z2304,Z2304⟩,⟨Z3052,(R (R Z6688 u64 64) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z716,Z4417,(R (R Z7693 u30 30) u110 110),Z716⟩,⟨(R u32 Z1561 32),Z5355,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2584,(R Z6214 u108 108),Z2584,Z2584⟩,⟨Z3325,Z6923,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3614,(R Z7162 u64 64),(R u68 Z162 68)⟩,⟨Z966,Z4941,Z966,Z966⟩,⟨(R u53 Z1885 53),Z5696,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6402,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3803,(R Z7382 u64 64),(R u4 Z347 4)⟩,⟨Z1169,(R Z5074 u86 86),Z1169,Z1169⟩,⟨Z2028,Z5878,Z2028,Z2028⟩,⟨Z2902,(R (R Z6549 u30 30) u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z583 68),(R Z4167 u86 86),Z7567,(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),Z5224,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2401,(R Z6088 u110 110),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6760 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z736,Z4552,(R Z7738 u30 30),Z736⟩,⟨Z1599,Z5394,Z1599,Z1599⟩,⟨Z2645,(R Z6254 u30 30),Z2645,Z2645⟩,⟨Z3376,Z6956,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,Z7001,(R u1 Z11 1)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4697,(R Z7791 u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨Z2679,Z6301,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3683,(R Z7228 u30 30),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z4997,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z5742,Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z6458,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R Z7433 u64 64),(R u1 Z398 1)⟩,⟨Z1205,(R Z5130 u86 86),Z1205,Z1205⟩,⟨(R u112 Z2071 112),Z5973,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2928 57),(R Z6588 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z651,Z4252,(R Z7642 u64 64),Z651⟩,⟨(R u91 Z1424 91),Z5288,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2442,Z6133,Z2442,Z2442⟩,⟨(R Z3232 u64 64),(R Z6835 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R Z7032 u110 110),(R u65 Z34 65)⟩,⟨Z871,Z4730,(R Z7835 u108 108),Z871⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨Z2706,(R Z6333 u110 110),Z2706,Z2706⟩⟩,⟨⟨(R Z277 u86 86),Z3737,(R Z7287 u110 110),(R Z277 u86 86)⟩,⟨(R u117 Z1069 117),Z5034,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),Z5830,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),(R Z6491 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3885,Z7462,(R u106 Z476 106)⟩,⟨(R u121 Z1271 121),(R Z5169 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R Z6009 u108 108),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123)⟩,⟨(R u121 Z2973 121),(R Z6656 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4389,(R Z7666 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨Z1497,Z5310,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u112 Z3298 112),Z6898,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3581,(R Z7123 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z938 u27 27),Z4923,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z5586,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z6362 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z328,Z3783,Z7340,Z328⟩,⟨Z1150,Z5056,Z1150,Z1150⟩,⟨Z2007,Z5862,Z2007,Z2007⟩,⟨Z2882,Z6526,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z551 4),Z4115,Z7503,(R u4 Z551 4)⟩,⟨Z1328,(R Z5191 u86 86),Z1328,Z1328⟩,⟨Z2319,Z6057,Z2319,Z2319⟩,⟨(R Z3074 u64 64),(R Z6705 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z720,Z4497,(R Z7704 u64 64),Z720⟩,⟨Z1568,Z5361,Z1568,Z1568⟩,⟨Z2602,Z6226,Z2602,Z2602⟩,⟨Z3337,Z6929,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3620,(R Z7178 u30 30),(R u68 Z166 68)⟩,⟨(R u4 Z978 4),Z4948,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5700,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6410 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R (R Z7391 u64 64) u108 108),(R u68 Z361 68)⟩,⟨Z1177,(R Z5082 u86 86),Z1177,Z1177⟩,⟨Z2034,Z5906,Z2034,Z2034⟩,⟨Z2906,(R (R Z6554 u30 30) u110 110),Z2906,Z2906⟩⟩,⟨⟨Z599,(R Z4175 u86 86),(R Z7577 u64 64),Z599⟩,⟨(R u91 Z1384 91),Z5231,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2421,(R Z6100 u64 64),Z2421,Z2421⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6781,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z742,Z4643,(R (R Z7747 u30 30) u64 64),Z742⟩,⟨(R u32 Z1614 32),Z5404,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2660 u123 123),Z6261,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3384,(R Z6970 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7005 u110 110),(R u1 Z15 1)⟩,⟨Z811,Z4706,(R Z7796 u64 64),Z811⟩,⟨(R u106 Z1752 106),Z5530,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2689,Z6306,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R Z7244 u110 110),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),Z5001,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5746,Z1949,Z1949⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,Z7441,(R u65 Z418 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5135 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2079,Z5981,Z2079,Z2079⟩,⟨(R u121 Z2934 121),(R Z6609 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4297,(R (R Z7648 u30 30) u110 110),(R u78 Z683 78)⟩,⟨Z1447,Z5298,Z1447,Z1447⟩,⟨(R u107 Z2446 107),Z6142,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3237,(R (R Z6847 u30 30) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3536,Z7038,(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,(R Z4905 u86 86),(R (R Z7839 u64 64) u110 110),Z882⟩,⟨(R u107 Z1805 107),Z5574,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2713,Z6340,Z2713,Z2713⟩⟩,⟨⟨Z296,Z3743,(R Z7297 u30 30),Z296⟩,⟨(R Z1097 u30 30),Z5044,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1981,Z5834,Z1981,Z1981⟩,⟨(R u117 Z2836 117),(R Z6496 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3958,(R Z7475 u110 110),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1279 121),(R Z5179 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6022,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨(R u121 Z2977 121),(R Z6670 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z708,Z4405,(R Z7677 u64 64),Z708⟩,⟨Z1533,Z5329,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6189,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u112 Z3307 112),Z6908,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3587,(R (R Z7136 u30 30) u64 64),(R u4 Z150 4)⟩,⟨(R Z943 u27 27),Z4931,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1854 68),Z5681,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6378,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z333,Z3789,(R Z7353 u30 30),Z333⟩,⟨Z1154,(R Z5062 u86 86),Z1154,Z1154⟩,⟨Z2012,Z5866,Z2012,Z2012⟩,⟨Z2890,(R Z6534 u30 30),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z560 4),(R Z4133 u86 86),(R Z7522 u30 30),(R u4 Z560 4)⟩,⟨Z1337,Z5200,Z1337,Z1337⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6064 u30 30),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3093,Z6725,Z3093,Z3093⟩⟩,⟨⟨Z724,Z4507,(R Z7719 u110 110),Z724⟩,⟨(R u91 Z1591 91),Z5368,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2609,Z6237,Z2609,Z2609⟩,⟨Z3352,Z6937,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,Z7186,(R u68 Z171 68)⟩,⟨(R u4 Z986 4),Z4967,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z5705,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,Z7395,(R u68 Z371 68)⟩,⟨Z1181,(R Z5086 u86 86),Z1181,Z1181⟩,⟨(R Z2052 u48 48),Z5930,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2910,(R Z6561 u30 30),Z2910,Z2910⟩⟩,⟨⟨(R Z622 u14 14),(R Z4185 u86 86),(R Z7588 u30 30),(R Z622 u14 14)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5250,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u112 Z2430 112),Z6109,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3179 u64 64),(R Z6789 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z749,Z4675,(R (R Z7758 u30 30) u64 64),Z749⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5408,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6273 u108 108),Z2666,Z2666⟩,⟨Z3413,(R Z6978 u110 110),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7015 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4713,(R Z7816 u64 64),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),Z5538,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2697,Z6314,Z2697,Z2697⟩⟩,⟨⟨Z228,Z3725,Z7259,Z228⟩,⟨(R u53 Z1036 53),Z5008,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1962,Z5751,Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z6478 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3877,(R (R Z7448 u30 30) u108 108),Z440⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5142 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),(R Z5989 u30 30),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u123 123),Z6632,(R (R u121 (R Z2945 u105 105) 121) u123 123),(R (R u121 (R Z2945 u105 105) 121) u123 123)⟩⟩,⟨⟨(R u78 Z690 78),Z4303,Z7652,(R u78 Z690 78)⟩,⟨(R Z1472 u30 30),Z5302,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2500 112),Z6161,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R Z3258 u123 123),(R Z6862 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3543,Z7071,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z911 u86 86),(R Z4913 u86 86),(R (R (R Z7845 u64 64) u108 108) u110 110),(R Z911 u86 86)⟩,⟨(R u4 Z1822 4),Z5578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R Z6346 u64 64),Z2717,Z2717⟩⟩,⟨⟨Z304,Z3750,(R Z7303 u110 110),Z304⟩,⟨(R Z1101 u30 30),Z5048,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1992,Z5853,Z1992,Z1992⟩,⟨(R u117 Z2846 117),Z6506,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4077,(R Z7483 u110 110),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1309 u30 30),(R Z5183 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6037,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6681 u108 108),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z712,Z4409,Z7685,Z712⟩,⟨Z1553,Z5336,Z1553,Z1553⟩,⟨Z2576,Z6205,Z2576,Z2576⟩,⟨Z3319,Z6914,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,Z7142,(R u4 Z155 4)⟩,⟨(R u91 Z954 91),Z4935,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1865 u108 108),Z5686,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2739 117),Z6390,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3797,(R Z7366 u110 110),(R u4 Z340 4)⟩,⟨Z1161,(R Z5069 u86 86),Z1161,Z1161⟩,⟨Z2024,Z5870,Z2024,Z2024⟩,⟨Z2896,(R Z6542 u30 30),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z566 4),(R Z4141 u86 86),Z7536,(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5205,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨(R (R Z3101 u108 108) u123 123),Z6739,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z730,Z4533,(R Z7733 u30 30),Z730⟩,⟨Z1595,Z5372,Z1595,Z1595⟩,⟨Z2634,Z6246,Z2634,Z2634⟩,⟨Z3359,(R Z6942 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3645,Z7193,Z175⟩,⟨(R u68 Z999 68),Z4974,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1919,Z5728,Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z6441,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3835,(R Z7407 u110 110),(R u68 Z378 68)⟩,⟨(R u32 Z1187 32),(R Z5107 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2058 112),Z5957,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2917 57),(R (R Z6567 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4229,(R (R Z7629 u64 64) u110 110),(R u78 Z631 78)⟩,⟨(R u32 Z1406 32),Z5260,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R u107 Z2434 107) 112),Z6117,(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨(R Z3183 u30 30),Z6818,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z755,Z4685,(R (R Z7764 u30 30) u110 110),Z755⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6281,Z2670,Z2670⟩,⟨Z3422,Z6983,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R Z6995 u30 30),(R u1 Z7 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z4692,Z7779,(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1734 u42 42),Z5417,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z6294,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z186 1),Z3677,Z7199,(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z4991,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z5739,Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R Z6454 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,Z7428,(R u1 Z392 1)⟩,⟨Z1198,(R Z5113 u86 86),Z1198,Z1198⟩,⟨(R u112 Z2065 112),Z5966,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2922 57),(R Z6581 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z637,Z4247,(R Z7639 u110 110),Z637⟩,⟨(R Z1418 u27 27),Z5267,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u107 Z2439 107),Z6126,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3209 u110 110),(R Z6828 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R Z7027 u108 108) u110 110),(R u65 Z31 65)⟩,⟨Z859,Z4726,(R Z7825 u108 108),Z859⟩,⟨Z1792,Z5561,Z1792,Z1792⟩,⟨Z2703,Z6328,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z256 78),Z3732,(R Z7268 u110 110),(R u78 Z256 78)⟩,⟨(R u117 Z1064 117),Z5031,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z5827,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z6487,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3882,(R Z7457 u110 110),(R u106 Z470 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5166 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u107 Z2233 107),Z5997,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z2951 57),(R Z6649 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4310,(R Z7659 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1487,Z5307,Z1487,Z1487⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6173,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R u112 Z3293 112),(R Z6879 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,(R Z7108 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R Z4919 u86 86),Z917,Z917⟩,⟨(R u4 Z1833 4),Z5583,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6357,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z321,Z3778,(R Z7333 u30 30),Z321⟩,⟨Z1135,Z5053,Z1135,Z1135⟩,⟨Z2003,Z5859,Z2003,Z2003⟩,⟨Z2878,(R Z6520 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4104,Z7490,(R u107 (R u91 Z538 91) 107)⟩,⟨Z1320,(R Z5188 u86 86),Z1320,Z1320⟩,⟨Z2313,Z6049,Z2313,Z2313⟩,⟨Z3066,(R Z6694 u110 110),Z3066,Z3066⟩⟩,⟨⟨Z717,Z4469,(R (R Z7696 u30 30) u64 64),Z717⟩,⟨(R u32 Z1562 32),Z5357,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,(R Z6218 u110 110),Z2585,Z2585⟩,⟨Z3331,Z6924,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3615,(R (R Z7169 u64 64) u110 110),(R u68 Z163 68)⟩,⟨Z970,Z4944,Z970,Z970⟩,⟨(R u53 Z1888 53),Z5697,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6405,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R Z7384 u110 110),(R u4 Z351 4)⟩,⟨Z1172,(R Z5076 u86 86),Z1172,Z1172⟩,⟨Z2029,Z5882,Z2029,Z2029⟩,⟨Z2903,(R (R Z6550 u30 30) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z586 68),(R Z4168 u86 86),(R Z7568 u30 30),(R u68 Z586 68)⟩,⟨(R u91 Z1378 91),Z5227,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z6093,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6767,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z737,Z4629,(R Z7739 u30 30),Z737⟩,⟨(R Z1603 u96 96),Z5395,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2646,(R Z6256 u30 30),Z2646,Z2646⟩,⟨Z3378,(R Z6958 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z7002,(R u1 Z12 1)⟩,⟨(R u112 Z791 112),Z4701,(R Z7792 u110 110),(R u112 Z791 112)⟩,⟨(R u106 Z1746 106),Z5527,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2680,Z6302,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3684,Z7229,(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z4998,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1944,Z5743,Z1944,Z1944⟩,⟨(R u117 Z2781 117),Z6461,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3864,(R Z7434 u30 30),(R u1 Z402 1)⟩,⟨Z1215,(R Z5132 u86 86),Z1215,Z1215⟩,⟨Z2072,Z5974,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z6592,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4267,(R Z7643 u30 30),(R u78 Z679 78)⟩,⟨(R u91 Z1429 91),Z5289,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,Z6134,Z2443,Z2443⟩,⟨(R Z3233 u64 64),(R Z6838 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3531,(R (R Z7033 u64 64) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z875,Z4731,(R (R Z7836 u64 64) u108 108),Z875⟩,⟨(R u107 Z1799 107),Z5565,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2707,(R Z6334 u110 110),Z2707,Z2707⟩⟩,⟨⟨Z281,Z3738,(R (R Z7289 u64 64) u110 110),Z281⟩,⟨(R Z1070 u86 86),Z5035,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u117 Z2833 117),(R Z6492 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3886,(R Z7464 u110 110),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5170 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6010 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨(R u121 Z2974 121),Z6664,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4397,Z7671,Z705⟩,⟨Z1498,Z5311,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6181,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3301,(R Z6900 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3582,(R Z7129 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,Z4925,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5655,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z6364 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z329,Z3784,(R Z7342 u64 64),Z329⟩,⟨Z1151,(R Z5057 u86 86),Z1151,Z1151⟩,⟨Z2008,Z5863,Z2008,Z2008⟩,⟨(R Z2883 u64 64),(R Z6529 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4119,(R Z7508 u110 110),(R u4 Z554 4)⟩,⟨Z1331,(R Z5192 u86 86),Z1331,Z1331⟩,⟨Z2320,Z6058,Z2320,Z2320⟩,⟨(R Z3075 u64 64),(R Z6710 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z721,Z4501,Z7706,Z721⟩,⟨Z1569,Z5362,Z1569,Z1569⟩,⟨Z2606,(R Z6229 u64 64),Z2606,Z2606⟩,⟨Z3339,(R Z6931 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,Z7180,(R u68 Z168 68)⟩,⟨(R u4 Z980 4),Z4949,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5701,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R Z6412 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3826,(R Z7392 u110 110),(R u68 Z365 68)⟩,⟨Z1178,(R Z5083 u86 86),Z1178,Z1178⟩,⟨Z2036,Z5910,Z2036,Z2036⟩,⟨Z2907,(R (R Z6556 u30 30) u110 110),Z2907,Z2907⟩⟩,⟨⟨Z612,(R Z4177 u86 86),(R Z7584 u110 110),Z612⟩,⟨(R (R u91 Z1389 91) u123 123),Z5232,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2424 u43 43) u48 48),Z6101,(R (R Z2424 u43 43) u48 48),(R (R Z2424 u43 43) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6783 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z745,Z4645,(R (R Z7753 u30 30) u64 64),Z745⟩,⟨(R u32 Z1623 32),Z5405,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2661 u123 123),Z6265,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3385,Z6971,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7006,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4707,(R Z7802 u64 64),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),Z5531,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2690,(R Z6309 u30 30),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z218 65),Z3690,(R Z7248 u30 30),(R u65 Z218 65)⟩,⟨(R u53 Z1030 53),Z5004,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1951,Z5747,Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z6470,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R Z7444 u30 30),(R u65 Z424 65)⟩,⟨(R Z1231 u86 86),(R Z5136 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),(R Z6613 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4299,(R Z7649 u30 30),(R u78 Z684 78)⟩,⟨(R Z1469 u30 30),Z5299,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2488 112),(R Z6149 u108 108),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3245,(R Z6852 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3538,(R Z7048 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,(R Z4907 u86 86),(R Z7841 u64 64),Z885⟩,⟨(R u107 Z1808 107),Z5575,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2714,Z6341,Z2714,Z2714⟩⟩,⟨⟨Z301,Z3745,Z7298,Z301⟩,⟨(R Z1098 u30 30),Z5045,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1982,Z5835,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z6498,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z4049 u86 86),Z7477,Z493⟩,⟨(R u121 Z1280 121),(R Z5180 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),Z6029,(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6674 u108 108) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z709,Z4406,(R (R Z7681 u64 64) u108 108),Z709⟩,⟨(R u78 Z1536 78),Z5332,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6193 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3312 u96 96),Z6909,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3589,Z7139,(R u4 Z151 4)⟩,⟨(R u91 Z948 91),Z4932,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z5682,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z6381 u108 108),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3793,(R (R Z7358 u30 30) u110 110),Z334⟩,⟨Z1155,(R Z5065 u86 86),Z1155,Z1155⟩,⟨Z2018,Z5867,Z2018,Z2018⟩,⟨Z2893,(R Z6536 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z561 4),(R Z4134 u86 86),(R (R Z7527 u30 30) u110 110),(R u4 Z561 4)⟩,⟨Z1338,Z5202,Z1338,Z1338⟩,⟨(R Z2345 u110 110),Z6066,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3096,(R Z6727 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z725,Z4509,(R Z7724 u108 108),Z725⟩,⟨(R u91 Z1592 91),Z5369,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3353,Z6938,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3639,Z7190,(R u68 Z172 68)⟩,⟨(R u4 Z987 4),Z4968,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z5706,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6428,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R Z7396 u64 64),(R u68 Z372 68)⟩,⟨Z1182,(R Z5087 u86 86),Z1182,Z1182⟩,⟨Z2053,(R Z5934 u108 108),Z2053,Z2053⟩,⟨Z2911,(R Z6562 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R Z623 u14 14),(R Z4186 u86 86),(R (R Z7596 u30 30) u64 64),(R Z623 u14 14)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5254,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u112 Z2431 112),Z6110,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6792 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z751,Z4677,(R (R (R Z7759 u30 30) u108 108) u110 110),Z751⟩,⟨(R (R u32 Z1631 32) u64 64),Z5409,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2667,(R Z6274 u108 108),Z2667,Z2667⟩,⟨Z3415,Z6979,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7018 u110 110),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4718,(R Z7817 u64 64),(R u65 Z843 65)⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨Z2698,Z6317,Z2698,Z2698⟩⟩,⟨⟨(R Z249 u14 14),Z3726,(R Z7261 u110 110),(R Z249 u14 14)⟩,⟨(R u53 Z1038 53),Z5009,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨(R u53 Z2809 53),Z6481,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3878,(R (R Z7449 u30 30) u110 110),(R Z461 u14 14)⟩,⟨Z1235,(R Z5144 u86 86),Z1235,Z1235⟩,⟨(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),(R Z5990 u30 30),(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110)⟩,⟨Z2946,(R Z6633 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z692 78),Z4304,Z7653,(R u78 Z692 78)⟩,⟨Z1473,Z5303,Z1473,Z1473⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z6162,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨(R Z3259 u123 123),(R Z6865 u110 110),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3547,(R Z7072 u30 30),Z88⟩,⟨(R Z913 u86 86),(R Z4915 u86 86),(R (R Z7850 u64 64) u110 110),(R Z913 u86 86)⟩,⟨(R u4 Z1825 4),Z5579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,(R Z6348 u64 64),Z2718,Z2718⟩⟩,⟨⟨Z306,Z3756,Z7304,Z306⟩,⟨(R Z1102 u30 30),Z5049,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1995,Z5854,Z1995,Z1995⟩,⟨(R u117 Z2847 117),Z6510,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4079,(R Z7484 u110 110),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1310 u30 30),(R Z5184 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u57 Z3000 57),(R Z6682 u108 108),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z713,Z4411,(R Z7686 u64 64),Z713⟩,⟨(R u32 Z1555 32),Z5337,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,Z6206,Z2581,Z2581⟩,⟨Z3321,(R Z6916 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3595,(R Z7148 u110 110),(R u4 Z156 4)⟩,⟨Z956,Z4936,Z956,Z956⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6393,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3799,Z7367,(R u4 Z341 4)⟩,⟨Z1163,(R Z5070 u86 86),Z1163,Z1163⟩,⟨Z2025,Z5871,Z2025,Z2025⟩,⟨Z2899,(R Z6545 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z574 68),(R Z4145 u86 86),(R Z7562 u110 110),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),Z5206,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6081 u108 108),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3102 u108 108) u123 123),(R Z6747 u64 64),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z731,Z4536,(R Z7735 u30 30),Z731⟩,⟨(R u91 Z1596 91),Z5391,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,Z6249,Z2635,Z2635⟩,⟨Z3372,Z6943,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3647,Z7194,(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),Z4975,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z6442,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,(R Z7413 u30 30),(R u68 Z379 68)⟩,⟨(R u32 Z1190 32),(R Z5109 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2059,Z5958,Z2059,Z2059⟩,⟨(R u57 Z2918 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4231,(R Z7631 u64 64),(R u78 Z632 78)⟩,⟨(R u32 Z1407 32),Z5263,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2435 112),Z6118,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3197,(R Z6819 u30 30),Z3197,Z3197⟩⟩,⟨⟨Z756,Z4687,(R (R (R Z7765 u30 30) u64 64) u110 110),Z756⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6282,Z2671,Z2671⟩,⟨Z3424,(R Z6988 u110 110),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R Z6997 u30 30) u110 110),(R u1 Z8 1)⟩,⟨(R u78 Z785 78),Z4693,(R Z7783 u110 110),(R u78 Z785 78)⟩,⟨(R Z1736 u42 42),Z5521,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2677,Z6297,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3680,Z7200,(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z4994,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5740,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z6455 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R Z7430 u110 110),(R u1 Z395 1)⟩,⟨(R u32 Z1200 32),(R Z5114 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2067 112),Z5969,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2926 57),(R Z6582 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z639,Z4249,Z7640,Z639⟩,⟨(R u91 Z1422 91),Z5286,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u107 Z2440 107),(R Z6129 u30 30),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3211,Z6831,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R Z7030 u64 64) u108 108),(R u65 Z32 65)⟩,⟨Z864,Z4727,(R (R Z7826 u64 64) u108 108),Z864⟩,⟨(R u107 Z1793 107),Z5562,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2704,(R Z6329 u108 108),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z263 78),Z3733,(R Z7279 u110 110),(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),Z5032,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1974 u110 110),Z5828,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2820 53),(R Z6489 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3883,Z7458,(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5167 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),Z6002,(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123)⟩,⟨(R u57 Z2953 57),(R Z6652 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4311,Z7661,(R (R u78 Z702 78) u110 110)⟩,⟨Z1495,Z5308,Z1495,Z1495⟩,⟨Z2507,Z6174,Z2507,Z2507⟩,⟨Z3295,(R Z6883 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,(R Z7114 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z924,(R Z4920 u86 86),Z924,Z924⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6358,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z3780,Z7334,Z323⟩,⟨Z1137,Z5054,Z1137,Z1137⟩,⟨Z2004,Z5860,Z2004,Z2004⟩,⟨(R Z2880 u64 64),Z6521,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,Z4109,Z7499,Z546⟩,⟨Z1325,(R Z5189 u86 86),Z1325,Z1325⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨Z3072,(R Z6696 u110 110),Z3072,Z3072⟩⟩,⟨⟨Z718,Z4489,(R Z7701 u110 110),Z718⟩,⟨(R u32 Z1563 32),Z5359,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2598,Z6221,Z2598,Z2598⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3617,(R Z7171 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z4946,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z5698,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z6406,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3808,(R Z7387 u64 64),(R u4 Z352 4)⟩,⟨Z1175,(R Z5077 u86 86),Z1175,Z1175⟩,⟨Z2030,Z5894,Z2030,Z2030⟩,⟨Z2904,(R (R Z6552 u30 30) u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z589 68),(R Z4169 u86 86),(R Z7574 u110 110),(R u68 Z589 68)⟩,⟨(R u91 Z1379 91),Z5229,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,Z6094,Z2416,Z2416⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6775 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z738,Z4633,(R (R Z7740 u30 30) u64 64),Z738⟩,⟨(R u32 Z1611 32),Z5396,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,Z6257,Z2649,Z2649⟩,⟨Z3380,(R Z6961 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,Z7003,(R u1 Z13 1)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4703,(R (R Z7793 u64 64) u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u106 Z1749 106),Z5528,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,Z6304,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3686,(R Z7234 u110 110),(R u65 Z212 65)⟩,⟨Z1018,Z4999,Z1018,Z1018⟩,⟨Z1945,Z5744,Z1945,Z1945⟩,⟨(R u117 Z2782 117),Z6462,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3866,(R Z7439 u108 108),(R u1 Z404 1)⟩,⟨Z1218,(R Z5133 u86 86),Z1218,Z1218⟩,⟨(R u112 Z2073 112),Z5977,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2931 121),Z6594,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4281,(R Z7646 u30 30),(R u78 Z680 78)⟩,⟨(R u91 Z1430 91),Z5290,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u107 Z2444 107),Z6137,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R Z3234 u64 64),(R Z6839 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3533,(R Z7035 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,Z4732,(R Z7837 u110 110),Z877⟩,⟨(R u107 Z1802 107),Z5572,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2709,(R Z6336 u110 110),Z2709,Z2709⟩⟩,⟨⟨Z289,Z3739,Z7290,Z289⟩,⟨Z1079,Z5042,Z1079,Z1079⟩,⟨Z1978,Z5832,Z1978,Z1978⟩,⟨(R u117 Z2834 117),(R Z6493 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3926,(R Z7467 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5171 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),Z6018,(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6666,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z706,Z4402,(R Z7672 u64 64),Z706⟩,⟨Z1499,Z5312,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6182,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3302 112),Z6902,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,(R (R Z7132 u30 30) u108 108),(R u4 Z144 4)⟩,⟨(R Z941 u27 27),Z4926,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),Z5659,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6369,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,Z3786,(R Z7349 u110 110),Z330⟩,⟨Z1152,(R Z5059 u86 86),Z1152,Z1152⟩,⟨Z2009,Z5864,Z2009,Z2009⟩,⟨(R Z2884 u64 64),(R Z6530 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4125 u86 86),(R Z7511 u64 64),(R u4 Z555 4)⟩,⟨Z1335,Z5194,Z1335,Z1335⟩,⟨Z2321,(R Z6061 u30 30),Z2321,Z2321⟩,⟨Z3089,Z6716,Z3089,Z3089⟩⟩,⟨⟨Z722,Z4503,(R Z7708 u110 110),Z722⟩,⟨Z1573,Z5365,Z1573,Z1573⟩,⟨Z2607,Z6233,Z2607,Z2607⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,Z7182,(R u68 Z169 68)⟩,⟨(R u4 Z982 4),Z4950,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5702,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6413,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,(R Z7393 u110 110),(R u68 Z366 68)⟩,⟨Z1179,(R Z5084 u86 86),Z1179,Z1179⟩,⟨Z2040,(R Z5914 u30 30),Z2040,Z2040⟩,⟨Z2908,(R Z6557 u30 30),Z2908,Z2908⟩⟩,⟨⟨Z615,(R Z4179 u86 86),Z7586,Z615⟩,⟨(R (R u91 Z1390 91) u123 123),Z5233,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6102,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6785,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z746,Z4646,(R (R Z7755 u30 30) u110 110),Z746⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5406,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),Z6266,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3388,(R Z6972 u30 30),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7007,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4710,Z7805,(R u1 Z817 1)⟩,⟨Z1761,Z5536,Z1761,Z1761⟩,⟨Z2693,(R Z6310 u30 30),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3691,(R (R Z7253 u30 30) u110 110),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),Z5006,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5748,Z1954,Z1954⟩,⟨Z2806,(R Z6473 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R Z7446 u30 30),(R u65 Z430 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5137 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u57 Z2102 57),Z5985,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),Z6617,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4301,(R Z7650 u30 30),(R u78 Z686 78)⟩,⟨(R Z1470 u30 30),Z5300,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2489 112),(R Z6150 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3246,(R Z6859 u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3539,(R Z7049 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,(R Z4909 u86 86),(R (R Z7843 u108 108) u110 110),Z887⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨Z2715,Z6342,Z2715,Z2715⟩⟩,⟨⟨Z302,Z3746,Z7299,Z302⟩,⟨Z1099,Z5046,Z1099,Z1099⟩,⟨Z1984,Z5836,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6501,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4053,(R (R Z7479 u108 108) u110 110),(R Z514 u27 27)⟩,⟨Z1288,(R Z5181 u86 86),Z1288,Z1288⟩,⟨(R (R Z2266 u42 42) u43 43),Z6033,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u121 Z2979 121),(R (R Z6676 u108 108) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z710,Z4407,(R Z7682 u110 110),Z710⟩,⟨(R u78 Z1545 78),Z5334,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6197,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,(R Z7140 u108 108),(R u4 Z152 4)⟩,⟨Z950,Z4933,Z950,Z950⟩,⟨(R u68 Z1860 68),Z5684,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z6382 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3794,(R Z7359 u30 30),(R u4 Z335 4)⟩,⟨Z1158,(R Z5067 u86 86),Z1158,Z1158⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨Z2894,(R Z6537 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z563 4),(R Z4135 u86 86),(R (R Z7530 u30 30) u64 64),(R u4 Z563 4)⟩,⟨Z1339,Z5203,Z1339,Z1339⟩,⟨(R (R Z2346 u105 105) u110 110),Z6069,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨(R (R Z3099 u108 108) u123 123),(R Z6730 u64 64),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z728,Z4510,(R Z7728 u110 110),Z728⟩,⟨Z1593,Z5370,Z1593,Z1593⟩,⟨Z2613,Z6241,Z2613,Z2613⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3641,Z7191,(R u68 Z173 68)⟩,⟨(R u4 Z989 4),Z4971,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z5707,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R Z6429 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3832,(R Z7397 u64 64),(R u68 Z373 68)⟩,⟨(R u32 Z1184 32),(R Z5103 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2055 u48 48),Z5953,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),(R Z6564 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4187 u86 86),(R Z7601 u110 110),(R u78 Z628 78)⟩,⟨Z1394,Z5255,Z1394,Z1394⟩,⟨(R u112 (R u107 Z2432 107) 112),Z6113,(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6798,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z752,Z4681,(R (R (R Z7762 u30 30) u64 64) u108 108),Z752⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5410,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2668,(R Z6277 u110 110),Z2668,Z2668⟩,⟨Z3417,Z6980,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7021 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4720,(R Z7818 u108 108),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z5540,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2699,Z6321,Z2699,Z2699⟩⟩,⟨⟨(R Z250 u14 14),Z3727,Z7262,(R Z250 u14 14)⟩,⟨(R u53 Z1041 53),Z5010,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,Z5823,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z6482,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3879,(R Z7450 u30 30),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),(R Z5145 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),(R Z5992 u30 30),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6634 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4305,(R Z7656 u110 110),(R u78 Z695 78)⟩,⟨Z1475,Z5304,Z1475,Z1475⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z6165 u64 64),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R Z3260 u123 123),Z6871,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R Z7077 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R Z4916 u86 86),(R (R Z7851 u64 64) u110 110),Z914⟩,⟨(R u4 Z1827 4),Z5580,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6350,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z307,Z3763,Z7305,Z307⟩,⟨Z1129,Z5050,Z1129,Z1129⟩,⟨Z1998,Z5855,Z1998,Z1998⟩,⟨(R u117 Z2848 117),(R Z6513 u108 108),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4097,(R (R Z7485 u64 64) u110 110),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1311 u30 30),(R Z5185 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2297,Z6041,Z2297,Z2297⟩,⟨(R u57 Z3001 57),(R (R Z6685 u64 64) u108 108),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z714,Z4413,(R Z7687 u64 64),Z714⟩,⟨(R u32 Z1556 32),Z5338,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,Z6210,Z2582,Z2582⟩,⟨Z3323,Z6917,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7151 u64 64),(R u4 Z158 4)⟩,⟨(R u91 Z958 91),Z4938,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1874 53),Z5694,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3800,(R Z7373 u110 110),(R u4 Z345 4)⟩,⟨Z1165,(R Z5071 u86 86),Z1165,Z1165⟩,⟨Z2026,Z5872,Z2026,Z2026⟩,⟨Z2900,(R Z6546 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z577 68),(R Z4157 u86 86),(R (R Z7563 u64 64) u110 110),(R u68 Z577 68)⟩,⟨(R u91 Z1372 91),Z5207,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6082 u108 108),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R (R Z3103 u108 108) u123 123),Z6756,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z732,Z4541,(R (R Z7736 u30 30) u108 108),Z732⟩,⟨(R u91 Z1597 91),Z5392,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2636,Z6250,Z2636,Z2636⟩,⟨Z3373,(R Z6945 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3651,Z7196,(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),Z4976,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,⟨(R u53 Z2758 53),Z6449,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,Z3841,Z7423,Z384⟩,⟨(R u32 Z1191 32),(R Z5110 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2061 112),Z5961,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2919 57),Z6569,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4233,(R Z7633 u30 30),(R u78 Z633 78)⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨(R u112 Z2436 112),Z6121,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3199,Z6821,Z3199,Z3199⟩⟩,⟨⟨Z758,Z4689,(R (R Z7767 u30 30) u64 64),Z758⟩,⟨(R u65 Z1698 65),Z5414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6285,Z2672,Z2672⟩,⟨Z3425,Z6989,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39143 ok39143)
