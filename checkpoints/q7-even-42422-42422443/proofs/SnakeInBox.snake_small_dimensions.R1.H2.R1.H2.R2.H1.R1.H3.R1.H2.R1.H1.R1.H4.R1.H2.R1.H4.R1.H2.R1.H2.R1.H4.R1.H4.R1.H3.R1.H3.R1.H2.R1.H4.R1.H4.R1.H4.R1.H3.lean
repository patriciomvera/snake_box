import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s18754 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139653278367796) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 1153029266142167052) (lf 11879653541) (lf 11879653541)) (lf 135804250415255) (lf 3277077)) (node (node (lf 1138699) (lf 126458467942502) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 7010483406417541988374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 108203214755541699262988326) (lf 3539307)) (node (node (lf 1220755) (lf 1022407285433204758) (lf 1220755) (lf 1220755)) (node (lf 17248428193) (lf 1153025969217847332) (lf 17248428193) (lf 17248428193)) (lf 7584210991) (lf 17046741044)) (node (node (lf 1812127759) (lf 1022421580829409328) (lf 1812127759) (lf 1812127759)) (lf 114912724082829) (lf 17114783959) (lf 14361722924))) (node (node (node (lf 1597579) (lf 1144039661892304950) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1153006176531857422) (lf 1433647) (lf 1433647)) (lf 16711885001) (lf 3522861)) (node (node (lf 9887797121270329483268) (lf 1117019159747559526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1515577) (lf 7674566195271317061658) (lf 1515577) (lf 1515577)) (lf 62129454227529) (lf 3219847)) (node (node (lf 3825410069) (lf 1022421579353014298) (lf 3825410069) (lf 3825410069)) (node (lf 15369609413) (lf 1153040263674527792) (lf 15369609413) (lf 15369609413)) (lf 13577312605488510992432) (lf 17046741050)) (node (node (lf 11208532131) (lf 140754334187576) (lf 11208532131) (lf 11208532131)) (lf 14027415695) (lf 9445854497302812360920) (lf 139651667558444))) (node (node (node (lf 188423) (lf 14630748218) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1153030365788028942) (lf 1450033) (lf 1450033)) (lf 761889) (lf 3440955)) (node (node (lf 3288473613) (lf 1022424876948422668) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 8560036935707285307424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9150666052578913616040) (lf 14630821932)) (node (node (lf 14698111115) (lf 1022425977802244128) (lf 14698111115) (lf 14698111115)) (node (lf 7047028805) (lf 8117540284307098763344) (lf 7047028805) (lf 7047028805)) (lf 2007267) (lf 14630822012)) (node (node (lf 125355601207428) (lf 1022435875957178438) (lf 125355601207428) (lf 125355601207428)) (lf 16174948497) (lf 141304358887615) (lf 8486322024702932336686))) (node (node (node (lf 1106053) (lf 1144039663368699980) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 1153018271562596372) (lf 3691421747) (lf 3691421747)) (lf 57731139018789) (lf 3277139)) (node (node (lf 1543675923) (lf 140752723230734) (lf 1543675923) (lf 1543675923)) (node (lf 2105535) (lf 1153030366995988512) (lf 2105535) (lf 2105535)) (lf 9224444023323630321834) (lf 1026916381478387758)) (node (node (lf 1810593) (lf 1022438072698765348) (lf 1810593) (lf 1810593)) (lf 13758980291) (lf 8121131109) (lf 139653412601863)) (node (node (lf 8486322024707295297670) (lf 140753059471464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443482329) (lf 3260681) (lf 1144046258425298990)))) (node (node (node (node (lf 286731) (lf 17046667316) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 5903624714399380570126) (lf 15637815465) (lf 15637815465)) (lf 972895731106496662) (lf 3211543)) (node (node (lf 5033385995) (lf 139654084640880) (lf 5033385995) (lf 5033385995)) (node (lf 101717107859607) (lf 1153009475603660822) (lf 101717107859607) (lf 101717107859607)) (lf 135805189808295) (lf 3441009)) (node (node (lf 118209782145171) (lf 1022424877619511318) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570617411) (lf 6789194543922755797030) (lf 5570617411) (lf 5570617411)) (lf 1974511) (lf 1080963975053443126)) (node (node (lf 221199) (lf 1022435874480783408) (lf 221199) (lf 221199)) (lf 130306155323589) (lf 16577650871) (lf 136347495333932))) (node (node (node (lf 7158066364012550996100) (lf 1144046258962169910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 7674566188674247294990) (lf 34637770711055) (lf 34637770711055)) (lf 1126020867820241050) (lf 3309873)) (node (node (lf 1171471) (lf 139654083870832) (lf 1171471) (lf 1171471)) (node (lf 11511025036863824265240) (lf 1153018271965249562) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108807751488355205353373736) (lf 3441021)) (node (node (lf 5973155865) (lf 1022431474957811738) (lf 5973155865) (lf 5973155865)) (node (lf 12027736542807803314182) (lf 1153035866164822072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141303419314353) (lf 1026932874287022156)) (node (node (lf 12013854883) (lf 1022435875420307518) (lf 12013854883) (lf 12013854883)) (lf 114362766901390) (lf 9445854497302006923448) (lf 14630748204))) (node (node (node (lf 1237127) (lf 139654083772474) (lf 1237127) (lf 1237127)) (node (lf 62125695672337) (lf 1153049057485979662) (lf 62125695672337) (lf 62125695672337)) (lf 6241853521) (lf 3547567)) (node (node (lf 5436219409) (lf 1022438071088152588) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 7674638256163890004000) (lf 1564735) (lf 1564735)) (lf 2056429) (lf 136347495268359)) (node (node (lf 1319067) (lf 1044959918857977888) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 1153042465382170712) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 17047437447)) (node (node (lf 88859811084653856798556166) (lf 140754334302278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 185823035670546) (lf 1153061709118554302) (lf 139649654145070))) (node (node (node (lf 1646727) (lf 131956026818672) (lf 1646727) (lf 1646727)) (node (lf 12282388627) (lf 1153042460818767892) (lf 12282388627) (lf 12282388627)) (lf 130307766132933) (lf 3375461)) (node (node (lf 10403094675) (lf 1022405086275698708) (lf 10403094675) (lf 10403094675)) (node (lf 12819243169) (lf 1153035864554209312) (lf 12819243169) (lf 12819243169)) (lf 7584194637) (lf 95666438111278)) (node (node (lf 1810573) (lf 1022413883576811558) (lf 1810573) (lf 1810573)) (lf 1794251) (lf 7852564533) (lf 139654083944560)) (node (node (lf 3825541159) (lf 1153006176397639692) (lf 3825541159) (lf 3825541159)) (lf 16443449493) (lf 3195149) (lf 918834384642424884)))) (node (node (node (node (lf 1138821) (lf 1144026467752575030) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 7010438366023221690382) (lf 3154485291) (lf 3154485291)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 13624254603) (lf 8855473108646722584676) (lf 13624254603) (lf 13624254603)) (node (lf 105015642742935) (lf 8560145016600784257046) (lf 105015642742935) (lf 105015642742935)) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 963870386017198214) (lf 1022438071759241238) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8338874188302428700867) (lf 1153042462026727462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911023) (lf 139650190983175)) (node (node (lf 516119) (lf 140754334122032) (lf 516119) (lf 516119)) (lf 130305886822541) (lf 13872496543863466164280) (lf 119858981683244))) (node (node (node (lf 303109) (lf 117661435002938) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 1153009475066789902) (lf 97318524477583) (lf 97318524477583)) (lf 1810525) (lf 3424567)) (node (node (lf 11745222795) (lf 1022399588180606988) (lf 11745222795) (lf 11745222795)) (node (lf 12416639129) (lf 1153049058291286042) (lf 12416639129) (lf 12416639129)) (lf 132506789388457) (lf 100064484048903)) (node (node (lf 14563877015) (lf 140752723329050) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 1153042463637340222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9445818464107210014896) (lf 139651668025420)) (node (node (lf 55528894341157) (lf 1022425980218163268) (lf 55528894341157) (lf 55528894341157)) (lf 130855441318030) (lf 2089211) (lf 139653412601900))) (node (node (node (lf 335879) (lf 117661435396172) (lf 335879) (lf 335879)) (node (lf 11216124826914660876304) (lf 1153003977911222292) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1859683) (lf 3162439)) (node (node (lf 14026940559) (lf 1022405085873045518) (lf 14026940559) (lf 14026940559)) (node (lf 4228309039) (lf 7674674284960909033504) (lf 4228309039) (lf 4228309039)) (lf 2056431) (lf 17046011911)) (node (node (lf 14832328853) (lf 747687706351681572) (lf 14832328853) (lf 14832328853)) (lf 14027399365) (lf 2056403) (lf 1117018059967332359)) (node (node (lf 127005875314855) (lf 140752723771472) (lf 127005875314855) (lf 127005875314855)) (lf 14698602707) (lf 17249067249) (lf 1080983769014206510))) (node (node (node (lf 1646725) (lf 1035953272982913124) (lf 1646725) (lf 1646725)) (node (lf 11363716797751741530132) (lf 7010456384819777716246) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9003074085041039229092) (lf 3359079)) (node (node (lf 12013756563) (lf 1022421578950361108) (lf 12013756563) (lf 12013756563)) (node (lf 1515681) (lf 1153049058693939232) (lf 1515681) (lf 1515681)) (lf 7315693613) (lf 112159112134708)) (node (node (lf 4228128795) (lf 1022425978204897318) (lf 4228128795) (lf 4228128795)) (lf 1679437) (lf 8121147495) (lf 139654620815480)) (node (node (lf 7046766629) (lf 7010483400919983849484) (lf 7046766629) (lf 7046766629)) (lf 990910679371776148) (lf 3326221) (lf 117661435002932)))) (node (node (node (node (lf 1204359) (lf 1080983769551077430) (lf 1204359) (lf 1204359)) (node (lf 95668988559498) (lf 1153003977508569102) (lf 95668988559498) (lf 95668988559498)) (lf 14564384969) (lf 3309863)) (node (node (lf 7453250302387237781643) (lf 1144050660095754340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 1153042460952985622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731273498697) (lf 3408249)) (node (node (lf 2214797335) (lf 1022405086678351898) (lf 2214797335) (lf 2214797335)) (node (lf 11953940561512800755716) (lf 1153029268558086192) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1974385) (lf 126452763508794)) (node (node (lf 270353) (lf 1022435875017654328) (lf 270353) (lf 270353)) (lf 8707800064226900869260) (lf 141303956185305) (lf 117661435002924))) (node (node (node (lf 1351813) (lf 17047404602) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 1153018271159943182) (lf 105015105872015) (lf 105015105872015)) (lf 14832853197) (lf 3309881)) (node (node (lf 2214731791) (lf 1022408384273760268) (lf 2214731791) (lf 2214731791)) (node (lf 16711622825) (lf 8560027928508030550048) (lf 16711622825) (lf 16711622825)) (lf 9150666052579048063144) (lf 3490021383)) (node (node (lf 14564139161) (lf 1022413883174158368) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 1153042464039993412) (lf 5973286983) (lf 5973286983)) (lf 9445818463007429755056) (lf 17047404677)) (node (node (lf 92370051022980) (lf 1044959921273897028) (lf 92370051022980) (lf 92370051022980)) (lf 12396716465226405969936) (lf 1711436586065690716) (lf 17046667308))) (node (node (node (lf 598033) (lf 139652608131148) (lf 598033) (lf 598033)) (node (lf 16174686377) (lf 7010483405318030360596) (lf 16174686377) (lf 16174686377)) (lf 1892579) (lf 3293511)) (node (node (lf 14027071633) (lf 1022431474152505358) (lf 14027071633) (lf 14027071633)) (node (lf 140200551833775) (lf 1153025968949411872) (lf 140200551833775) (lf 140200551833775)) (lf 1859755) (lf 95666437570606)) (node (node (lf 10805747853) (lf 1022424878559035428) (lf 10805747853) (lf 10805747853)) (lf 15638077641) (lf 1728691) (lf 1080990363332509798)) (node (node (lf 6715398561535624495238) (lf 140752723837016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14698569875) (lf 3383707) (lf 1144039661355434030))) (node (node (node (lf 1384601) (lf 139654084608112) (lf 1384601) (lf 1384601)) (node (lf 34638441930775) (lf 6051252714582900473878) (lf 34638441930775) (lf 34638441930775)) (lf 57731273252903) (lf 3309929)) (node (node (lf 1243006692703223812) (lf 1044959918052671508) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 2105505) (lf 1153018272636338212) (lf 2105505) (lf 2105505)) (lf 16175177933) (lf 126452763508788)) (node (node (lf 270359) (lf 1044959919260631078) (lf 270359) (lf 270359)) (lf 51132727140421) (lf 16712130791) (lf 1116988373152940076)) (node (node (lf 11342766245) (lf 7231862344203410636812) (lf 11342766245) (lf 11342766245)) (lf 1098999269854576788) (lf 3293455) (lf 17047404596))))) (node (node (node (node (node (lf 155655) (lf 139653412601908) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 1153035863212032012) (lf 12416524453) (lf 12416524453)) (lf 118211661586583) (lf 3293461)) (node (node (lf 1006739467) (lf 139653413552230) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957911) (lf 7674566193072293806102) (lf 101717107957911) (lf 101717107957911)) (lf 108203214782563297027211302) (lf 3285391)) (node (node (lf 1253525) (lf 1022408384944848918) (lf 1253525) (lf 1253525)) (node (lf 1153025970560958624) (lf 1153035864822644772) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 7449927727) (lf 100064484081718)) (node (node (lf 4228079639) (lf 1022424879364341808) (lf 4228079639) (lf 4228079639)) (lf 112713566560397) (lf 17114783927) (lf 14630158380))) (node (node (node (lf 1335443) (lf 9150620988537844842550) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 6493974567954688507918) (lf 34637904994343) (lf 34637904994343)) (lf 16711884953) (lf 3457327)) (node (node (lf 13758472331) (lf 1144050660229972070) (lf 13758472331) (lf 13758472331)) (node (lf 31339772813353) (lf 8560009910810986151962) (lf 31339772813353) (lf 31339772813353)) (lf 62129454227497) (lf 3375485)) (node (node (lf 5972893717) (lf 1130507970409906202) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 1153042462697816112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507192074449) (lf 119860458725452)) (node (node (lf 11476967587) (lf 1022424880303865918) (lf 11476967587) (lf 11476967587)) (lf 14027382927) (lf 9445854497302812360888) (lf 14631485484))) (node (node (node (lf 319495) (lf 17047437370) (lf 319495) (lf 319495)) (node (lf 26941189365777) (lf 1153035863346249742) (lf 26941189365777) (lf 26941189365777)) (lf 729169) (lf 3473723)) (node (node (lf 5435957261) (lf 1022425976460066828) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 1153012774809681952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 109412288176133264657432618) (lf 125353251864620)) (node (node (lf 119857170497674) (lf 1022431475360464928) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973352521) (lf 1153040265822011472) (lf 5973352521) (lf 5973352521)) (lf 2007251) (lf 17047437317)) (node (node (lf 1368103) (lf 1022438074980466758) (lf 1368103) (lf 1368103)) (lf 132505178579089) (lf 1153061709118619886) (lf 9150404811357684154414))) (node (node (node (lf 1187975) (lf 8855473095452583051340) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1153025968144105492) (lf 3959857203) (lf 3959857203)) (lf 107598678076773038304280644) (lf 3211609)) (node (node (lf 1812111379) (lf 140754333843470) (lf 1812111379) (lf 1812111379)) (node (lf 12819308721) (lf 7969930276531855818784) (lf 12819308721) (lf 12819308721)) (lf 1941613) (lf 1035923580733145134)) (node (node (lf 1220749) (lf 1044959919126413348) (lf 1220749) (lf 1220749)) (lf 14698520779) (lf 8121131061) (lf 139653412872294)) (node (node (lf 1384489) (lf 5903624713299868942348) (lf 1384489) (lf 1384489)) (lf 14832836757) (lf 3293449) (lf 1116988373421981742)))) (node (node (node (node (lf 548875) (lf 1116992771199549494) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 1153002877996924942) (lf 15637881001) (lf 15637881001)) (lf 1108004270019068054) (lf 3326231)) (node (node (lf 9597722763) (lf 136354072592504) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 7305658333195195957270) (lf 135802102669463) (lf 135802102669463)) (lf 9076870068535266394310) (lf 3457393)) (node (node (lf 819738705199775878) (lf 1022425977131155478) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13356277955) (lf 8560081975002093977638) (lf 13356277955) (lf 13356277955)) (lf 16175194287) (lf 100064484622390)) (node (node (lf 516123) (lf 1022438073504071728) (lf 516123) (lf 516123)) (lf 114912724033677) (lf 2039929) (lf 8321925164))) (node (node (node (lf 1089541) (lf 1116992771468492854) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 7969714093854136991758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1126020867820175514) (lf 3375413)) (node (node (lf 9961448974183116652550) (lf 139654620741752) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11511308765289750364184) (lf 1153025968546758682) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 136905372803303) (lf 3473789)) (node (node (lf 10268893333) (lf 1022435873004388378) (lf 10268893333) (lf 10268893333)) (node (lf 1468229558448218118) (lf 1153042463234687032) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132506789224625) (lf 1035940073541779532)) (node (node (lf 12013887651) (lf 1044959920871243838) (lf 12013887651) (lf 12013887651)) (lf 1071971074081079438) (lf 9445854496202495295672) (lf 17047437356))) (node (node (node (lf 1368199) (lf 136347764326458) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 5903633724897170210836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241853473) (lf 3195205)) (node (node (lf 9731956877) (lf 1044959917515800588) (lf 9731956877) (lf 9731956877)) (node (lf 34638576148527) (lf 8560081971703559094304) (lf 34638576148527) (lf 34638576148527)) (lf 1941707) (lf 8926494764)) (node (node (lf 14832378011) (lf 140752723378208) (lf 14832378011) (lf 14832378011)) (node (lf 14027399367) (lf 1153049062720471132) (lf 14027399367) (lf 14027399367)) (lf 2023635) (lf 1035953267547095140)) (node (node (lf 88859811120682653817520134) (lf 1022435876628267088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1761491) (lf 1148555360443678910) (lf 981896880630366254))) (node (node (node (lf 1187973) (lf 136354073329784) (lf 1187973) (lf 1187973)) (node (lf 100067571941522) (lf 1153049057888632852) (lf 100067571941522) (lf 100067571941522)) (lf 128108474179749) (lf 3424613)) (node (node (lf 10403111059) (lf 1022408384810631188) (lf 10403111059) (lf 10403111059)) (node (lf 17248542897) (lf 8117540257918819696672) (lf 17248542897) (lf 17248542897)) (lf 7584194605) (lf 139649654759470)) (node (node (lf 990879889287708812) (lf 1022418281623388198) (lf 990879889287708812) (lf 990879889287708812)) (lf 1663115) (lf 16712114405) (lf 139654083772423)) (node (node (lf 7046766631) (lf 6051252709085342334988) (lf 7046766631) (lf 7046766631)) (lf 14832672917) (lf 3244301) (lf 139650190983220)))) (node (node (node (node (lf 1204357) (lf 119861130215478) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 7674521152677973508110) (lf 3959791659) (lf 3959791659)) (lf 1777753) (lf 3162407)) (node (node (lf 10403045515) (lf 9150621013826612281444) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322647) (lf 1153025968278323222) (lf 135802505322647) (lf 135802505322647)) (lf 1908841) (lf 3424627)) (node (node (lf 963870385950048390) (lf 1044959918186889238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 8560118009296671146032) (lf 1613893) (lf 1613893)) (lf 2089199) (lf 139650191646774)) (node (node (lf 516111) (lf 1022421581366280248) (lf 516111) (lf 516111)) (lf 130306960629901) (lf 13872496543863466033208) (lf 139650190983212))) (node (node (node (lf 565253) (lf 119860458258490) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 1153011674090078222) (lf 105015240155279) (lf 105015240155279)) (lf 8389369933) (lf 3473719)) (node (node (lf 783705509597364358) (lf 1022401787203895308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622839) (lf 6493992592248802672672) (lf 16711622839) (lf 16711622839)) (lf 136905372803273) (lf 136348368306183)) (node (node (lf 14563877013) (lf 140754333941786) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 1153049060707205182) (lf 1646665) (lf 1646665)) (lf 8892402629997261095088) (lf 14631485575)) (node (node (lf 88253503491431971867082756) (lf 1022431477776384068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1712209) (lf 2056411) (lf 139654083772460))) (node (node (node (lf 598023) (lf 139652339695692) (lf 598023) (lf 598023)) (node (lf 11879702697) (lf 1153006176934510612) (lf 11879702697) (lf 11879702697)) (lf 827491) (lf 3211591)) (node (node (lf 11879456909) (lf 1022413881966198798) (lf 11879456909) (lf 11879456909)) (node (lf 12819292335) (lf 8560118000500578123808) (lf 12819292335) (lf 12819292335)) (lf 1958091) (lf 95666437521454)) (node (node (lf 1269901) (lf 1022413883442593828) (lf 1269901) (lf 1269901)) (lf 14564270277) (lf 2056371) (lf 125353252061284)) (node (node (lf 100617059360931) (lf 140754334384208) (lf 100617059360931) (lf 100617059360931)) (lf 14430134467) (lf 17249018097) (lf 119858445385774))) (node (node (node (lf 1253521) (lf 139653279301732) (lf 1253521) (lf 1253521)) (node (lf 11363716796102272647188) (lf 7674539171474529533974) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9003056068993060733092) (lf 3408231)) (node (node (lf 14161240211) (lf 1022424877485293588) (lf 14161240211) (lf 14161240211)) (node (lf 2105529) (lf 1153012775078117412) (lf 2105529) (lf 2105529)) (lf 8389501005) (lf 14362386484)) (node (node (lf 270363) (lf 1022431475763118118) (lf 270363) (lf 270363)) (lf 51132458688581) (lf 8121147447) (lf 17046741116)) (node (node (lf 3825606697) (lf 7674566187574735667212) (lf 3825606697) (lf 3825606697)) (lf 1098999269854691476) (lf 3162383) (lf 119860458258484)))) (node (node (node (node (lf 1335431) (lf 1117012566570106934) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 5903651735997144842254) (lf 26941055082509) (lf 26941055082509)) (lf 16711885015) (lf 3375405)) (node (node (lf 9887652990688889487364) (lf 139653278564452) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925142) (lf 1153049058022850582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66528037642343) (lf 3424633)) (node (node (lf 3825410071) (lf 1022407285701640218) (lf 3825410071) (lf 3825410071)) (node (lf 13758931139) (lf 1153030368069730352) (lf 13758931139) (lf 13758931139)) (lf 62129722695729) (lf 131950321729594)) (node (node (lf 1319065) (lf 1022438074040942648) (lf 1319065) (lf 1319065)) (lf 8707854109071898132620) (lf 141303956185273) (lf 119860458258476))) (node (node (node (lf 1613957) (lf 126458467762234) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 1153022669206519822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810637) (lf 3326265)) (node (node (lf 3288473615) (lf 1022413881831981068) (lf 3288473615) (lf 3288473615)) (node (lf 16711622809) (lf 1153011675298037792) (lf 16711622809) (lf 16711622809)) (lf 8855486620552901755048) (lf 100064484048940)) (node (node (lf 7969822190145161576596) (lf 1022418281220735008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047028807) (lf 1153049061109858372) (lf 7047028807) (lf 7047028807)) (lf 111830139851395718072385586) (lf 125358956388452)) (node (node (lf 1026913085091496068) (lf 140752723673156) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16174948557) (lf 14020088513050675347548) (lf 819750793317351470))) (node (node (node (lf 598041) (lf 8486529206778466173004) (lf 598041) (lf 598041)) (node (lf 16174686353) (lf 7674566191972782178324) (lf 16174686353) (lf 16174686353)) (lf 1859779) (lf 3342663)) (node (node (lf 14027202705) (lf 1022435872199081998) (lf 14027202705) (lf 14027202705)) (node (lf 1564857) (lf 7674728328156437577760) (lf 1564857) (lf 1564857)) (lf 2056395) (lf 117659422203950)) (node (node (lf 1319061) (lf 1022425978070679588) (lf 1319061) (lf 1319061)) (lf 15638143177) (lf 9224480056518695862450) (lf 126452763689062)) (node (node (lf 8486285992611741450374) (lf 140754334449752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564352197) (lf 3178761) (lf 1035923580129165358))) (node (node (node (lf 1646745) (lf 17047404668) (lf 1646745) (lf 1646745)) (node (lf 31339772698647) (lf 6125039690877872898070) (lf 31339772698647) (lf 31339772698647)) (lf 108203214782563847118798918) (lf 3342697)) (node (node (lf 10182836929063844724740) (lf 140752723279892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416589985) (lf 7010591500505180471332) (lf 12416589985) (lf 12416589985)) (lf 15906676941) (lf 136348368306228)) (node (node (lf 4228128783) (lf 140752723427366) (lf 4228128783) (lf 4228128783)) (lf 44535388872717) (lf 16712130775) (lf 139649654046764)) (node (node (lf 11879653543) (lf 7674638245168773726220) (lf 11879653543) (lf 11879653543)) (lf 119311441748119) (lf 3178773) (lf 126458467762228))))) (node (node (node (node (node (lf 548871) (lf 139654083772468) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 1153042460281896972) (lf 15637749925) (lf 15637749925)) (lf 135804116066455) (lf 3326229)) (node (node (lf 1812045835) (lf 1117024663613931632) (lf 1812045835) (lf 1812045835)) (node (lf 105015777091751) (lf 8117288050842128351254) (lf 105015777091751) (lf 105015777091751)) (lf 128108608413863) (lf 3375473)) (node (node (lf 10256632912558071889926) (lf 1022413882503069718) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4765294659) (lf 1153042461892509732) (lf 4765294659) (lf 4765294659)) (lf 16175194343) (lf 119858982330422)) (node (node (lf 221207) (lf 1022425978875985968) (lf 221207) (lf 221207)) (lf 121509793849485) (lf 16577781975) (lf 125351036878892))) (node (node (node (lf 1597587) (lf 1144040761403949110) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 6789122473134578204686) (lf 26941189316623) (lf 26941189316623)) (lf 1117012018962432152) (lf 3211569)) (node (node (lf 13758505101) (lf 139653412782182) (lf 13758505101) (lf 13758505101)) (node (lf 66524279136309) (lf 1153009475872096282) (lf 66524279136309) (lf 66524279136309)) (lf 66528037642313) (lf 3391869)) (node (node (lf 3825475609) (lf 1022424877887946778) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 1153049059767681072) (lf 1630279) (lf 1630279)) (lf 132507057856721) (lf 119860458741836)) (node (node (lf 12013838499) (lf 1022425979815510078) (lf 12013838499) (lf 12013838499)) (lf 16040730767) (lf 9445854497302812229816) (lf 125358956118060))) (node (node (node (lf 581639) (lf 139653278367802) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 1153040261392826382) (lf 62125695688749) (lf 62125695688749)) (lf 729121) (lf 3522875)) (node (node (lf 3288604689) (lf 1022431474018287628) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 6789194540624220913696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1958125) (lf 131948911886343)) (node (node (lf 10805797013) (lf 1022435873407041568) (lf 10805797013) (lf 10805797013)) (node (lf 7047094345) (lf 1153042464845299792) (lf 7047094345) (lf 7047094345)) (lf 2007219) (lf 17047437445)) (node (node (lf 56628540203047) (lf 1044959921408114758) (lf 56628540203047) (lf 56628540203047)) (lf 1080978823225868432) (lf 9445881521099734106302) (lf 1144014372587618350))) (node (node (node (lf 1253511) (lf 9150621000632472748108) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 1153030366190682132) (lf 3959873587) (lf 3959873587)) (lf 107598678076773038304280612) (lf 3277145)) (node (node (lf 5570256915) (lf 1022399588717477908) (lf 5570256915) (lf 5570256915)) (node (lf 12819308705) (lf 8117504229121800667168) (lf 12819308705) (lf 12819308705)) (lf 7584194661) (lf 1080959577006932014)) (node (node (lf 14832279693) (lf 140752723410980) (lf 14832279693) (lf 14832279693)) (lf 13758980235) (lf 8389566565) (lf 131950321827952)) (node (node (lf 2751782949) (lf 6051198665889813790732) (lf 2751782949) (lf 2751782949)) (lf 16443449541) (lf 3326217) (lf 1144050656471875630)))) (node (node (node (node (lf 286739) (lf 139650191015990) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 5903633721598635327502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9076770979996205891734) (lf 3195173)) (node (node (lf 10403029131) (lf 139654621511800) (lf 10403029131) (lf 10403029131)) (node (lf 105015642841239) (lf 1153018271696814102) (lf 105015642841239) (lf 105015642841239)) (lf 9076870068535266394278) (lf 3482023)) (node (node (lf 963853893275631750) (lf 1022431474689376278) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 1153018272770555942) (lf 13624713411) (lf 13624713411)) (lf 17114718439) (lf 139650190983173)) (node (node (lf 4228046863) (lf 1044959919931719728) (lf 4228046863) (lf 4228046863)) (lf 130306155323533) (lf 66527500640313) (lf 17046077484))) (node (node (node (lf 106501) (lf 1144050657008746550) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 8117288046444081840142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 9224362949183415074970) (lf 3424565)) (node (node (lf 96216999387275) (lf 1022395190134030348) (lf 96216999387275) (lf 96216999387275)) (node (lf 11511308765289750265880) (lf 1153035864151556122) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 136905372803301) (lf 3539325)) (node (node (lf 10805780631) (lf 1022438072027676698) (lf 10805780631) (lf 10805780631)) (node (lf 14430036163) (lf 1153049060304551992) (lf 14430036163) (lf 14430036163)) (lf 141303419117745) (lf 1117004866834595916)) (node (node (lf 8338730055520019054755) (lf 140752723623998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 130855844003982) (lf 1024123) (lf 139653278367788))) (node (node (node (lf 1630343) (lf 139654620708922) (lf 1630343) (lf 1630343)) (node (lf 91882494582086001678942224) (lf 6789077440436839301140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241787937) (lf 3227973)) (node (node (lf 10805715087) (lf 140752723214348) (lf 10805715087) (lf 10805715087)) (node (lf 4228341815) (lf 1153018272367902752) (lf 4228341815) (lf 4228341815)) (lf 1941675) (lf 17046011909)) (node (node (lf 10403094669) (lf 140754333990944) (lf 10403094669) (lf 10403094669)) (lf 14564270279) (lf 2023603) (lf 1035953267681312868)) (node (node (lf 88859811120685952419553286) (lf 1022438075651555408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1794259) (lf 141304358969585) (lf 1144026467215704110))) (node (node (node (lf 1253509) (lf 14631485564) (lf 1253509) (lf 1253509)) (node (lf 31339638464533) (lf 5903651740395191353366) (lf 31339638464533) (lf 31339638464533)) (lf 130307497435301) (lf 3457381)) (node (node (lf 12013723795) (lf 1022413882368851988) (lf 12013723795) (lf 12013723795)) (node (lf 17248542881) (lf 1153040262600785952) (lf 17248542881) (lf 17248542881)) (lf 8389501029) (lf 100064484048948)) (node (node (lf 2214813719) (lf 1022421580158320678) (lf 2214813719) (lf 2214813719)) (lf 14698504387) (lf 2040053) (lf 139654083960944)) (node (node (lf 3288670245) (lf 6493974566855176880140) (lf 3288670245) (lf 3288670245)) (lf 16443285653) (lf 3260685) (lf 112155286782004)))) (node (node (node (node (lf 1335429) (lf 1117010367546851382) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 8117243010447808053262) (lf 3959808043) (lf 3959808043)) (lf 8120901705) (lf 3211559)) (node (node (lf 11476787339) (lf 1144040764490956900) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 1153035863883120662) (lf 135801968320663) (lf 135801968320663)) (lf 62129454243941) (lf 3252619)) (node (node (lf 1253401) (lf 140752723296278) (lf 1253401) (lf 1253401)) (node (lf 11953832472922519257092) (lf 1153022671488221232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 17114718383) (lf 14630821946)) (node (node (lf 1318945) (lf 1022424879901212728) (lf 1318945) (lf 1318945)) (lf 8707854109071898132676) (lf 136905775325369) (lf 136347495383084))) (node (node (node (lf 1155205) (lf 139651667558458) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 1153012773601722382) (lf 96218744414351) (lf 96218744414351)) (lf 14832853197) (lf 3227961)) (node (node (lf 1187857) (lf 1022405085738827788) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 7305649331493499338784) (lf 136901614297257) (lf 136901614297257)) (lf 136905372803241) (lf 95666437472300)) (node (node (lf 12416458905) (lf 1022407286104293408) (lf 12416458905) (lf 12416458905)) (node (lf 4899528773) (lf 1153030369411907652) (lf 4899528773) (lf 4899528773)) (lf 9445818464107209818288) (lf 131955757719664)) (node (node (lf 88255274414894044227608580) (lf 1022435875822960708) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 7583965261) (lf 1711436586065756268) (lf 136347764326444))) (node (node (node (lf 204817) (lf 1080983771027472460) (lf 204817) (lf 204817)) (node (lf 11879702673) (lf 6493974571253223391252) (lf 11879702673) (lf 11879702673)) (lf 843875) (lf 3227975)) (node (node (lf 14026940557) (lf 1022424877082640398) (lf 14026940557) (lf 14026940557)) (node (lf 17114325175) (lf 1153022670414479392) (lf 17114325175) (lf 17114325175)) (lf 1958059) (lf 819750798618968110)) (node (node (lf 14832328845) (lf 1022418281489170468) (lf 14832328845) (lf 14832328845)) (lf 15638012101) (lf 1859795) (lf 139653278638180)) (node (node (lf 127005875298467) (lf 1022438076188426328) (lf 127005875298467) (lf 127005875298467)) (lf 14430134419) (lf 141304291852528) (lf 139652607885358))) (node (node (node (lf 1384593) (lf 139653413519462) (lf 1384593) (lf 1384593)) (node (lf 1499191) (lf 8559982887014198624278) (lf 1499191) (lf 1499191)) (lf 9003074083391570215076) (lf 3457383)) (node (node (lf 7748434236364146507923) (lf 1022425976996937748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450145) (lf 6789194542823244169252) (lf 1450145) (lf 1450145)) (lf 8389500973) (lf 125353251864628)) (node (node (lf 2214780943) (lf 1022435873809694758) (lf 2214780943) (lf 2214780943)) (lf 42336231399437) (lf 7986798647) (lf 17046757500)) (node (node (lf 7046832169) (lf 8560009903114404757516) (lf 7046832169) (lf 7046832169)) (lf 1098997070428668052) (lf 3211535) (lf 139651667558452)))) (node (node (node (node (lf 1204363) (lf 119858982256694) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 6493947546356924235790) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14564384921) (lf 3440941)) (node (node (lf 9887797105876965343236) (lf 9150666050922397696102) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076626847213796245654) (lf 6493974574551758274586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 62129454243913) (lf 3449251)) (node (node (lf 5972893719) (lf 1022413882771505178) (lf 5972893719) (lf 5972893719)) (node (lf 125907840311491) (lf 8117504237917893689392) (lf 125907840311491) (lf 125907840311491)) (lf 62129454063665) (lf 136348368306234)) (node (node (lf 1319057) (lf 1044959920468590648) (lf 1319057) (lf 1319057)) (lf 8707854107422429315212) (lf 141303956054201) (lf 1117004865827602476))) (node (node (node (lf 1105927) (lf 131956025983034) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1153025967741452302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 761945) (lf 3359035)) (node (node (lf 5435957263) (lf 1022418279878557708) (lf 5435957263) (lf 5435957263)) (node (lf 1116994424628641944) (lf 6494001599448057430048) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 9150634525732254580904) (lf 8925954092)) (node (node (lf 1269787) (lf 1022421579755667488) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 1153042464174211142) (lf 5436416069) (lf 5436416069)) (lf 2023669) (lf 126458468016230)) (node (node (lf 1026913085091496068) (lf 140754334285892) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14027432081) (lf 141304358953199) (lf 95665833541678))) (node (node (node (lf 598057) (lf 8855464088253328293964) (lf 598057) (lf 598057)) (node (lf 1080961229026295952) (lf 8560009907512451268628) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1859747) (lf 3342667)) (node (node (lf 7674638256168252850316) (lf 1022438071222370318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564849) (lf 8560172043696106668064) (lf 1564849) (lf 1564849)) (lf 2056363) (lf 117659422220334)) (node (node (lf 14832378005) (lf 1022431475628900388) (lf 14832378005) (lf 14832378005)) (lf 1486229663507824650) (lf 2007157) (lf 139653412601861)) (node (node (lf 8486322021408760414342) (lf 1044959922884509788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14564352149) (lf 3211529) (lf 1144040760867078190))) (node (node (node (lf 1646761) (lf 1080989269525135460) (lf 1646761) (lf 1646761)) (node (lf 34638307581975) (lf 6493974572352735019030) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798886) (lf 3359083)) (node (node (lf 1243022086067363844) (lf 140754333892628) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 17248493745) (lf 8560118002699601379364) (lf 17248493745) (lf 17248493745)) (lf 131957302001868) (lf 136347495333895)) (node (node (lf 270351) (lf 140754334040102) (lf 270351) (lf 270351)) (lf 51132727140365) (lf 16712130743) (lf 100059182432300)) (node (node (lf 12416524455) (lf 1153018271025725452) (lf 12416524455) (lf 12416524455)) (lf 135804250415303) (lf 3195157) (lf 136354072559668))))) (node (node (node (node (node (lf 155659) (lf 139654620708916) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1153049057351761932) (lf 12416589993) (lf 12416589993)) (lf 1108004270019068102) (lf 3162391)) (node (node (lf 1812062219) (lf 131956026081392) (lf 1812062219) (lf 1812062219)) (node (lf 105015777091735) (lf 8560009908611962896406) (lf 105015777091735) (lf 105015777091735)) (lf 131407143297191) (lf 3408241)) (node (node (lf 118209782161559) (lf 1022418280549646358) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033746499) (lf 1153049058962374692) (lf 5033746499) (lf 5033746499)) (lf 17114734831) (lf 1026920779524898870)) (node (node (lf 4228079631) (lf 1022431476434206768) (lf 4228079631) (lf 4228079631)) (lf 121510062301381) (lf 16577781943) (lf 126450682724396))) (node (node (node (lf 1597603) (lf 9150666024534118629430) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 7010483402019495477262) (lf 34637904994319) (lf 34637904994319)) (lf 1126020867820241098) (lf 3244337)) (node (node (lf 918813498284261508) (lf 1144050660901060720) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279119897) (lf 1153011674895384602) (lf 66524279119897) (lf 66524279119897)) (lf 108807751456828358694338600) (lf 3416479)) (node (node (lf 5972959257) (lf 1022425977399590938) (lf 5972959257) (lf 5972959257)) (node (lf 1468213065706651654) (lf 1153025970560024632) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 141303419314385) (lf 1026932871938015239)) (node (node (lf 11476983971) (lf 1022431477373730878) (lf 11476983971) (lf 11476983971)) (lf 130855844004038) (lf 9187586568371679461560) (lf 136354072559660))) (node (node (node (lf 1171591) (lf 1117024657037197370) (lf 1171591) (lf 1171591)) (node (lf 62125695672361) (lf 1153042460416114702) (lf 62125695672361) (lf 62125695672361)) (lf 663585) (lf 3350935)) (node (node (lf 5436088337) (lf 1022435872064864268) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 7010555469509138186272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941731) (lf 136348368306220)) (node (node (lf 10805797005) (lf 1022438072430329888) (lf 10805797005) (lf 10805797005)) (node (lf 7047159881) (lf 1153049061915164752) (lf 7047159881) (lf 7047159881)) (lf 2056439) (lf 17047437319)) (node (node (lf 88858040197222780681601030) (lf 140752723689542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728595) (lf 1153061709118619838) (lf 119858444845102))) (node (node (node (lf 1384583) (lf 1144050658485141580) (lf 1384583) (lf 1384583)) (node (lf 12282388643) (lf 1153035863748902932) (lf 12282388643) (lf 12282388643)) (lf 107598678076771388835266596) (lf 3318163)) (node (node (lf 10134659219) (lf 1022401787740766228) (lf 10134659219) (lf 10134659219)) (node (lf 17248542905) (lf 8560226086891635212320) (lf 17248542905) (lf 17248542905)) (lf 8389533805) (lf 1116988374025961518)) (node (node (lf 1810581) (lf 140754334023716) (lf 1810581) (lf 1810581)) (lf 1663171) (lf 8389566517) (lf 139654083772421)) (node (node (lf 3288670247) (lf 1153003977374351372) (lf 3288670247) (lf 3288670247)) (lf 14564237461) (lf 3178765) (lf 139649654685742)))) (node (node (node (node (lf 548883) (lf 963882482657755190) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 6789077437138304417806) (lf 1400875) (lf 1400875)) (lf 1108004270018969750) (lf 3260709)) (node (node (lf 11476770955) (lf 17047437436) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 1153022669743390742) (lf 100617327796375) (lf 100617327796375)) (lf 9076843046387410583718) (lf 3359091)) (node (node (lf 7896026202252887867526) (lf 1022435872735952918) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161600707) (lf 8560118003799113007142) (lf 14161600707) (lf 14161600707)) (lf 1958119) (lf 139650191630390)) (node (node (lf 188431) (lf 140752723509296) (lf 188431) (lf 188431)) (lf 121509793800333) (lf 13872496543863466164312) (lf 117659958427692))) (node (node (node (lf 172037) (lf 139650191556662) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 8560009904213916385294) (lf 105015240155303) (lf 105015240155303)) (lf 1126020317460381850) (lf 3473717)) (node (node (lf 11745239183) (lf 1022398488668962828) (lf 11745239183) (lf 11745239183)) (node (lf 11511308765289616048152) (lf 1153042461221421082) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 132506789388489) (lf 3383707)) (node (node (lf 12416393367) (lf 1044959918455324698) (lf 12416393367) (lf 12416393367)) (node (lf 15503909063) (lf 1153035866567475262) (lf 15503909063) (lf 15503909063)) (lf 9445818464107210014928) (lf 112159112527948)) (node (node (lf 1351717) (lf 140754334236734) (lf 1351717) (lf 1351717)) (lf 130855843971214) (lf 1007675) (lf 126452159529004))) (node (node (node (lf 204807) (lf 17046667322) (lf 204807) (lf 204807)) (node (lf 11216124826914795094032) (lf 8117243013746342936596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 5973352481) (lf 3342661)) (node (node (lf 11879456911) (lf 140754333827084) (lf 11879456911) (lf 11879456911)) (node (lf 4228341807) (lf 7305739403486046912544) (lf 4228341807) (lf 4228341807)) (lf 1958115) (lf 17046741036)) (node (node (lf 1269909) (lf 1022408385884373028) (lf 1269909) (lf 1269909)) (lf 15638012103) (lf 2056419) (lf 1117018060839911524)) (node (node (lf 100617059377319) (lf 1044959922079203408) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 17249067257) (lf 119861130149934))) (node (node (node (lf 1384581) (lf 17047437526) (lf 1384581) (lf 1384581)) (node (lf 11363716797751741530148) (lf 6493947550754970746902) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9003074085041039229124) (lf 3539301)) (node (node (lf 14161207443) (lf 1022418280415428628) (lf 14161207443) (lf 14161207443)) (node (lf 1515697) (lf 1153042461624074272) (lf 1515697) (lf 1515697)) (lf 7315693645) (lf 8925954100)) (node (node (lf 2214813711) (lf 1022424878693253158) (lf 2214813711) (lf 2214813711)) (lf 14698504331) (lf 2007269) (lf 136348368339064)) (node (node (lf 3825541157) (lf 6789122472035066576908) (lf 3825541157) (lf 3825541157)) (lf 1098999269854691524) (lf 3293453) (lf 17046126644)))) (node (node (node (node (lf 1138823) (lf 139652339515446) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 8559964868217642598414) (lf 11745452171) (lf 11745452171)) (lf 1549304248486395928) (lf 3227943)) (node (node (lf 13624270987) (lf 1144046262049177700) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 1153040261929697302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500755045) (lf 3375481)) (node (node (lf 1677910037) (lf 140754333909014) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 1153025970023153712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958063) (lf 125353251864634)) (node (node (lf 270361) (lf 1022431476971077688) (lf 270361) (lf 270361)) (lf 8117504253868195217548) (lf 136905641107641) (lf 17046126636))) (node (node (node (lf 1220741) (lf 14631485498) (lf 1220741) (lf 1220741)) (node (lf 105015105904783) (lf 7674638246268285353998) (lf 105015105904783) (lf 105015105904783)) (lf 1810651) (lf 3277113)) (node (node (lf 1140973581) (lf 1022407284762116108) (lf 1140973581) (lf 1140973581)) (node (lf 136901614297241) (lf 7674584212968361459744) (lf 136901614297241) (lf 136901614297241)) (lf 9150666052579048063176) (lf 8925904940)) (node (node (lf 14563942553) (lf 1022408385615937568) (lf 14563942553) (lf 14563942553)) (node (lf 5436416071) (lf 1153035866970128452) (lf 5436416071) (lf 5436416071)) (lf 9445818464106941382832) (lf 14362386556)) (node (node (lf 125905424130211) (lf 1022438074846249028) (lf 125905424130211) (lf 125905424130211)) (lf 7583965257) (lf 1711436586065756252) (lf 139654620708908))) (node (node (node (lf 335889) (lf 119860458651724) (lf 335889) (lf 335889)) (node (lf 16174686383) (lf 6789122476433113088020) (lf 16174686383) (lf 16174686383)) (lf 1876195) (lf 3260743)) (node (node (lf 11879587985) (lf 1022425976594284558) (lf 11879587985) (lf 11879587985)) (node (lf 17114325167) (lf 8560145022098342395936) (lf 17114325167) (lf 17114325167)) (lf 1859787) (lf 819750798753185838)) (node (node (lf 1810587) (lf 1022421580024102948) (lf 1810587) (lf 1810587)) (lf 14564335817) (lf 1859763) (lf 139653278654564)) (node (node (lf 127005875364007) (lf 1044959922616074328) (lf 127005875364007) (lf 127005875364007)) (lf 14698569923) (lf 3416479) (lf 1026916380874407982))) (node (node (node (lf 1646737) (lf 1117024663345496176) (lf 1646737) (lf 1646737)) (node (lf 34638441930791) (lf 1153006177068728342) (lf 34638441930791) (lf 34638441930791)) (lf 1892455) (lf 3260777)) (node (node (lf 1220629) (lf 1022438071625023508) (lf 1220629) (lf 1220629)) (node (lf 2105521) (lf 8560081973902582349860) (lf 2105521) (lf 2105521)) (lf 16175177957) (lf 125351036878855)) (node (node (lf 4228128791) (lf 1022438072832983078) (lf 4228128791) (lf 4228128791)) (lf 51132458688525) (lf 17114800375) (lf 1035923578652311596)) (node (node (lf 7046897705) (lf 1153009474932572172) (lf 7046897705) (lf 7046897705)) (lf 1098999269451923604) (lf 3244303) (lf 14631485492)))) (node (node (node (node (lf 1335435) (lf 139652607950902) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 7010456380421731205134) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 136903762043033) (lf 3457325)) (node (node (lf 9887797121270128132100) (lf 1144046262183395430) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 7010483408616565243930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642341) (lf 3187075)) (node (node (lf 2214797333) (lf 1022418280818081818) (lf 2214797333) (lf 2214797333)) (node (lf 15369543875) (lf 1153035865627951152) (lf 15369543875) (lf 15369543875)) (lf 13577312605488510992464) (lf 8926494778)) (node (node (lf 2617548835) (lf 140752723574840) (lf 2617548835) (lf 2617548835)) (lf 8707854109071898083468) (lf 136904835801273) (lf 112158508154924))) (node (node (node (lf 122887) (lf 136354072559674) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 1153029266276384782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 761937) (lf 3391803)) (node (node (lf 2214731789) (lf 1022421578413490188) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 6789149504627947126816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9150666052579047833768) (lf 14362386476)) (node (node (lf 14698111123) (lf 1022424878290599968) (lf 14698111123) (lf 14698111123)) (node (lf 5973286981) (lf 1153049061244076102) (lf 5973286981) (lf 5973286981)) (lf 2056437) (lf 136354072666232)) (node (node (lf 125355399856260) (lf 1022431477910601798) (lf 125355399856260) (lf 125355399856260)) (lf 16174948553) (lf 141304358953151) (lf 139649654095918))) (node (node (node (lf 79791760605869320014184452) (lf 9150611993433217990732) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1153009475469443092) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3244369)) (node (node (lf 1204243) (lf 1044959917650018318) (lf 1204243) (lf 1204243)) (node (lf 1564833) (lf 1153029267484344352) (lf 1564833) (lf 1564833)) (lf 1663147) (lf 119858445459502)) (node (node (lf 1319053) (lf 1022435873675477028) (lf 1319053) (lf 1319053)) (lf 1679563) (lf 8389599349) (lf 139653412855910)) (node (node (lf 8486322024707362447494) (lf 140752723869788) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14832836805) (lf 3227913) (lf 9150666020136072118318))) (node (node (node (lf 7379454317793767374980) (lf 139653279334500) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730989123407855654) (lf 6789122477532624715798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 108202919607636519910162470) (lf 3457387)) (node (node (lf 10268876947) (lf 1022405086409916438) (lf 10268876947) (lf 10268876947)) (node (lf 17248493729) (lf 1153022670682914852) (lf 17248493729) (lf 17248493729)) (lf 7584211047) (lf 8926494772)) (node (node (lf 516129) (lf 1022418282294476848) (lf 516129) (lf 516129)) (lf 51132458639373) (lf 17114783975) (lf 3892740140)) (node (node (lf 15637749927) (lf 1153025967607234572) (lf 15637749927) (lf 15637749927)) (lf 119311441649815) (lf 3227925) (lf 17047437364))))))
set_option maxRecDepth 524288 in
private def p18754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c431e86af0cd2186c315846508ce0874137827303ea0d0412181211715141616485ad0076103428286e10e2e177c31e86af0d462d4a282c57d0ace13d416485ad0362141436c826304260afc31e86af0ada2722282c1b1002201ac03080b3002a01bc57981db05ba1412579c03914660b74579822515f12f1635b8b5185921b0e2b385ad0076103435a86bd0d86177c27684ee95ff16ec29d8431078e15b41fb49c988a619a4315846504de124c15085a292a3159427685b58b5a16d22ecc4590bb11d4e2bb86d68e5f114c334861b08ca0874336c493048214c230fc68d0c3d181e0d88afe8b6f16b42db45df842a2d422ecc4ab0af2181a282c4ab0a0a14c2277c5d90c79097e33684ef0bbe12ac3ad8493007610343a984530dd2140c4e4825f0e1615d40e2847d0ce21abc3348493007610343a984530dfe15a423284f10d95097e37f82b30afa1ba403780610bbe12ac00a81db1392124c01d840d0ea6114c2b482df0532097c38f85af042a1b2c27884650cd21abc31e82cf057d1a9e2d7821505960afa348c56d079a0fda277c4ef0cdb2d943b9462f84de19b4346862e89df177c2558061002a01bc37481db13921bfc2ef84ab0eb6140c249803b081a1d4c2298037007215a45e2870b0aea0714130895108fa19c433986af0d4e19a434884650a7613bc1e3872f0ada10ec1fb4bc5807610343a985df09260acc5e2830305aa1dca5e2c56908a6090436584f104221194335869d0c3a08725b3c1c515e5274e335869d0c39272637f803b081a1d4c0d886ca937b2e3c32149a18d3a0f1c5e9496788c2278247ec1e512f1233e5ee805e8dbb017c5ee80a08daf141c2e245df8ada177a32fc6af0c7a0afa303c5050919177e06b87730aee141c2d1853105c617122a9c3cd086e0fda26ec50b04ae14c2237c2b30afa168a206c4570ad612b423740d781ae2f34206852b0b621b3c01a803909b914fe346866c89bb26444b3821b119d103606b8035007616c426d83990e6200d401d89d3137a0dec46742bb8d2a177c02f41ad8cbe017a06bc53f0a8e2f2c5e684b509a2103429a82bb179e035c255845f0aa6153c26e858b13a6253406386070b3e2684092825b00fe107c0988133122e23f4020802f0dba272419b825703821b5c4b381ad03de2d9c13a8b8a93b7017c5e281b292fb19ac34e86a88dbb23f401780c70662009c18589bd067a095c36bc9170082268409281db12fa09ec0f48b8a8c0f274c29f854701ae253422789da845f08bc0ed40d797a2035c2d241358d3e181a06bc13501ad10365e68bcb0782151c29f86d70b4a14ac20682b88bc3178402f440d932215442a384dd09a20124023804b009a238c4be823d081a089436e45fd8d4217f25eec5e90bb91b5e1e0859f0a5612d4211807f09a2011c26e804b047a01242a38553053a26844c8891711c625f413d82250dad2f6e098810a8c4f18d43134bd9866a2e2a5ebc331076118c634e863097ab1a745e9c6930a7517ce34f85f2979f136c2688bce8bd31a842f44bd1826e035e06b807e979f011c02683aa979b1344298853f0a8e2efa5e5c54709a214fc259852f06ae16825e4c0d900fd2f0621185a48577151c29f82bb0b4a108c2d88bc10a7e151c15d85a3096a12cc5e187570eaa13441fc8bc7878214d25e2c60d0bb90aee5e284b304162f0426882ef0a6a0f042d882bb178517862f080f90d06180232fc5df0d2a197a5e2c4d105de14c25e1c7550eae01fa5e0c54709a214fc2568531177f0bbc2d14bbd81a201fa5ddc13900fd0fe612d825900fd0fc61f8854307f12ee606d807e8c8b19243224bb78d1a19d25dac5af04ca0b3415f4bb38a3217525d8cb5f0d452ebe26b855508592eb61af839497570d5403f443586c60f3421a842c97132e2402f46358d2a18d25d4c205097d18e63338638974f142c29a467f8cfe130a5d2c5070b851a962c085c28baf175c35245d98bb21a8c2da4ba386420e520ebc32f03ad103e07581128813103c2a5840897430dac1b38028890711542414b9f88b2143c197858509212e760ff81f908e12e6e22c845d03b519f62ec867d09850d861b2836100512e6622d845d00512e5e35286a70d0d2bee0fb81f115f52e5605483aa97270844122822a858f085413282c697230ecc28f4b8f8d1a188a5c6c57d0566169a5c5c2ad00be18dc5c4c6830bc12e1e134855b01de0a6a0ddc03903f206ea5c2c3d10851075e2c381d6970715342ac840697032e0456281f715952e060f981f515a506ee0d081ba95b72b6c56e833d15cd2dfe4a083371285069e0d3821895b70d141a08ada96fb079c0fa8ac096eb012c5ba4b7b83ea07c45594b79809607f403f4b7783e60aa25bac1dd004e0cc25b9c04d069e01fa5b8caf10a3a2ba25b7c4590b6215fc2ad4b6d86b2166c29384be8c1b1a843064b6980962da25b5c1f9009606840ee4b6983ba005403f4b67809607ec0ef46518d3e19425b2c5b10aee145416b85c485730ae415d807e96c70d6403f4b618a2e0ec25afc6af0c792d3e229856909e22d3a5aec45708dd2d6e2c4855a96b316cc1e88369084d2d5e2d983d106d210ba5aac457064211d25a9c56709ea16d231fc6a70c7d2d4613182be969f06c42334b4d86aa12fa288c2650589075e22c851103ae124225cc5830b9512de25b807d0971) (ReplayFast.packedGroup 6 0xe62347c68f047d302e28781d5092130260c08a2684e318b41384c078abe16da602c5ed0c01300e075810c850309841404c018a1e1614197848a97ff0d6c2604bfd836215a42324bf58afa2fd25fdc26703b52fe615985a897ef160c16a85c697eb15b415985a497e70ecc1d545c98a2617225f8c5850ab52f2e2878bca97db159c5f64bef8b9e15dc2e34bed89ea16ea5f5c5750ae622725f4c5cf0d152f9e2bc849097cb124c2464be384262ed25f0c13102212f6e5ed881917bf0f345e84bdd8a26172a313c62704a12f6e21b881897af01cc1e24bd38b02172a5e8c369084d0ee61098263058906b60d683b8979f040c5b44bcd89da15942dd4bcb865e0e9a5e3c57f0a1a170a5e2c255015e08fa5e0c1a503712ebe068823e8583098c2da8bb105812e961e583ee815b085c056823e974707fc0ec4b9d862a193c02f4b9b8b1e1a5e3388696972710ec1ca4b85812602ca5b6c56d084216925b4c0e702152d9e10584ba96cb082c25f4b53836219fa34dc4fb0d352d462f18629049d2bfe1b483cd15e710dc21349c989f62e8a12ac25504a601fa420c2d70a2a17223a9c43309e616e234ec4fb0d391d2e518817714311cbe2c086808dbb07cc5c546af841212ea350c0eb02151a7e2af85b48d3b15bc34dc32116b91a562f1862904a11a3e066807e8d1b082425f468b8aee1a021d4c4d307511a0e18583308d03144c2e1467f8ad2272233dc02d0db919e6023868e8a77005c29d45df8b5e177a117c04b045d19de2808b92858f0b2c163448188aa120223fc45508fd0b0e2d782c288c7114c231447b88aa11ea0d9c03103650c5e0198316862b00cc18a409f805a027a04dc02d01350276016809c814300b405041058082041207dc02f01f502ae01f80aa8393010c0e441cb8086072a0e3c043038d03f601780fc863300cc18c41b5806206d20e6c043039903e601780f8865301141944327808a0c9a195c045065511f622a847c8ce31abc338460f8d06183a2f6c6830bd9195e34186768cab1a0c32b464d8d2a193230bc6950c2d17fe34a85fe8c931a5432a46218c921882335c68d0cfd199e346868a8cc31a7434d462d8d3a18b2323c69d0cd50d76323835c8c9f191c327465d8c8e19ea32dc6470cb5192e33386788c53199c31446198cce1862308c6670c21184e350864a8bcb1a7c30944c38d02130a1e4c66107910d7632e835c80bf179402f45e38bc6017a2eec5dd00bd176e2ed805e857f16bc15f42c18b5e0b02162c5af058916ee2d685ba8b7316b42dc446588a61192233c45308cd1c660248bda8daf16c436b441f8776107a1e3c4f9078d1c5e2d88ba48d4b16c4352470f88ae2e72207c049081d1c1e2d98b848df3082c5b641d9809607620edc04b03b5077602581dc83c3012c0f04331809a0cc22e3c5b10b8d17162d885c48b9316c42e445c38b62170a2e5c5b10b9512e62d884b883bf012c0ef442b8b6610aa214c5b3085110be2d9842e884f16cc213431188b60c42248c45909210436024810c821f012408741138092044a088c049022102ce02380b2814f00d4053410b8092042a238c45708e111ce22b8472891f1164247448d88b21232245c459091506e601c81b8838300e40e041bd807206f20dfc039037d0c8e01d83228dc316b45a9447588ae11d230dc5ad0c3510d62d98434881b13dc20646c38b662eba35dc04b17351ac62e78b648d2703245c546918ada168a347c0b3012a025c2704675949205bc558466d964a2c842c68b148cbf0cc422d830f0ab518f62ad80f50c550f561e983d5005118ae26c84d701322e62311c047009608f230dc5af108116ae27881b104390ade2b68bc0856b0adc15a4409820e10222d4c57b0ada106c2d2453b80420dac5eb45118b5214f42d544ef826204bc2d2441f8a120d7c1d64409883e102215ac2b500fd10b62be84b5056a168a1e3c509077614d212fc509178d083e2d684ee8057035c0158b6504be00ec206861b0c561d54035806f00da1374255807116d2095c285849316ca188c11d820f09be1c842b2845309ea16b438787010ebe09842ba81b108ca1cbc33586af0d3a18f434786a90a2214ec2dd813d078e10c421687448c47159427a850b16ca16b416486230e4118ae015825716ca0acc169830302c200dc01d86910e89188e38082130362098c32f872e8c3700ac5b286ce8a0b0b2c38742438d761ad416586bc80c311542818575048500ae06b802b0ea61c0406b802b0ea600ec206875501ae097c01580610ea61bac06b87530a0a0b3c3904505807206c458040618d6a1b0c16786bc8057097c2d6803b081a018400a806f059200ac13a81d90bb2141436986f50dde1be4229821504ca186c15f450580c201bc00a825f005609d40ec85d9059216b401d840d16a2141437087170e9608442ef84550c3707142ba85030c861a3431186750a1208ac336847c8a0b097c0158b5109ea09842b3806100de005413a81d90bb20b242d680370076114c28286d90dc6084c15f85750c7a1904357869d0d461a4c57f450584be00ac5a881b1002a13d42b3806100de09d40ec82c90b5a084428285df0c7a1abc284872e8a0b06c42ec803916ce1c62121c1c508f900ae5e2802b0dda0b54380402b89ea0b242d6803b081a00ac2c585670a0a1c0c38386b10daa085413185df08a6)) (q (ReplayFast.packedGroup 6 0x323e25684f70a613236077810c9917039c0864c89840a2dca643c3cd0851311e2ff80fc8ea30d5c21240198026006403f40178022005c03f45f18bd21d42007cc4701f9001e007800706fe17c404e4c8586fe0272186c30d0645320e02283051739320610584bc8123047c60f408f811e02442704c7f83f2068263ec07900fa043408884250afa03ba2f0c02f0bc131ee0988c0298f30f2c2084c7787420e942704c7586ae0f12639c335060a0c9c18a86130ca530de1d4835f074e30dc612c517141518160718604981f027c6128c0e98e3038c13680fa80bb0d5402e4c6f8086178c636c6390551072e30c81ca988b03ac38c4c2b803e02ca613c3cb083615b41fa4b6381b62d8a4d4c9a9089e269a5bac09317312da6495844f12512906024804b182d236605c88d8947f14744a14a3b8246251248fc37b01860282432c49510c9239e47389b9067a273a47ec91f11fa258a51ac529096d28ce0658a0b811602ca4edc0850135275622b845d1829247e0f881eb129d239e1a283411365238e0cf89da8ea317f461546fd8dfa26340f389788dfb07d40f589688def111c22289ca8d93089446f4665939a14744c5465d88ae11746094657923e246c13688e68c9f118449f463b808a010448545959276112c4cd440b8a92155420544cd93c227642c6899e894f129c227844d13a9129e4e6844b1395122622b845d090f08140de448593b22744227894a880b0e1c1a88322880709ec47f41a9806e06a21f6c96311f209b44ce431980be193c18c429586a203541c583c4851f25542308994847f15242ab845908ba01e409c81db0539074649d893504da23a20d4c0e9011a2e6209fc45708b201ec03c84ba80a7050409f8028809f01040278a1880a31314266823e809f238c47080450086290451a81a9090a121c24483ed009e16842d183ff0b29013e47088e3008628d40228a41035212241f680ef090a0a540278a4518e20a3c0e88c2f034211ca027c29508be010c51a8c45147623844718045148206a424483ed01de12145248477009e014c028858d094e197432b863b0cca31b4637810f04ea0ab214ac043146a311451d8045148206a42428a49037628cc14a8a450b1a1bf43a881b10d910a560218a35037628cc47088e3008a29040d4848907da03bc2428a4918e20a3c2ad8c2f07ba0a521f6c0451482010c51a81a9090a292424488e311c215142b6856f188a06ec51d8a3307da291461783e9052b28fc2028a0a8353010c51a80451482012447188e103520a54147828914761bdc1ff84030b5229142b781bb16ea28cc1f68a488def28ec0218a35008a29043418a3f16d215b42b781bb14662dd452483ed08c2291437b83e918e52dd60ff8c7496d3011452086831476010c51a88e30cbe01f41a6834f16da29140d08a49147e28cc2398c268353010c51a80451482238c4708b6903ba008c0d48c7708062dd40874c77808a29040218a3516d207740118c71148a2dac519856d0ade311451d83ed149231d61a784bc87db15bc2b68c270b1a28fc37e83ed18e709b45054c7182620ffc0874b69808628d45b58a33008a290403e807916d229141ff8331004a043a5b4c043146a07f451d81ff149201e4209858d0a221bf41368b69141531be0968131146211145224c6d808a2904027805307fe105c5224c278b1a11843a8440584da118437b4403880610142ad4b7580f601e41988b75061e0a546134c6b83fa07720d0c1a103712e8e0fd8209091d122e2488ba3091531a623a820516b9319e0668b8498cb0ae403f84b50a210d8e1b184268a730fd41c783f28a6f14e4262853698c70cbc6008c5f0822124438c81ff00460762630c6ab0cce147a62fc32f0b0a101a62ec5d3095611ba62dc6610b1d2d562b78b548d4b0304125809b0bd21892344c5910cc21a22283c5070d49316610281c098af0d541914c5584260afa629c36306da0c8a34dc43b06421a6c1f883f706b60f2c2124c518ace16d2627c32107ed31361468718989712d4015807e98870f1406883b08b2f09b40d94595825e167c2cb8595091a0a2408780ef81de03b42ad4c299886176a1cfc13118510e5e25d8be709810e4e1cf84cb072d0e161c9838509c1312607d82a9188f18e43014605866a0c1407c86050629072623c81c8988b04bc0fe82890579310e2f281c7044202ca291c359078a149429184e08c17167c1ad84bd08ea167c1c084f709790ebe32d860a87530ea41d74c418a1a172a61fc5e30c5209322f8c3150c9e17c261ec4bf00f2109261dc0db078930e60398424986f1314269839a8c0b193c3024c35826e109218bc495062d0e062cf84be853f0e041c684e0852f0a7c2a682969867082c1ad859f098130c60708104985f0f6c1f2855a985b00840534c1181963042078c0f10ab5184607080f888d7068c0dc405d88d6130202dc05b00b201740d986110c0617bc615c0fb000e026a611c05b00b200240068c2298530ffc086428b85160a0c2ad4c27851e156a612c6110bdd308e04d8c21980a03e260fc0e301f130762fe80f8983718443014c19810602aa60bc5570a920a7260ac2010379304e10181bc975700ec5d54c118116029a511c0bb01722b22325c0c7017a288a0d6c1e5035912a62f1864b09511a0e1a48682981f067c0d94c0d88760fca1ccc03b006a) (ReplayFast.packedGroup 6 0x133c26c868f0d75273e17a8459113e115c44b8497131a07cc3b3876b00fa0ccc1ab86bb139e08840648b51054e201269ac54908ae11642a084b703fe1694699c35b097534be22b889708b2227c15984b7045a125c17889488d931b244bc4d258a1e3492272c21109c9201e40387b717fa2262644c3591a552fae4038801092e200a5dec357177927de55d89f704362b325c1caef1692113c5a24b03963e2c0c10d8a0296b711342258b42952f106c2d044b584d22d6a1e8c4b3096a01fa1b1c3d106c5229e1b48d2e913b144c1af83b0910b14342bf8ccc8ceb19d45784877869a0d5c1d3484780723222413c5d308dd1f7e024804d0821120e2a68b8286230d7c18d8310845b08b442342c7886e2d62116c8a7045a04f469a422d9a6a34cc3ef851310ee32441648827110a0da410a8275058e190c5c78bb7090622745f5822c89070f44622422d8a060714116848301522a5a69acc87110934ce28a82d717a621da413c2d5104d34c60978c028457140c1154d2f8a260ec21a5c34b06613346131856719c510be2d98cd1085d335627a8cd4977707545dd4d2d81460e72107c20f058934ae22c8457097926f627385b484570b2c35381c5137a08aa283c2630bbe159c2834d29863e0fda693c08d005134961978bba9a473244170872e9a43087c060821c944733a41978bcb144604245d04d1f892a33ea68ec2d517b9318e2878c629a37132c1d34d198ada169268bc513074d34561d38d13869a0cc241dc83b086e2f7c41d459196a207cc0fa85909a230fbc0ae83f49a1f0b846484d0d81d6342e04981429a13040c1f84d078ba21a02471c4f706be0c841dd8b9283cb07944714d0586a600ec02380cf040d340e1af8bcd87760e524bec3d912fa2f32680c31301ee0fda67fc0e10bc1337e2788cde93a7115c4e94cc789f6331a64dc1f719352ff62788bfc87030d6c1c04c29808630a2637c03118dd18be2788bfd036218ba67ec497112d33861328ce10d4d339627a8ce499f713fc28f4cf985ae324267bc49b11051a9e13286a699eb085415f4ce98b0a33a2679c97d0b750c2e185832296532cac594844d15a933c61af839c998b0084662479b88661e6a677cb590849321e21b8c868faf09143eb4ced89a60e72675c56104ca0a940d88c550a0f141c3204cab8ac632aa674c32f08210d86051836507350c7627d836100520c741ca4281854a0a02673c21519c7338c15f4ce597c6338e5d885ba8c7f14342bf863e8a0f18b4137432d8ba2141a188c32d062109c613886a899c30714320863104fd31162c2832f18be311420841df83fe077a665c1c5199511ee24d847a93a7116425b89e089cb13941228bfd13a616aa5d3c257174d10e65af866885630ac40cd830286df10e45ac41d383a60a620a0c14106de10ba66fc49717f933761678cb299b70b5464846d78b060b5436b426984ce09a266cc0d11709335e2c0855a99ab084c5da448b865e1614287848a952f0c941d843c387862de2522caed148a05d454b4cd3807600e423a4cd189ae156a667c7ad092a1ec2666c04b009a124233bc1c50ced332e27f849b0ae211f2664c49b0ae21642663c027063a18ca134c26900512f965c78667045614840e18be4891b14342bf848c85b3145416c84b88c7f070c24642c38c7e0b0a662c0250285330e0528392950b2a740c28a7c941f28b40c78a848d2f1a5c53f818f14491a5e0bc817d141d0e460e2869687070e0c1c884e09983131426983948d0b125445246718ce21a1265fc131021932f624d889497072e0c38c8410997731a425f8b5c8e1f1c3c0ed46978ae213fc24d847d0d2e1642319c47518d206e2232c21504ca071413f822b171e18ca215c4930a410f66276856508c90f5e1b68053085210ac1ec836f00510db61eb836d084d2ed62da8bb117691a263448520997318843564cb398a22ec42ef4c5584c63152655c2a50ae61642632c5d318c9312e2598c4a98db07bc63644178246105a641c3351905303e0f28c0e98930484624469b8ade1a6a32fc04d0cbd326e0948cb28c9b0d1c32641cd83d60732305c20b0c1530f61ad8c3c991704846554bc980922f22638c12118e107260f581c88b2f07bc2cb438184160e02087c131021d313609b8750825704ac645405d840a017260cc20b193508fe098823e981703b46264a238b0e302a325c0b7183102f605e8a228b5f0324325422f83f608ba163c5af058d30960658c24809f00fc0274c418afe310206bc4c901ad32de25685d30ad611ba5ddc5870921081e1038bba985b30b4191410f8802043a65ac56f08e532ce2c682ac9963010408e82ba8c9b07dc18ac12905750016019864d0576001418a4caf819e2e1226ac4d509be0ec2611cc2300b532b628c8250995709b407e4b6384122d8a654c3bb096d329e06c83c4994b0e242704bc9825a2f222a1c5430a96169261cc0771871115622a84ff0cf9328e169829a99432f741768680993f139c6284611822e184236bc5d10dad03ce0978287021503c607980f0992b020c64a4b5589f62d520e6c2290399325605b809c839b11e40e648cf810a030c4678c94993b14942604c1d87860c8a331c639055d0ebe08283af0651105e20b8c1d0cc5326e09c859f057932661828326992f0d3c1984c9581860dec04e4c93810a0272648c58117b9))) (q (q (ReplayFast.packedGroup 6 0x1b3617089aa8c9f159c2d6810702ca135c2288457098e11643d687b10f2e13b432786cd0ef6140c2ef82150c86334429f866b0862118c1898373179a1e82366c5490aae115c22c82d304ae0a644d5830303fe174c25e464f8da21b3425181650a320ccc327822105a6095c49e89571326260406281ef024a30fa327c4570f5a1ee43c6877b0f2e13b4659425183e60314128410782ca15042498827020d073e0e7820c88df0e2c191442f938611344df438788b2116c1ff8330847f115c3aa8760820f11bc24981650a92133c2ab8457098e10bc3278533070e041c1ab83c1178608fc0988ca2820f124c2638165099e193c29983bf070e124c2638165099e193c2998457085e21cc205810707822f0a1c3c64f085e11bc22b807900fa0e1c212877108ae2d6443f438788ae059424984c7099e01f429987551482116c3f38323070e1d723f3c5550a820fbc22b8771886e21fa327c457085e22643aa846f092605942a4855704b2095c32786bb171a1332342c5490aae096412b86bb05ba0a62327c22f026229042a484cf0aae131c12c825707f21aec1ab829905d614ba217c4590c9e11bc52085490aaa155c22e845b0a821a1424b888d00a610ba342c45908ba116c43a8b571105193e3af84970ee113963db84970f610ad601d845708b60d4460e82b488df0bbc24984c702ca133c1f6c2f30a6108be2a4855708b2117414d822f182d0a3e327893482b305640a2862a82cb115c22c828f07da0594342889a82cb11bc0b2892f07da15242ab845709ca0a640dd884712c513960b282e113c10596497846f07da0a3c2a4855702ca0a6416984570f72226c27287e682cb11bc5b4813f08b2115c25b8a410aaa150469a81ff0b322eac0b283f4925f0fb44044847913606c43dc43ed87da11be159845908ae12dc1798a3e87db09d44238c5708de267447c812109460fb44b181ef0553003c15444a388ae11740df446f851e115c22e84a3037e11ba251c45708b234ea237c28f100a150462b846f108e09d422b856705ee0be44de81d1125e1a8c5af84a3108a325e1318c55042605c4162476188621d764e7887e894720142c58459092a128425181b10eba1d844aa8953024a03145c54c5798ae325a624c26d1891325e2ab85491a6a0a64169845908ae12dc69b8b69027e133c26b845b17f2325c086801d01660ec262bc45908ae12dc423855508b615042cc83f5181a315a5c8c66717212e36175829896af014c5ab4a3f851e15042378a3e908f34e4423828f171a20146974b8d88ae15045c6841b10e534e642384571002290414784e70a92155c22c84b71a7a16640b2829905920b4c69c4847948215242ab845708b2211c25b8d3d0b320594170829882cb2da401b81011732040c2aa854103fe1aec5d583ef02a20594058862a9a7b34dc22c8457096e2fe40954847908e34f46974d3f86620e9a69ec037148204045cc8541171a0f8c1f389cf13ba333c696c43310b1333e26b84c71a59211e1478459100a333c24a841b10e90e5e102884706b60e5a4e7c45d08b6273a69dc801092a200a679ccf308c534e63ec8cb3108934de2a485570536305c1698b749a5f17544e94ccf851e15042498b8d100932f64df89b106f6230a1cfc313073d31ee131826e97b325944c7821b11992f164b2899f04da23ea5bac1ff0d752da622b845900ee01d425d4a3f93a6201622c8804939f014c361492f88ae116466748a9829e04040b1862a900b201444bc49f092a228a402c45708b21ece65e88988ed714744c747678a92155c11982310531199633289dc8d27252451f89388d1f06c44b2449992c211844db447f86a60fca1cfc3ef02ce0fd2161c49713a50a762d2835b0d5d0a3e22c8549099e135c2ab845708b6150414784b7027e0acc16182d305c234d42d2829d06b612ec03a847f073e042464b83b0873f133c26b839f076111fe0598b85003a04345ab88888587116422b828f096e0acc2c5868f0ece1dac13a85490aae0a6469a81ff0b320bdc25d833306b20b0c4a289391276250c09481f30d250b0e4d484a702e2055c5b4428f88ae225c22c889f051e0acc116865d100a125c4b181b10f650a3e22b889708b2227c2a4854109320a3c161868f08ae225c3b6876908b2227c2a4855705361084116849708fe252224cc68f08ae225c3b6876908b2227c2a485570a82169c1168497099a2524170829b08ff26ac0bd817111be24bc21ac0eb16e90a3e3b687690a92133c26c8557051e10d435d82d3053604c45e2807e886b115c44b8459113e15242ab854105320b0e17085a3045a125c4f0428f8d1e115c44b8459113e15242a08075051e0b4c16e82e10fc221242d18503042a08b42b884971292263416186c9170a05cc49742c38592070c148847d122619cc0b682c2851f078c209868f08ae225c3b3876b08b2227c13a85490aae116c14d82990386073c0fc81fb0fc2140c4e7822d115213b42b289510d5614fc5db847f09322f645cd828f0646106c63d843511112f6622b8897126a118449f83e703a220125cdc12503322e2a23fc99d12922634231847f024a03145ec49cf8ae2158424b8b9b08f91a3e22b88970eda1da422c889f0a92155c2a081951a5e0b7c17c82f505360a640968d350b4608b424b84cd133a26ac4e7868f039e1f8416788488d1f) (ReplayFast.packedGroup 6 0x8ec3e28459104a140c249856105f2254435586a90a7e2edc333866107b2118c2eb85d30a4e20b42b8858f08fa088c4c3844f1271175e0728459104a140c44a84930e1a1c44029848508ae20a425b85210a3e162c0f68223067a25ac5cd89368ac3039402982c908b211742b081e10fc21f122b0c48500a60b240728549099e13642638541047622542d185310585014e072845900a6209422b88210ac2175c2e98829092a1b34072845900a620942b085d70ba620a427f845710421254417859909da0b8417c8951127a26a45c886aa8baf039422b8053104220bc2b2856108b2209441684970ae2175c25b852705c20be44a8893d134e1aa42278c5a8baf039422c8053104a115c41084970d9a158602986230ac2039441785d701ca15242a084850b461c4c26382b704be312a2ebc0e508ae014c31185610a92150424285a30b4a0d6c2c584590e1a1c4441484bb03c6175c347898f133e252c4e880c5024a0edc5c5468f81ca116441284ff08ae20842768493076631844a845d785be26b22b0c0e508b2014c4128457104220b424b89d3135a0b7c072845700a620844168459104a125c31184cf098e14643688535112a32240f182050bae039422b88210ac2116441284970e1a1c44242898f133e25944bd894b13b20314092882f09da2544355853f08c60cfc63781b10d29175e072845900a620942b884571042158424b84130b1e1a642eb8951105d188e16e89ac8587039422c882508ae2084161882c80a7014c16e82f713590a762a4845708b2150414e85a28807116422e81fb03b90186201893a80a71a3c029806109b2133c31184570fde1e34400870104ca13d4109856519c610c44e787fe80c32024029c68f00a61214072854908ae11742a08845037e1e5c0d8895512ae0a941708061109a200c2d28895129e09ec48081310b5204421ccc84d092a212440240e9806e117422d809301d200a2030c2e11009014e3478061090a115c22e81bf00a6201417089810eba255c57d8163029e22fc490821b010a1a92029c68f00a626ac170880280a7115c22e81bf09b2133c347862301ca225411d82e105be2264029807100de00ec1cc889f1911014e4e7816908ba116c02989cf02ce209a44fc457098e1164037802b0975209e22b816b086e2262401c4851006209a44cc7ab087221fa402c4850a92131c2a0849309ba168c40247dd8426338a347c4a300c21dec22b87d9099e131c3e487bf0d1e10e44ab84930fba0b84298468f8d1e1f6244ac45908ba07fc0ee4827890a152422b84c70a82168c26e884d11321edc402843890070a944ce44e582aa0fda201c403126d07160d8895480c30714030845908ba039411081e1104e25ea0e2c45908ba039411081e109ca071444f44e580c2116441d406189ca099422c845719ea190c3228bb70d5a018444a89511149139622c845d01ca08840f0880312f615242a084850926200c2d184e50442039422b8459038a228c44a8ceb17d5200e22c845d01ca08840f08803113f0b844b6480388ae11640e28895114a13b46598802890b0bcc24248498ba62122413c83b038a1f22242c48513c20394423889f05b60bbc24283ed0fba1f864bd882713591f7622b84590fba1f8424a87d89147228c41681c50fc9227e26784d905de0b6c11d487590ea2502402c80508ae11641168cfd113d246e19d833913ad101622b845b080921d649b847912911eb63d689e090e70d041a389b4908f116422e8c6a900f26c4230895a8f5b25ec23c89c6897b0a3c4a4448585b6133c24284d908b2039422e820b03ba0bbc11d4485897a166c16d8489090a201c3d6884713591eb622b87d90f5a2592423c45708b20d645b3852b0b36209e111898e900f116425e859b01ca117410581dd12f5121625e859b0b3e0bc424247ad8f7e1a3e0d8877a897b1164072820b08ae12f403d82bc88a3188410f443997fa10e462a439989ae115c26380350eaa1b3c380839903621144398468586b619561048d2a89cb115c22c84e50f5911464ae88b706f625620b2c8c106fa26ca072c0e508a2082c0b282b31912133c26382ef05e614d2327c5d712a11146072816507db133c26382ef07d90f2622b845904160f2220ac53906450f261aa84bc873f22d449c821b12690c2648d891d043622ca14cc35b1a5508fe03b80751a55041e52085490aae041a072ca4102ca15242ab80e5047e0be416f810785360a640968106847f15242ab876105d20a62083c4cf08ae131c22c85350a620d6406c81ff189612f2072c4a3020e0e7c327882702ca1a14520845701ca0b24170823f0d1e211211fc56709ea098c1098c5519c6190c29f8bfd047d03962b385ad02ca15242ab845108ae116414c83030386174c37086ab0d521a8c29f8bb70cc22d7c5fe8807112a21142b88263042612045ea858f058a0c240728415064e19541e448278c9e0e7c251810708ae226c4238bfd126a19a45af8c97109d1f9e4c58961043623223d8c97f12aa086c45e477183de07cc4a9476188b211743b0464f94821c043ff8437139d0e7e3c687b90ace041c0b285490aae116422e864f05920a641cf83030ec3096412b81da873f115c3d684ed08b21ec42aa85410ba625443db86ab0d5215c429f86610b1e118c209839e8ebb255c4c9826d11e11b4626784c70a62)) (q (ReplayFast.packedGroup 6 0x39c5e780f304ea0a2449e81cd126d0a1e19280a9099e135c5f9424d8aaa115c22d854108fe0c8a111c10102b1071e4f0876b13a106ee22b845b06a211ba0d9c56509da33ca0b2c9d1088627620aec599096d05462aa845708b615041aa8414825f0d341c341058f361e7a07bc52d187503a60998750810b149c25b4003810a26dc00188f30882056c49f4085800623cc0a8815d0376249202dc04701d100d622c845b0695000e001812f132a07cc0f785908007016c09789950242000c48480e101ee03ec11180e1008204bc4ca8121005e17ec30081351712239c082827504f622544b7400380b626cc0978995024200bc0248085050e18040e3800311aa00fc2ee85e9094625641368c7101f6249406f8035118232540b2824c806b117422d80351a4d000e22b845d053a0a1c30082eb1306016c4d981c7010a01240978995024200bc1368c7101f62494001800d086a177401a860d1182086c0d942eb809204bc4ca812113aa25641368c7101f6249406f843500da32bc3b3810a850f016c111828685c707ec11886ba850f016c4d98085025e2654090802f0a92133c263854117120114021803f136225bc46a828700fa0d341a786bb136a26e42d382310b1a260c299851d04590a1e017805b13660214097899502422e2402289b1070e110c4da408586660d0c19b84631369016e02d8925010a06ee0b9893e810b12040dd895900b62494071812f132a048407b80fb0c0217b44c1815f1182086c04241bb80b62494071812f132a048407b80fb0c0618e422b89d50376260c4b78b7704ee268c17689ba810b0214060809a81ef04bc4ca845708ba0b8a02dc05b050e24fa02dc05b017e02e446088d5006a011c21a81791211016e097899501ee115c22e805b05c709b414ec1bf12b103de22b845903c607dc0f989b9130614ac1ac84ba80b705fc4d1829d0bd6128c02d82eb1375016e09780f70a8225644ca81210aaa260c02d84e51181016e017821b013617c435c800900b6177214ec12f132a0484623412f825e24fc4dd82e702fe268a097c12f050f03dc2aa8541029508ce1198b84825f0a7449f812f0bd2249417188c1050e0bec4c1428781820a1c4ed42e382be24fc14ec925025e17f4048428788ae117410d8c1312b109360ab89b6844726cc0e3c0c3018e23040af893e825f03dc2aa8541025e211c14482851212268c0bb8183127e24940a5c14b07ed04be4b7812f1212045c242802f008618240e385dd01c2045c082827d13460b8c1438982838f242419981c7044608f44dc833b13620e8c0c788d4847b082c2cf8c8884470ccc2a485570a9e11642a089b50672102c14e41c788ae116417f89b2825f088c4d1812f05c6260a097c4cf09b20904126823d015e088c4d1828712de079c0e380430c4a00bc22b84590ac224fc08f85dd066611f409785208ac3088c17289a2850f03142b0424d849a02d406080bb1182282c46a424d92de079c0e382231346010c312802f050e185409785d70bb904be120812f0092115c22c833308fa26e41058b670b3601fc28c8039006a2f6412646158446268c4b78043005e115c22c85d70bba0ccc23e8521990226e2143c223134625bc017845708b201dc1438c810a410a1e4b78223134600bc1438521937211f429085d7823e1586172893e850f166c4dd41c7825e071c4b78043005e115c22c8221050e260c0f3822511aa042c00e80b300ee02d406680d1127e26cc08f85dd05ff0d0c47389b50b3e3202143c22305c6268a111c96f044625bc31282871306079c17f89b3019226ec127845708b2146428e89b90b3612da17fc9bb12de0a1c4c181e7008600bc22c86f9137211f42b085dd018a0bfa2b0c11f05ff0bfc49f428785fa26ea0e3c96f0c2a09d42b082870c3a26e40f586230bae071a311c9a3044726ec11182fd1305187626789bb09ae115c22c859b0df232041a783a68baf067c32e8958890b079c0f58983090a26e22c8c95913aa260a2b0c2750c122424294c1171861148602181eb0bb9121622b84591376166c51a4481860226ea23ec33310e60cec231c38713610e66104852909750a7632f89b082b300dc0ac4107899e131c3b0810716ea14c20e2c0371151041e08384c709ba2e9c0ff8c88820f095c2a485410ba6070c2d1889505a6041c18141c38566211a072c497092a08b2029c0e500a60b240e182d1059a1f24231845910761fbc22b847d090a1e5c0e281b1054a0e6414e447d859a2112231c4cf09b211645b589d504750f662908b9713790b0e13e8906838b1e5c22b8845090a11740df81c50fdd0a764aa896304ee22544a741c381ca1fac072829d0f8a070c41782c30f2608441208459104a115c41084850a9215040d885ab0c3a191c1ec8cdf0926168c41642c385ee070a14ec1c304ae0bdc0e18485053a0b0a0e1c4630ac2039422c88250e1a1c4422b8821090a1174417856508fa20a42e9882d092e15c44ce898d0bae070c0f0822105f225444a486ab0d5204940628bb70cc2164424083390b1d11f6072882f08c611644128457104212142a48541092a175c23e8571105a205c20d85a68baf118c4c680530592039426784d9047625e411187c488fb039422c882509fe115c4108495038611f4327867288c7039441780e508ae20842b284ed099e014c16484d9112a) (q (ReplayFast.packedGroup 6 0x116c00483550646011c01d84d7098e11741f383eb128a03cc4a1839b0686032c045802901ce03fc47f8bab091204740f1820b03fe082449a893b126e24e4018827b033e032461440f388b6115c00483e7128a0d54191837108b206ec29383a30df2073445a84bb128224ec49c810703c6011419c812902b1002607a80f3094603d400482e308b20e8c43a840509ae15542a083f31a0a074421387fa80130d440dd8405094624d42aa8541073e03cc00483f281e70f9c07940f581ea0f9c4a2894307d611244a340f59292250c1a288e901ea22d4061816503920484091893b1a0a25120e4c4a3126a0b8c49b819f008625240f88031007617742fe81c9183e24620e4c2e3126e033c0238093086a23fc614827d046624f20b2c94301ea22d406188e912920d14251893503e200c4023803b099e131c3498533073e1b140b28435015623fa0b2c6c5116a23a448c89db0bd605ac15d83df147503d6474894301ea048c4a283df087e251a07ac04708b6117401d808b0052037c47489431292128c49a85550a820594064893905c624dc0cf8a33044203d40f080fb0bf617940e4894106920e1c29c8c1083c30bf40e840f58aaa155c0a980f482cb2524251893503e2250c1a28165008e116c22e803b011600a406f85e111d105962aa845708b615040228041128223fc1a4838708290566060867a81e710144a3843d1289027e04380f3129500261f388e908ae116c1918371116a00ec0ac86010bda183c050809f0182002449c85971a0a24ea0acc8e9008e184447f843502d5051e0dd8351039a041c45a89390182115c22d832306e20f9c11e88e91276048405085eb0bfe03f424481d0820f115c22e8487073d03ce001803b020e0d4c079814701b205642a485410b460ae402388e082b3051c0dd83df07ce093422b845d189a0dbc17a82f1037e2f645e28782828f0d4c1ef83e7049a00ec26b84c70736133c26b85550aae117422d88e1008e022c014814701ea0e1c1d340f386a6133c26b845902b203cc20d8683074d05661ef83e7049a115c22c8ca9047a0f7c1f3824d06a607340dd845708b2106c1dd84bb040a2f645e28780820f0594001840513be10f44ec40f3899e115c2638459096e195429a40878152000c01d855508ae116c2a0808701e6250402683490646063c47f838711523032079c00308ae116c0798351080a06ec1918371020e230c05485550a820564485804904460fcc10182df1349056664a85eb0bfe06043088927028a23d2083c35103761014054803b029201342a485550aae153c2a0862b02020fcc1c3863c81e702a426784d70759021e001828701e6041c04384d7064a133c5ca40878aaa115c22d854106a210141918371010e32542f585ff03c205641f98203044e08a417482ed131d08a64c088f11326275464589568407152426782c900a617142e78c91189905660f08549099e0564164818700a617140a28301123905660f081590406089e17d82e51301080e4bf82e9132505661f3891b010e115c22d835106460dc464a85e70be6192c11085e90bd602dc016803f007611740ac8bc90d7606f447e85dd05d6046c4874159807e02a403381e30bba0bac08d890f01ce05620f0c08708ae116c1a8832306e232542f385f30c9608842f585ff0bd202dc016803f0152116422e8227044a078436481db03fa07e40f1899d12c60bac64589d707ce23e20f0c33b03ea17740f0812105be0bc44c941e1837600ec22c845d040608a4024862b01ce23ac478829103c108a60dd803b04520f9c080862b009625d408e89028407045410181450453116422e88eb11ca076c0fe811b11dd080e075810b028a23ac14888f0810f06ec46582291176052404340ab822e33fa043c351037600ec4598087030222c2043c8b3010e07d405d833b01b200fc0548049179204b431580df01ce22bc2f08121117a2de410188b9116e08940cf80ab039218642fc422983760c044664107864a0d5408380b70176093c0dd81cd1175041e22b845b06aa0c8c1b88325020e17ac2fb8c95049e06ec0e688bb053a02ac0438228853b08841128b751171093e05482fe820f0c9405481070106021c17f81bb04530524459410781520c9414e822908ae116c1aa832306e200fc05585f90bea18a42f4809d05fe06ec45d83150a4e1464127810703ce22e218ac5ff08ae0d5422c84bb16ce078c10288bd116e00c464582eb115e0f9c46342ff899e135c1d5429d86aa133c26b81cd075508a61108b75053a25cc1128229130e0ba44d3429d84422dd41aa81bb039a0a7401688b9044a22ea0e6c45708b2073214ec29d04422dd42ff803f12d2089c4b682e512d607cc175897507ce23ac6458489129d0a762ff803f044a08a414e852b13020bfc172897e85ff17fc22b845d03d20bac4c483e711da322c243895285d70ce418a429d88ae0d542a484590a8212ec25b8b670d5e08144c0897f12a6322c47683e705da1692079c45708b2116c4a18351080a06ec19188b506e200b404180b7013a17ac2f385f3015608840798b75126e089449c81cd8a561aba079c5ff0c9200fc4a4833b01e625141f388e90c2223fc0e6893b024207dc15d41cd839a0a261448846839b252419d832510ea0caa079c33b0c2e00fc2aa8541082619341f9893b0cba24d40f88cb111fe) (ReplayFast.packedGroup 6 0x122c3ac40ff84ae174c16980fe815701040554195836225f207ac0f5032a1d120d9c039007615bc27b8474832b06540d6c43700da00dc01d807119de0fc20cac03b006e309c07a873882b301b401b803b00e214f40ac4165806e00ec2a9415d884a0fc20acc54b0b02054621283f481eb03d401b803b07e201b403886b102b103d60a88437086203d20acccf9084903d6036806b00de01c438a86b10e7e1b042af8ce501ea1c120a8c4370e8105360c28a0c829714f42a583f6828f2a7c6048a80824f1c2c37f82a50edd048e27a87dc81ff0acc18140f595fe03d403f82d90e8903d616c8047009a2d84048c3690e91022e1a4830a80c3033c0fd823104b9016e2cb8c1b18e101661ee83e90ab500360068163001a05a402ac003062615542a083f6806b000c18985550a820fd2006c19900060c4c2aa854100b6030407a800d1a2224e2006c0ff01ea102c01a819900060c4c22b845900120184006827508060bec4a4887501210036030805b016e066400682e305f62342006c06101fe002407a840b006a066402a805900ae000c04582fb126e21d44a0830506520ebc32c800d0395022e030819905f623fa030c0ff001203d42058035033208bc2018061011615242a085a7127611644a2894910ea1634411408b845e152400485410b4e102c18084cd10290186117840300c2022c180891504f625ea045c22f08060ba404540ff80b6030406181991286261c18089d081eb016c06180f513a2030c0cc894301820c044c340f5800603d402d80c1016e234c1d18985060a241402c832718e6194c1bf85fd131618441f188ec81eb03d402d80b7016a03fc1d1830111c103fe17d800906ae15242aa854101fe168c2088c3481ff000c18984d7098e14b463a843b073903d602d80c1016e066446889390746066400482e310ea252400183130a92155422b84590822024643889d5051d016e4588199116a02440a2805a812322c40cc88b500060c4c2aa8541030a052c459405b830a22ca004c3590399000e07f800300b60f7c00483e7049a0dc407a812311920244496803b024e2444024843502fa2372093c179001102a60fa81f703e202a44bf410788ae1164083408588ae11640424123800606ec004805b07be03fc22389cc820f149c0ae40ff88820022048c0bf012203ee6028c9281eb000c02d83df07ce002422088f681e711044e640b9866e2e22056c45708ba1bf460a88fc815319744a940a1823a0a2431d409f81c6178202dc0090006016c20286f6810f133c26c845908ba07f40ed81dd16f20a1406d8bae80b70024001803b0aaa115c22c845b0a82016c1aa832307e6040c1b88489014206ec0a680a501fe021c25d8b730092011c01e804b0a32049c04f80a91396257c4e08975066e00c40d640a9889e24a40b6890c8143016c22d800308ae0d54191800909ae131c1cd81cd01422624225898a814302a4004805b00060d54263845708b60c8c26b839b039a05942aa84890a820fcc0808371020600ec22e80b9014201240858029010202742f585ef0c6a18a408380fb04ea122405680f301ea149c10d8964820f0d5422b845916ce0ad41e440f5995a03ce13a845708b212dc2c58195055a1652056c45708b2257c10d80f31332094415685190b1612da050c0030076016c1aa845708b60c8c2aa854107e6040c24484c709ae0e6c05c80a9001207340b2837108b2102c0938683015a243c4af821b014217bc31480f313320944125851902ea05b41108b6911b62e1449540f388b21be44ec40b9839a115c22c81e30ee207b40f384bb12aa0f0c4a740ad815a086c2258960815b18ec33d83390896270a054c0b90011016e08385550a820fcc08080ad01520024079805b024503ce001803b009215542a083f30376152431583a3080e04aa054c5550a820fcc056804901520712056c1070aaa15041f981010206115c22e8147037e002422c800308161a0c0ac81270c7606ec05680b9918e112c46440ad800606ec07a80090172115c22d835106460dc401d84cf08b2117464a85eb0576078c47e80f300960774014807f01b602b40ba8771050a241a0a3c1070aaa15041f981010206053c0048003037615542a083f308b2102c3418159028e048c00480bf005a1164001835108161a0c31d845708b60c8c1b881bb0076117402380d1005201fc04081e302a1051e45688b100b6051a0b2c0c5017e22ea0a8c12702a1056648d89c1068e2712093c1270232243a0a8c5dd0bd20274458814782da22ca091c8db0896237208ec045008625c2083c4a7001103fe03e8067010d03ee0938125133103d6018802d116d03ce0f186bb11f9027e06388d8811725ac1618992810f00ec2aa8457098e116c2a0832307e60d840808b988013002417c809e8013027c04380030aaa1504468800906aa03cc07a80fb011610140a383f281f7166c1e440f588ae11641cc408b8006027c04388d101e623a449d800906aa124c2aa8541011634ac2cc815107e6041c21880f5091224d207ac45704da1e2c0d98784811724ec49c81f3128603244748121005e116c22b83550646011c01d84d7098e11740ff8205126e24d40e8804301ea25141ef839b011600a406f80fb0c02180c5c48c6d16fe09ec1c388fe81eb010c49c80c911d200bc209834302a2041c0f240f388ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4a0f4c1e903ee07cc585431d83d607dc55f4315958207a4569431194e22a7c0ba8a1e828f051c0c38171030628320a3c14702de05b4508412787f6049a0a6c173062206240a643119436063c536430b86160c44502837914010c461bd837d16710c2e59b8a0306fe2d12180c1ef03e62be217fc33d000100e6355853f00722ff2110c04704410bf600e80b285f7287454e817514dd0ae600f82b885db2ab42238aa485d7098c13287ea85d3086c02d42d98a860fd2162c7e904ca1fb20fdc24503f5033e067807e858703340678302843301240258296835706ac10c82b9803a09aa15ac04b03fe01fa015c26300550a8e5548aad0a3a2ac214ec2cd10210a1e0c5819114ed0a162238445168509fe0198031005a27e213ecc7f0382094c11d426989e22d4a12ec461068212a212ac80d04c21fba127c23707421382126c13d190d092e57f87a48487156c1f78313000508f624a8bfc84670a942b98592846301ec5eb422f89d20ed467d422b886e0f2c437422981c63122113c0c319250856387829683c3023c05341d58b0e143c6668d25065e30040ea81ff039a15440f0836b17960ec41ac80d1012a01fc33c8523081213ec64e41cd980234940ff81d5065e161c2878ccd042a101c67481090262073411083b08447144c25c420b8716028c1054087833a066c10f4007800e021a110c0071779087e00383d0842f001c25a4215800e288a105c0070639081e00382688407001c1eb41fd800e2d8a0f2c00718c9078600383d483b7001c12a41d9800e18f20e8c00707f107360038ba08397001c5cc4029800e00a203fc00700fd07262d88cd6837730e463a41b3800e0d5c5dc418d8e9606340bd8a888173011405c401184c600420d6c5590905067e19a8c98806f0dac01b409d87a60c42009c58518c500160198c8280030dec00285eb013a000400580128173031c05c416582ca2b640c98a3082cb05fc0be8a3c82bb011c02683a882b3053c1f941519532291c0ba8aee824f0a342ad405b833e016a07bc007057103d619e8033018e04942ee40b7805a02dc2ed407780ee01d425f40b1852e2fec14d40938ada0fca038c35701ed01be33086310ae60a94655827f092618fa036c0930a7501ae2bd856d152d00e61098263036215a427886ab0d521a8c29f861f0c5a2d7c5a7821d1a4231ec13982c5068207cc090809e806f085c0588098802b001c06d8b63040e168a009c03306f60cf45ce40118ace339a003c039000e00443b98769193e004401c80070ed203d437586cf048a1c8410a85010d56187c33385ab03a21d52008c0f50026004400a86e68023004c01b8011007209143658be909ce337438e403b89ce3372009c037002203d400981db0dd1004e2898013006e139c01c8563002203d401d806b0db207945da406b89ce00ec12281ca807703d436a8cdd0e0500de01b800717d208b407a86e5007200ec38482a50ae61c6c67081ba8077144c009c58305aa17146488012806f001c07a86e5059e1c6a008c00701ea00dc00886e505aa1c2438d81fb037500465f48010802b03d42e7872f0db5004600884e7006e00e407a803b002a06b436f401589ce0b242b38cb30a0203d400a806f05aa076438182a50ae60e44344883b0926123201dc2c901ea1b9c659871c806f2f742bb815880270bcc2c185c5002601b4086829b0a8a15642e7806d006e00ec0388150802300440358c910e6d01ae16a8be9024d00460038765002203d403580b30dd21404289806d0026057416482d50e16042c38f81650eb615fc5e38ca105ce1a5a0b2c57508c905765f781590b9500e60ae82e1007105763808c910de500e6379872f0e0100ae62a81b116be19fa003c06d00d600ec03780710392001c20685d3005613e40ae82750dae00e43b986cf17861cc42d68211039a140c2b68c5d0ebd057600381c9007600dc613856d0ba600ac0b2873700de03d400a81d90bb213e401d840d0d7e1b6c39182110c361cec0e685030e79001e00381e100da01ac0378071036605745e141e183661cea003c1c9000e07f436b80390e160784381415d80da00dc01d8071086e0cb40ae41fd800e00e40e487730e4207862768cdc807303d437586d70da9001e0e4856901ea0054037827504c2076400386e7054a00e431786b4807303d43758493092e1234371400780de01b413a82bd039209842b4845f00721acc3b7871d09da085435382cb19a21b1c321864103c206c429f861f0c5a119c1398507043e34841a081210546001c2f0403984ea00e43b9872109da1414659403980721c7c1658ceb0d9500e62e882a50072181c27681cb81ea09d41218cb30d79072635b87010dae080c37f81cb0df61bb407a86d309ea08440fe86ef0ae61bfc2d680f50da600dc01d86a704ca0b2c3208ce3039210c422989a107ed080e38086d70dda174437f803b081a00ac37a86ef09f2159437886b7086633920fec55d01ea1c0437f86d30d6e1b5c27a82110dda2ed437741fb842a08aa0f2c0f5042a084c35a41e18e9e1c7421c86c683b7091436541d18ade00e401d8cd308e6138c21541cd89e6114c0d881d1169e076c5f686ab0c3e073433541db86e60dfc22884c283a313cc334866f0c8e19f431086a9043e0ddc5f641cd86ea087a0e5c55f0ace1bea0e4c1b30de906ee07a80150e6a) (ReplayFast.packedGroup 6 0x662b78d28802f006400b400185f20bcc000407d8cae05c43ae400185c20002018cc431a2d000664880010062040465f4031806200041f0813117ba32442a4810c8063034c0008031192200042e78353021d015e3eb824a80630c4c00183e5026216c42df834f01de049c38c4027823e027a000c2f305c200042e780271922015c03e81c0804f14642e7803100020b84620808f0d3a009a047c35b1751009e28c8c410ade2d7426284cb0b9616040dd8877084a01e40dc80271a7d00c600085cf06a60b84648803100af109403c81c080630f9c02b80010b9e0f7c17b82e1188232440b580310b062dac2de83531872109403c808f0372068c11d8b84811f173c1708c910a323104341832103760ea2018c46d18820c4c00183e50b62172c61780f10a2a069410a826a805f00c4017408d863a292c08d8a568003173c00081ab05ce0002020c09b03ed00c606280c6805f031c06480c113e5000605e82e10002055c17080bd0002053c06980bd05c2000428c85cf00ae023417b814f00aa0d5c62085b107b6324414b8c390d0606ec212889d07120454289806d18ee12e4020808e805b00bc018802d13c9010628c84b7028602cc06f823503ce010407e817f039103f60da81990bc205e4193408f8a3212dc07e81430166037c11a8041011d03f655c8ad3159629741368348811f146425b8b81036a023c07e814d0bc2064452c414d81820cac12489eb13c627c413c826d0ef9023e563819114f9023617080bd0002053c06982e1017a173c620800107b60d4c648829718721a0c6628c370645000602b85cf0a32053421d83df05ee000464881ba8003146462084b70002023c0bc82a90a3a02320a6c0570b9e05ac0a68c4100ae05ac1f383930a32173c25b82f700020bec047851d055305cc0bc8a7480030004542851d15420614541400195b62b2c56e89f5150e0d2c00040a387520d34051429798a62bca0f0c4bd073e092a05ec5190b9e0b840f083e707be02f20f0cc410ade32d423a8c3d098a2f4a05ec5190b9e0b84620856f017a078465a83f7079630f20f0c51918822d542b784570b6230bc64885bd03761a0c61e8d1b08e107260bc8a90817b31042b7854d192202f461e8470836b1284252849d112506ae1118139057a01f41d5414d992203a202bc05702c605a417080d382962f72047c173011d028e28983ad07520d9c198408f82f229ca020c041075d015e02b831b01460e2c1f283db07be023c0698c410d06029461b41478d062272069c313000616c42e085bf05aa0b5c1c181ab0ab5023e18980030b6216040e48c910fbe081c2e0838305ae06aa046c17314dd015e2e7808f00ae034c6088519052a029c0a6808d05c2051a0bbc11f06f5051e0bb81b5028e05ec18841b59426147450b417782da05dc188414d8626000c1a985b1185a11a41aa40d3836a034c6088153029906d660880a7011a0b8417b837681fb29fc5258a8114f229ec13b826d055102ee0558611066e18045678ab50c1e09b40da40578b620c4c001851900ae0d842e7851303c2023e6878c3880af015c04781f503da2df463f8ab8811f02ec179808e81770c4c00183e507b6173c03a8c39017616040e4808b017a2f0423840bd898a02de17085ca811f015c28c8295182202dc189800306a60f9c2d880a7185a023417080bd18fe11b414b808f057216f461740bd817a2a0c52d8ae715a22adc08d826d01f902f6120851d07860e6c5438ab915462b5c13c8228817730e42c08410816f032405d40578b9e146405b81e30626000c1f2835307b60f9c2d8829505ee015c02e84c1169a2acc18f8469110a14345b781ef011e081c60c8ac480af015c565834518fe2dea05bc0b707ce146414a82f714aa29f456483b7015502de28c80b518ea0bdc60880bc813707d40f681f303422bf2000cb810a32000408d839b15a231d40688696800302ac02085190002002c04d8c7501a2020c50483e31459026e52d83e315c9002e01982bb0bd60dfc642800b1739020e041802d057602dc2f58245013507de0fb81a183c606840f341f783de07dc57b43c394aa147452e439b958a14745694319806211841a08318816f0e6c05b43af808a010c545418d831a28f456c817515250d1652a8abd159607ac1a243ab9922109200fc01f0046050a18ec121023e045c53f4315863a0c5200bc01702850e9e4c8898f0ab5033e02380ce8743005c053439b8be6192a1ccc9ff13ce060c4f440c7873202fc06389fa873327b40618ac887232a94518818115110d165648acb14fa0d140554387948605d454a437b824a046452642fb8882111c58e40cb808e032c03f414d829a0bea086c5b1022204341a78583170d02f605e85af146d0dde0a382fa86eb139c2af83d886e728e4566817515190dbe67883c486d307cc007436188d213f2007c121001e0aba1aac51303c102ee05d8a28869f16c408685bf01dd0d2e06280c915cd0d264fa80c115722a1c4fa81ed0436308c055430f861e0fda1a1ca9b02ea2922195c0c5018227ba193c441149d03f607e80ab0c061294331432581aa0f1207ac5fd01e90aa609082a8852713e4681405189ba095c02841e9869a0ffc087c1310849039e19e88ce80b3039c0878059179d043e149810e80b30a3402c41e783d20c940fa81e7161d0c960f48b0903d6)) (q (ReplayFast.packedGroup 6 0xc18981a10a320d5c00f815f01fa329a00fc9df0882252a00cc02f0292146420d801f005e00c40d0813702be0bc416f815b033a043c1a6835b056a1c1c1e585190ade00641fb805d08d2013c0f480750092100402c81e300fd01d65918a0514d22abc5828b2b05d22c4202cc7df0686020c077810b04ea085c1d48095012e138402c81050a2e0a5a02cc3450435013e1438a93030a2aaa018c15b06b60f2c0188ca6805f00bc0a9804f005e007c20d81a10a32058c0dd81e900b230441d4405983d2100420e835b014a1a6c15a84b71866124418184d119820f94093404f805e007c1ad841b0a32035414a8325071a0d341ad841d0ade051a018c143069900be00f841b0342146401883cb083a016404d802f009207a435082ff0b662bcc0a0820309a6085c5dd856f096d00be28c81a10836007c0188059029e2d6428c834d014e342c03a83cb06b6146422f856f07ee01746748b4d16ca078c07883fd069e00bc027844d14be2a244fb80ba80eb25340bc891680b310741e5816b07d206ec19d8401179e049c145830280630d341e5841d0062053c34d8c75069601da018c3cb069a05ac018805918ea01dc67481cd179d01662b783cb16aa06ac047820517822fc2027c1a515d1007e00f815f003e106420d81a1009e07a40a9829b0a320a54192837105f6110419b404f803e06840a981ba803f106c02781a1003e0b7c178815b0292067402c82a30686062c0fb4059883a012420c807f03c60f2c21484010b8e07a428c8ca718020dc434e8059074a02f40418075021609d405183451561020e499818b135d01d607681e9185e0b9c67b888c80b302741af840100920f2c26a83b1055202640f383e5185e03bc10b81ac803f013c1e581a1003e053c5e783e900ea0cec02c407586060a2c193894c803f068400f81770882045200fc04f083a05ac35080eb083607a420080490832068428c8b59003e342c0b282db05a60a44146848f010631d4154835300ea30bc2b781c1018e2bbc0be8a46818f031c036810506562c92063c297046d020e34e81bf0469013e0d082b905be0bc4027817702b60524151820901f60722027c2b905e20b7c20e84190836068428c80d9194e0d7c600815b02921a7418d811707320d0c02783a50746088405e8c79041a151c0a580c71949013e060804f030207d40da8083015628620c0ca9b14920604558431b94c6294c0c18a508573068415c811502f2082215cc1a116b206ec0a7801f0a320ae463a80d1014f029c18d42b996b21a740df872f063a11044fb87aa852f0ae42198296821f043c1a6435381d604c42008d0b0552049c0b2434f95de05e454c4147828e0ad45cf434d896e2ffc0ff8b9e853704540b982a2840f081c14d412781de049c08542ff9a1a0ea2061c0c305fd0d2e0e68c4480270734009425585d60952063c095018d00661e78018869314045f2401586ae00520fccaaf03162cc205ec1f9037e02f4615421b93d2086c553434583162c9c531822916010d0e58b818b15510cee4a6817312650cde5778173155d05be5238aef02de2aba195cb070436281a193c17302fe248a18fc17902fa28520fbc1f7165d0c765028aef14d22c8c5a580bf03ea2a640a880ab07460cec59e42fb95c231cc56f42e7967e31cc59d415595aa297c09081548553134426d83b0852f09143d44235841a0ef403f41ab8992136c1ce41a78abe26f20d0c41b0003146400085d48083068402041a582f22a520aaca5f154a2b843028ade81f7069415181ab022e307c1be80c301f5050e2b78c4e818f08d40d340a3912e1eca036c0c702a900c61f3829502d50086018800107c62f1c5ef81010042144c685814301460d5c036402180620004010812b037508de1548b18837706ec0b982fa83772a940c28a8882ab219442f414786b632ec25b4031806200040dd40cd86b61a32018c03100020b742e440a782fa05e450c4031804200c405380010b6203346128a330d02172411b8549070a3042066c00102aa0532053c03100020a5c34080cd000200c40a382e7052e00042898357006230e45e3853b014d0a5e000803105ce00845e38519187a0a5c0a3c841146503361c5814a806300c421d80010042051c1738841187203320a3c00100622f1c28985c3028e052a010c00110820b9c5e3802083772fdc5f0403185ce14640dd8030819b2e140b5403180022f1c17388410d02152428c8c39006100862898c4d01460334059802106d6345218dca89031e28c2127c24f0cf10c461a0833b16690bee0bc8a7685cf000434542bd90761e1c3bb8cb30f5d0aee1a18af0852f04541a183730a3a0a5a15cc4330fa50aa6591837f13f90a5e1c38ae884f30b942d1426b95aa2a2413d8ac2822f045c0908a8e842b0f9c1c941d98a82155c2aa81d884132a6c546851d152907de28e8b3283cf131467641c983062cba0d5c9fd140e147450141a594c229ac28e8a66834705bc51e4177968a2c8c28e8b4a829b0e440a68a2102ea29da0a6c16f02da286208acb71159900c628985b1014619e405984cb004221dc6898030821f0d7c4e4409986ca0262086c4c709ae0e5207ec4c709ae0e7204dc36d19890106020809b15ea07c458940df824a0012069c209019d00c62898030818f127c24d885a811b05dc04640bd841a08ec04fc1a3037d) (ReplayFast.packedGroup 6 0x15242638541009e0d5c00480db004e0dba027c0150a9215045df80c7000e005401f816302660d6c06989df0106053c0e286c30e49009e1f685a2802b001c01f8027002a1734063841b029e1b0c4374015807e001c00183130082031c00a804f007d009e0638015000e000c18984cf098e009c29880550082013e027814b0389009e0038003062600fc013804182c603f2013c03f0912009c0b18041008b2f640524041800e030201fc00700a9009e003845908b6031c20d8d130b16000c01989471386262c0cc8045066a00fc2ce899b024a1b7413a8be102f2244200ac09d000e000c189810d018e009c00a805502c6020c2ce80c908b2116c20d8d1308ae11740608041037e04140f087b101be10ba060c14f0d85027601380030192001c22c845b018e106c689858b0066115c22e8947138619944ee8045007e16744cd8125013a06fc4b0403f800e277a00ac4c7099e009c299800700060c4c086854908ae15042d181c713be197402a81630106005442e4027800e031c2cc89df129611344e8400782ce15242a08007007e009c00480e6804f135c22c845b018e00fc20d8d13004e0d5c26785d30876310a013c0070a9215042d18489004d00fe00380c10a92150401f80e785ee168a060c0030626135c2638b9302d2055c064803f08b2116c06385490a82001c2d1841b1a26115c22e82e1008206fc0f080c1008a271465e88070e4d030605080030626239c2c580330bc618e403e82af02ee265c4bf851d1339028608f812511dd00fe06385990142055c01f40a1899e115c263845913aa081429a8d32807f001c06385990142116422d841b1a2600fc001894b13a2259447d8931133e07bc07a8c708143001c0638599004f162c2a485550aae15041d388fb133e2f141b4400782ae001a00ac00312ce2592003c0c70b3e197409c859d0a92116422d854101ce0d5c003841b11fa344c050805b02d2030400a8049001a009c4a540c191fa000c189845701820784013c8fb004e24c2073c0c70b3e19742ce845908b6106c68980a102d204740bd88fd000600cc4a589d111f624c4466811f01cd0476063859f0b3a133c263852f0006115c22c81c712ca2784230889103861eb201fc03f05c60472063c54f018e059c01a40c1833224e406088b48303000c4ed891f125103260cc8943019224e20aac1550ee207b44aa403f808a00fc46b417b8a92153c02582e3051207620bbc0030066178c31c82af12fe1ec434a416b939a111c4a341558ee225fa0a5c06900c60f120a3c06900ce34aa059c0b302f605c45104141802e008209fc45903a904de10281b8824f1a9c5d88c06822f212c3da822d0fc620ac0fd88a0822b158c1194061808e0134030406f84c201ba07dc4fb01f5043e338851e8217190c286834881f70c842b78632818f152406340f18a16095c2e98c8e81db126c1ba40eb9a261a0c18740cf81762a7c0c88a6c819b086410340c78a82155c2aa8242817b031c14280bc818f0a1457640bf896212bc03f40bd88862ba205dc18503162a02059caa51462061c56c408b861a022a054c5d317e9029e2b38263041d02963cd87a88137152c1f7408b81160182029c4f500a5025e04b80a4813302645c14095812a026a052c0a5088a111c5a040a595d6110c57240a3843e168204ec1f104b9026e5778445169102665ad8aed08922ba204bc43d088210fc5714095887a1104576400580060c64002895a811f13ec319408380060dfc1bc88c480ef2d3c680827280eb13d4109820e80c314241d8405d86b60d5c29b405b80060d0419a89c480b320f43e886a71031014e276824a805713c40154019917a22cc45788b700b622e200bc01905ee0b7417a82ef002e146402c8047058601845cf84190836107406681db019e080402e8c11170a014c0b583e907ce11cc185806d16962d1c2268af080a7006417b801700b21064023841d03b60bbc16e82c3170a02cc00e82f50a32018420d8b9f019a033c100816703761c6413a805280bb10ec5c28a33042a05aa02cc01700320bd417b83a907fe029a029c05305da111c56a8a5f062a08a455d405395d205cc556402f863e283a00bc41d00b2014c017801905ee0bd41ab8b5901b6005c1298caf014d0166029802f0a3200641ab8c3b06c60b7417a82f71a1a0592029c05300320bd417b81ba80a700641ff8357005e146417b82f505de30ec1b8805300b20f9c17d405986e214640b5829502a9014e00c8131009206cc100840107fe2e8c0f181fd06ae076c017851905ee1cbc16e82f505de30ec1b8805302c6106c1f3869d04fe028c5038b2d167e2cec05f81251905014e0b58a3302c900be28c801906ae10ec61d401f8312289a00cc02f00320b842a484cf0b96014a00cc019005e058400f81571262252c0b68914803f00bc02c81c70032058428c8357000600cc1ef84cf09ae04bc0b38c4306e2263c4f0894b11f6271c06280a90622047c00f40598032055c28c8019005e116409f835b16d20ad422b84cf072e0e040b38169133e25ec4b2893111f62f6402d402f8032058400c8157034206ec200801907c2106c0f4841d07960cec017404f81a231d2018c651065100be07781270ab606b41418302803f01142ee805f0c26196c18283170651006628c81a10032116422b801f038e106c25b401f8032))) (q (q (ReplayFast.packedGroup 6 0x18205bc4fb0ade0c84634869d06be10ec471839d175a03541ac84bf00c2108c68440b38a3208c2055c1f5018a02aa058c5790ba612ac34840af8ace157c04d40ad95fe1f1a052c2b30afa174c06b856d0b52000c62e842d01610116068804480db084c0364013865e004a051c25b00d1027613282be8013002404e408b8012022a048c009017d021e00480a280ff0024043400b8012002a034c009043d019e00481e4805300240144061801201fa026c00901ed012e27580a4808f318434f404382f2289a00dc56701350026004815d00360eec026401b809605740a5809100c10026023815d0012012c0ae804307761dd4025876d08ee05741d984e700361a743ab8d1f0c9e1a1a00dc01b00ce01a407d84ba809b012c2ea80468097011c2e880ac808f012c397804d008e229c399404b95fe1d22021c04d00961d8c2878be680832b640b98aaa802730041ad8b9f03fe16142878ccd079633a4098807f00820ea4057801280830f2c67481311802106c2c2850f199a0d6c5cf81ff00fe010c1e0822117fe0aa42b7804080cb098c03240ad808e01340ae889d0295026e57f87fc80932b640d18aaa808301042008be08087075c09f403f8a7a026a002c0ad159a0014546803f1552060c060403f815a2b340028a8d031e28e40598a6101c2064458b82e5162a319c11c8b0d04f6046c07c85fb026a14a2002c14902b629840028121007d0016002803f85e22c52002c15b14c22aa407180b7163e0a84002833306ae0d64590866d082d001655480bb0bf6194405b8b1f01b204b4024899100fe00fc58c800500860ffc0cf8b1a800b00fc58c812d009202dc58f80d900fe2aa405d86030c720a840ad8a6101c62c8419f8005082e19b415a80c3161900160028c9b15f20814592403f807e0584590843d1645030e13b80c185be2c5a01fc12d009202dc58f80d900fe26440218401132200fc6058342808730d42b680428177056c60f8a60816f056c53081491552038c1788b150242057c0b089fd16460df46108226816706140a28aa8815b02b40bc8a8c815b02b42228b20815b05fc58b813102e62aa43508173155205f451c8447163e0b4c66c40a5842209141a440a18a02126c0878cca8083010438c409f8aee1cbc0108d18813b0adc5b681d08117021c13c400389de000a036c4f500da32e410e4085864210ec5d2408389fe03b203ec85300fa02062c18d1c80fb203c42887f10ace20c466a879880e3159c13886e080db13d42da406584ca1eea017cad902f22a4a00ac02f0029018e2b9828080b70acc288405582da2b52027c1f30c4e0ab2001c00319190116001824e8087000c63e4041800603ba01fc003185d00f6001829e806b13d427987a080670b4433b40318ae213fc23d4015802a033c0bc8a70805f05fc067401f803e062c0bf81931435007e017801f153d00be0b9817d143d009e16480b28033107c045401582e602ea006c09f04f9002e1c7820a800f15b416c400583de08a2001c003003200fa001c00700060c4c22b845908ba002c033804b009a051c002887512921d340de828e800b002c024800d000e051c026804b007a019c22e8027002a0dc405681b9032e001200ac0150016009c0238049000601041bf802f116205d4456402f80160194031806700d20e8200ac0150015009e0058007028e0124489804702ea237a00ac007028e013402d8049001a012c01e8019000600cc48889771386277408c81eb060a11e401885da8017006400183130016333c0e5810100a9002e0018015004e00bc45a837f0032015400581c5074631cc4a0402f88820052005c0150016124c26784c7004e020c01a852f05ee14ca013c01902c60152005c015001611044a4400b800e031c00c8055001603a400a8685009e041c1028b5902c60112005c0c7003201540998015000e000c22b845908ba116c013894912861a14052835b009e0ad419e8379019232040f18205126e24ec49a8043020200a40408163116a0e7c0058c0f054e1e72013c019089a03ca00ac0c70032000c189894700aa00541b880fd035224b4013816d1221009e00c8003025e31cc4e140158032031c02a802f004e058c00a4027803201c44ef40158032031c02a8133002a277422b845d037e006400183130932009a017c01902d5005600c89470332001c001831308ae116434284b7014a0d6c027851919020ad40f18205133604940178293002900be00c8003066a0cf44e189cd074604bc0174015803225dc021898b000600cc34a8b510fce304400a404f800e0a62020c00708ae1164396872b092e1ca201ac00708b2115c036885d01ca218a00cc16702c2055c00c82f7009d006600c809d00060c4c2a48457006a05a40ab80850946078468382e100fa01043c6408585e6027201ac0070a92133c05b85d48033001c04e808508b2115c25b851900060c4c2a0816902ae122401a835b0c1634ac0ff8019073e01060b98308803305540648003008200642f7862901820284061898704a2265a060c003128623a449d812101850296003823e813b055c4a581731261013e16e894b126205c44d6404183020062004c5d30295001e0038009007f056c02a402788ae1f9c1254015931625dc11288dc80130584003c0030626001c01f8041002a0bdc00a803f02c6031c00380030626) (ReplayFast.packedGroup 6 0x540958111181a02ca009cd230a2605040208001007a004c6208223012e055c00a805902260444012802300f601e419881dd1a2e137c11d4013828200f417080bc8003348c00982e1007a007c000801305c2173c01e8c41006e017c601400195fe348c3d184eb0026173c01080b10d462d7c0408d2300020bcc01e802700361fda013cd23106d0086691886c8037325c00d8a2f144a1634515401b98aa061c1dc4013807a004c02e818d004e324469840139a46012416b82d505b60b2401e80210a22001400d8053093e126c28d8061091a31fc03281a700262d5402b406585ae0b5416486a900ca02b4122804f00de1dfa032c6a316be1aa416b82d505920194027806f0f010196122821300ca0afa030c83b057a091410980610fb62ed43e040538576103c33a40498282014c16b82d505b600f43978bc703be01a402f8111029a055c0a98099009202a40db813680bf01ec03c808a80a70b6c04f4049948a02ac225805e807b0be416f85c8806b00cc010886e8067008421b83cd0079004e0198013058e223a019c87b00272bfc4368aff19220b5c397800309d21f4c16a85cf076a004c40e888b01422202001c00315fe215a001c05300fa000c42c87f5193e1a8c5af80b70f41000e02988590066000c05a87f500ea01243e68035196501263fa85670006204405288610f4233945f184310c820f34024403390b2014c433855f0fea098c01987a0816f09341dc407d95fe014c03e80a30fe600ec67c87ca809315b402440b5853a014a058c0af0b6902ae0a88c0302dd02a61ac808a8103222c41f87a70152020440d40a9815e3352041c0af0b6d01d602982630589017e13589f7009d00f65e8886e806f00dc01e805f142100fe27f849b007d01160418044806f00f40bf8193141900ce1268074805b0f34019400b801600da004c009005900ae015802c8007000c016406b80d600b2052c0f10059028e196802c812302440164019803200b2043c0870059027636b802c8137323c016406780ce00b2049c3c70059023606b802c8117146425f40898ba600b2042c5270059020e292802c80ff14240164077878200b2039c3bf005901b62e8802c80d3146425b40618ac6157c3de40598222044c03982fc808715bc042403d8322010a00ec589003900b657f8869058e018401e8275005a1a8c5af8cf900b101861638888807b00f41638889007a336c40c402d80c225443a9887d005a215201ecbdb010221e2016c02d16aa1a74102832109f60d7c21d80b713920e740a1850f08d6154401e402d86be2d5434e82050876040c016406195fe221a02fc17d15010176020830280972bfc437404185ee0b7417a802f808200bc0b28aff1a19011e1a380aa806710dc049814f0851004e1e58012805f011c017401b80361ed43bc879500761e2200dc01b006613ac455809b19ba2132019c7e50037006c111805d0066017c025803b0135017e2bf803300ba13ac28c811719ba026a025c03300ba084412284eb0a3220ac08b82cb02160272019c05d1016017c3558513171e0304019883b0afe012a02fc84b0dc2026a02ec0ad0f860b343e187e30426027432286ad00b9006e17082dd05aa001412287e30f8602b400d8cd480bb02bc4de405b95fe21aa029caff106500c6446884300a61ffc131888f0abe124c3a18747033606743d584f518a2337435586a90d461f5429f8bfd10fe21bc04888890062075c44140539086223c446855f103e33543d5405182d2058444784310ffe210c3d585670dc2098c10984f50d52048c053862d0592014418182a104de06bc0b889f680a310c43d5888f0ffe159c4218263024613d410980a702ce058412082ef00da05c456a826d14bd0076012801d02120332021c18f00850106020817f03162a92027c78f009e2d643c8404f886e1e42018c6610cce2edc27a8213041e16b42b8849b010611540188cc90b1e08bc1238249060e022419c812906ba017a024c1b10c8e18b403b4047832205fc544403f89ce011a016c0bb139100ae0348536804f009c024401184ce074a007cd2d111d002600485d30605000e2e98002801b0d4401f40038006142c07f82d3196e002415982b100fe003429b805b00a2073c11040038022028c06b8cb700121464159857d04ea162c2b680a917f2108c3488b6d014a10b4045800300d2017462c80b50a4a00ac06581bb000a053c0ab808d005a2ca407582ab009e0c040078a650c6e27dc05c8b02805703740a9814c802300440308cb700d615f4427889b0f720b3c2b6802a8023018465b806b056615f4029856d0152108c34880a5085a124c164805d09f202c400885df04c610cc5af87a104d22182058c8450f2e20d4219819481470acc0584061996e01ac3ec8061015a01ac2be877b0ada0294164802a80c301ac3df405d8ba6002402e825f00c101ae2bb85d30e2d0026004843b018500262e9825b04b20bbc00480a3018a1442004c07b018e01ac17a85d304b6002412c82ef018a001c288813b095a0c8c0128112818f174c12d825905de031428881030145004e0098c5e8187096c12c80c3018b108421180608187174c12d82ef0a2201a42a18103012501ae2e9825b01860134259806a8187174c2d440098566174c2be800881830b3416880ac817f0b5425c4045874a011205dc359077a)) (q (ReplayFast.packedGroup 4 0xb416380268003000401c80268003000401c803d00a600ec02440018002139c01c800f0b72002e3518b5f00360124029803503160ee2000c039003600e40298013007200042bd84e7042601242b38c9f014e3354355813d006614fc15982d3003a00440eb8037047a00542b58cc7011e002c0144039858e004e009806e806b014c62a801a8027004c0004031804a01845f18022802f00e400a400180f2000400b8aff00f201bc02c80270062300401b849b169610fc01f401780f2005c03c8001886e000200bc095002e00d2000c00100a101e60008bb2809700040254031800200c2007c001001d01d6000825480df0004437406d80020baa035c001045501a6000874680cb00043cb406180021faa02fc0011071017600087f880b7000442640598002223202bc0011019014e0008842809300043ff403d80021f5201bc001110500ce000881e805b000443d40278002223a012c0010fdd008e000878c804300043db401f80021dea00dc0010f550056000887e802700cc01640018026000404e806d008201ac57f80a30126016c001801510da1f3c41b812710250056219886c80270004036884080030104000803d0a26348c00980d1017e005417082d7170a01640dd40158a26004c05f8d23028200f45ee853d0a9600540ab8158802b) (q (ReplayFast.packedGroup 3 0xc2798433015e16ec3518b5f0012315402482c700b900260008093000613cc21980af0b761a8c5af802500be0b1c01a400580820014164801109e610cc00380af0b761aa43188009002213cc21980af0b761a8c5af86a90cc218c4006805700da048a006c011015e3354018805b00ea018c65582a5022a01c40238ad480130b24057804f00460194010806305820a9402a4007800e106c0254007800215b4020800d00d6001c0cd819d1a2200ac1a88066800f001c05e800100ed001e00680bd00020234020807f00e6026c0b3804d000e002428880450031003604a80010ada01040cd819d0056021c00680668023) (ReplayFast.packedGroup 2 0x12c16380030022014c03480490002003c00d8005002e1b82000c0010022000c044800b01050016000843b00861a74190841d010a330c04840038002001400880410126000c21982df029205840fc4005800200bc16d82c900220104049800309e6001c00282d3001201940118cb3003d002600080410126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18754 : (runProg 6 (evenMask 217) (s18754,get4 s18754 0) p18754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h94 h96 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u48 (R u47 (R u15 Z2405 15) 47) 48)
  have u43 := (R u48 (R u47 (R u15 Z2408 15) 47) 48)
  have u63 := (R u48 (R u47 (R u15 Z2411 15) 47) 48)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18754 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5407 u63 63) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R Z6862 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2225,Z3417⟩,⟨⟨Z175,(R (R Z5830 u45 45) u126 126),Z175,Z175⟩,⟨Z1364,Z7193,Z1364,Z1364⟩,Z2637,Z3809⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z6178,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 Z1652 96),(R Z7538 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u53 Z2810 53),(R (R Z4310 u63 63) u90 90)⟩,⟨⟨(R u15 Z716 15),Z6458,(R u15 Z716 15),(R u15 Z716 15)⟩,Z1954,(R u121 Z3037 121),(R (R (R Z5079 u43 43) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5498 u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z6931 u64 64),Z1129,Z1129⟩,(R u106 Z2282 106),Z3534⟩,⟨⟨(R Z254 u14 14),(R Z5866 u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1394,Z7301,Z1394,Z1394⟩,Z2678,Z3868⟩,⟨⟨(R u4 Z560 4),Z6258,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u106 Z1755 106),(R Z7681 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2881 u64 64),(R (R Z4418 u63 63) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z6532 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u103 Z2007 103),Z3099,(R (R Z5137 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5564 u45 45) u93 93) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R Z7021 u64 64),Z1182,Z1182⟩,(R u48 (R u47 Z2458 47) 48),Z3593⟩,⟨⟨(R u4 Z346 4),Z5998,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1470 u30 30),Z7421,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2718,(R (R Z4158 u45 45) u86 86)⟩,⟨⟨(R u78 Z634 78),Z6322,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1834 4),Z7833,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2932 121),(R (R Z4642 u45 45) u126 126)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z6634,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,(R u103 Z2066 103),Z3246,Z5217⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5697 u63 63),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1239 57),(R Z7117 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2576,Z3703⟩,⟨⟨(R u1 Z389 1),(R Z6098 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R Z7473 u64 64),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,(R u117 Z2752 117),Z4230⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z6386,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,(R u117 Z1903 117),(R u57 Z2948 57),(R Z4707 u63 63)⟩,⟨⟨Z969,(R Z6710 u64 64),Z969,Z969⟩,(R u106 Z2174 106),Z3355,(R Z5309 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5417 u63 63) u90 90) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z6886,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2237 u111 111),Z3424⟩,⟨⟨(R u1 Z193 1),(R (R Z5834 u45 45) u63 63),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1375,(R Z7201 u64 64),Z1375,Z1375⟩,Z2659,Z3828⟩,⟨⟨Z535,Z6202,Z535,Z535⟩,⟨(R u1 Z1674 1),Z7567,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 (R u103 Z2835 103) 117),Z4354⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z6474,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,Z1962,(R u121 Z3041 121),(R (R Z5085 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5505 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z6940,Z1146,Z1146⟩,(R Z2344 u111 111),Z3550⟩,⟨⟨Z281,(R (R Z5871 u63 63) u126 126),Z281,Z281⟩,⟨(R Z1415 u32 32),(R Z7342 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2692,Z3876⟩,⟨⟨(R u4 Z566 4),Z6270,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1789 u43 43),(R Z7722 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2903,Z4492⟩,⟨⟨(R u65 Z851 65),Z6582,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R u103 Z2025 103) u111 111),Z3103,(R (R (R Z5170 u45 45) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5583 u63 63) u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1198,(R Z7036 u64 64),Z1198,Z1198⟩,(R u48 Z2465 48),Z3620⟩,⟨⟨(R u4 Z353 4),Z6014,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,Z7428,Z1553,Z1553⟩,(R u117 Z2739 117),(R Z4179 u86 86)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z6342,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u68 Z1848 68),(R Z7845 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2936 121),(R (R Z4648 u45 45) u63 63)⟩,⟨⟨Z940,(R Z6652 u64 64),Z940,Z940⟩,(R (R (R Z2105 u42 42) u43 43) u45 45),(R Z3261 u111 111),(R (R Z5234 u63 63) u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5792 u43 43) u45 45),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1277 121),(R Z7169 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2598,Z3775⟩,⟨⟨(R u65 Z418 65),Z6110,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1640 96),(R Z7478 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u53 Z2756 53),(R Z4246 u126 126)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z6402,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z2955 57),(R Z4718 u63 63)⟩,⟨⟨(R u4 Z978 4),(R Z6778 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2178 106),Z3373,(R Z5315 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5453 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z6908,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2241 u111 111),Z3495⟩,⟨⟨(R u65 Z208 65),Z5853,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1384,Z7263,Z1384,Z1384⟩,Z2665,Z3835⟩,⟨⟨(R Z544 u79 79),Z6218,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1706,(R Z7629 u64 64),Z1706,Z1706⟩,(R u117 Z2845 117),(R Z4367 u63 63)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z6492 u64 64),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,Z1969,(R Z3074 u64 64),(R (R Z5094 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5523 u43 43) u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R Z6945 u64 64),Z1161,Z1161⟩,Z2348,Z3575⟩,⟨⟨(R u103 Z323 103),Z5962,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1426 96),(R Z7397 u64 64),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2705,Z3915⟩,⟨⟨(R u68 Z581 68),(R Z6290 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R Z7793 u64 64),Z1815,Z1815⟩,Z2907,(R Z4510 u63 63)⟩,⟨⟨Z882,Z6602,Z882,Z882⟩,(R (R u103 Z2029 103) u111 111),(R u121 (R u117 Z3142 117) 121),(R (R Z5186 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5678 u43 43) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1208 u32 32),(R Z7052 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2507,Z3642⟩,⟨⟨(R u68 Z367 68),Z6042,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u15 Z1570 15),Z7438,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2743 117),(R (R Z4187 u63 63) u86 86)⟩,⟨⟨(R u78 Z685 78),Z6351,(R u78 Z685 78),(R u78 Z685 78)⟩,(R u68 Z1857 68),(R u121 Z2940 121),Z4683⟩,⟨⟨Z952,(R Z6670 u64 64),Z952,Z952⟩,(R u121 Z2121 121),(R u96 Z3299 96),(R Z5288 u45 45)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5802 u43 43),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1311 u30 30),Z7179,(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2608,Z3784⟩,⟨⟨(R u65 Z430 65),Z6134,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z7488 u64 64),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u53 Z2760 53),(R Z4266 u90 90)⟩,⟨⟨(R u15 Z708 15),Z6422,(R u15 Z708 15),(R u15 Z708 15)⟩,Z1924,(R u57 Z3001 57),(R Z4726 u63 63)⟩,⟨⟨(R u4 Z986 4),Z6784,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2184 106),Z3380,(R (R Z5354 u43 43) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5484 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z6916 u64 64),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u106 Z2270 106),Z3505⟩,⟨⟨Z225,(R Z5861 u63 63),Z225,Z225⟩,⟨Z1389,(R Z7289 u64 64),Z1389,Z1389⟩,Z2669,Z3859⟩,⟨⟨(R u4 Z551 4),Z6234,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1738 u42 42),(R Z7666 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2859,(R Z4402 u93 93)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6514,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z1973,Z3095,(R (R Z5129 u43 43) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5558 u43 43) u63 63) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,(R Z6981 u64 64),Z1172,Z1172⟩,(R u78 Z2383 78),Z3586⟩,⟨⟨(R u4 Z339 4),Z5978,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1438 96),Z7409,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2714,(R (R Z4127 u86 86) u90 90)⟩,⟨⟨(R u68 Z592 68),Z6302,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),(R Z7814 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2911,(R (R Z4618 u43 43) u63 63)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6622,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R Z2053 u39 39),(R (R Z3182 u30 30) u64 64),(R (R (R Z5192 u63 63) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5686 u45 45) u63 63),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1226 96),Z7073,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3649⟩,⟨⟨(R u68 Z378 68),Z6078,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1597,(R Z7460 u64 64),Z1597,Z1597⟩,(R u117 Z2748 117),(R Z4198 u93 93)⟩,⟨⟨(R u78 Z689 78),Z6370,(R u78 Z689 78),(R u78 Z689 78)⟩,(R u68 Z1863 68),(R u121 Z2944 121),Z4694⟩,⟨⟨Z964,(R Z6686 u64 64),Z964,Z964⟩,(R u121 Z2128 121),Z3341,(R Z5302 u63 63)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5813 u43 43) u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1347,Z7188,Z1347,Z1347⟩,Z2623,Z3799⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6162,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z7511 u64 64),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,(R u117 Z2782 117),(R Z4294 u90 90)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z6442,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,Z1935,(R u121 Z3027 121),(R Z5070 u86 86)⟩,⟨⟨(R u68 Z999 68),Z6798,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 Z2188 106),Z3388,(R (R (R Z5389 u43 43) u63 63) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5411 u63 63) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z6873 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2230,Z3418⟩,⟨⟨(R u1 Z176 1),(R (R Z5831 u45 45) u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1370,Z7196,Z1370,Z1370⟩,Z2639,Z3823⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z6182,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1657 96),(R Z7556 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u53 Z2819 53),(R Z4314 u93 93)⟩,⟨⟨(R u15 Z717 15),Z6462,(R u15 Z717 15),(R u15 Z717 15)⟩,Z1957,(R u121 Z3038 121),(R (R (R Z5080 u45 45) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6934,Z1134,Z1134⟩,(R u106 Z2284 106),Z3540⟩,⟨⟨(R u78 Z263 78),(R Z5867 u63 63),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1396,Z7305,Z1396,Z1396⟩,Z2679,Z3873⟩,⟨⟨(R u4 Z561 4),Z6260,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R Z7684 u64 64),Z1761,Z1761⟩,Z2891,(R Z4482 u45 45)⟩,⟨⟨(R u65 Z843 65),Z6570,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u103 Z2010 103),Z3100,(R (R (R Z5157 u43 43) u45 45) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5565 u45 45) u63 63) u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1185,(R Z7026 u64 64),Z1185,Z1185⟩,(R u48 (R u47 Z2459 47) 48),Z3594⟩,⟨⟨(R u4 Z347 4),Z6002,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1471 u30 30),(R Z7422 u64 64),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2736 53),(R Z4166 u86 86)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6326,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u4 Z1836 4),(R Z7836 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2933 121),(R (R Z4645 u45 45) u63 63)⟩,⟨⟨Z917,Z6638,Z917,Z917⟩,Z2072,(R Z3258 u111 111),Z5219⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5698,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z7144 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2581,Z3726⟩,⟨⟨(R u1 Z392 1),(R Z6100 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1637 96),Z7474,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2753,Z4234⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z6394,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,(R u117 Z1905 117),(R u57 Z2950 57),(R Z4708 u63 63)⟩,⟨⟨Z970,Z6733,Z970,Z970⟩,(R u106 Z2175 106),Z3357,(R Z5310 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5428 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z6900 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2238 u111 111),Z3430⟩,⟨⟨(R u65 Z202 65),(R (R Z5835 u45 45) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1377,Z7220,Z1377,Z1377⟩,Z2660,Z3829⟩,⟨⟨(R Z540 u79 79),Z6206,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),Z7576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2836 117),(R Z4362 u126 126)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z6478,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,Z1963,Z3052,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩⟩,⟨⟨⟨Z35,(R Z5506 u126 126),Z35,Z35⟩,⟨Z1151,Z6941,Z1151,Z1151⟩,(R Z2345 u111 111),Z3563⟩,⟨⟨(R Z304 u39 39),(R (R Z5872 u63 63) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1417 u32 32),(R Z7369 u64 64),(R Z1417 u32 32),(R Z1417 u32 32)⟩,Z2697,Z3877⟩,⟨⟨(R u68 Z574 68),Z6274,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1790 u39 39) u43 43),(R Z7729 u64 64),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,Z2904,Z4496⟩,⟨⟨(R u65 Z854 65),Z6594,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u103 Z2026 103),Z3104,(R (R (R Z5171 u45 45) u63 63) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5584 u93 93) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1203 u32 32),Z7038,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u48 Z2467 48),Z3633⟩,⟨⟨(R u68 Z361 68),Z6022,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1564,Z7432,Z1564,Z1564⟩,(R u117 Z2740 117),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u78 Z682 78),(R Z6346 u64 64),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u68 Z1851 68),(R Z7851 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2937 121),Z4674⟩,⟨⟨Z941,Z6654,Z941,Z941⟩,(R u121 (R u106 Z2112 106) 121),(R Z3263 u111 111),(R Z5250 u45 45)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5793 u43 43) u45 45),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7172 u64 64),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2602,Z3778⟩,⟨⟨(R u65 Z424 65),Z6118,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1641 96),Z7479,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u53 Z2757 53),(R Z4250 u63 63)⟩,⟨⟨(R u78 Z700 78),Z6406,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u117 (R u103 Z1913 103) 117),(R u121 Z2974 121),(R Z4719 u63 63)⟩,⟨⟨(R u4 Z980 4),Z6779,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2180 106),Z3375,(R (R Z5326 u63 63) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5473 u43 43) u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z6911,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2242,Z3498⟩,⟨⟨(R u65 Z212 65),Z5854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1386,(R Z7264 u64 64),Z1386,Z1386⟩,Z2666,Z3837⟩,⟨⟨(R Z545 u79 79),Z6226,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1712,Z7641,Z1712,Z1712⟩,(R u117 (R u103 Z2846 103) 117),(R Z4368 u63 63)⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z6498,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,Z1970,(R Z3075 u64 64),(R (R Z5101 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5524 u45 45) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,(R Z6958 u64 64),Z1163,Z1163⟩,(R u48 Z2362 48),Z3577⟩,⟨⟨(R Z328 u79 79),Z5966,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1427 96),Z7399,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2709,Z3963⟩,⟨⟨(R u68 Z587 68),(R Z6292 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,(R Z7796 u64 64),Z1818,Z1818⟩,Z2908,(R (R Z4592 u43 43) u45 45)⟩,⟨⟨Z885,Z6606,Z885,Z885⟩,Z2030,(R u121 (R u117 Z3148 117) 121),(R (R Z5189 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5679 u43 43) u63 63),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1213 96),(R Z7067 u64 64),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3644⟩,⟨⟨(R u68 Z372 68),Z6054,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1584 96),Z7442,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u117 Z2744 117),(R Z4190 u90 90)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z6354,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,(R u68 Z1859 68),(R u121 Z2941 121),(R Z4686 u126 126)⟩,⟨⟨Z954,(R Z6672 u64 64),Z954,Z954⟩,(R u121 Z2123 121),(R u96 Z3308 96),(R (R Z5290 u45 45) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5806 u43 43) u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1313 u30 30),Z7182,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2610,Z3786⟩,⟨⟨(R u65 Z431 65),Z6138,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z7500 u64 64),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,(R u53 Z2761 53),(R (R Z4278 u43 43) u90 90)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z6426,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,Z1929,(R u57 Z3003 57),(R (R Z4730 u63 63) u126 126)⟩,⟨⟨(R u4 Z987 4),Z6787,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2185 106),Z3382,(R (R Z5355 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5485 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z6917,Z1088,Z1088⟩,(R u106 Z2271 106),Z3527⟩,⟨⟨(R Z249 u14 14),(R (R Z5862 u63 63) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1390,(R Z7292 u64 64),Z1390,Z1390⟩,Z2671,Z3860⟩,⟨⟨(R u4 Z554 4),Z6238,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u106 Z1743 106),(R Z7672 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2872,(R Z4406 u93 93)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6518,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,Z1974,Z3096,(R (R Z5130 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5561 u45 45) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,(R Z6991 u64 64),Z1177,Z1177⟩,(R u106 (R u78 Z2392 78) 106),Z3587⟩,⟨⟨(R u4 Z340 4),Z5982,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1439 96),(R Z7410 u64 64),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2715,(R Z4130 u86 86)⟩,⟨⟨Z595,Z6306,Z595,Z595⟩,⟨(R u4 Z1828 4),(R Z7817 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2929 57),(R Z4626 u45 45)⟩,⟨⟨(R Z913 u86 86),(R Z6626 u64 64),(R Z913 u86 86),(R Z913 u86 86)⟩,(R u103 Z2059 103),(R Z3183 u30 30),(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5693,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1228 96),Z7076,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3651⟩,⟨⟨(R u68 Z379 68),Z6082,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z7462,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R u117 Z2749 117),(R Z4218 u43 43)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z6374,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,(R u68 Z1864 68),(R u121 Z2945 121),(R Z4702 u126 126)⟩,⟨⟨Z966,(R Z6688 u64 64),Z966,Z966⟩,(R u106 Z2164 106),Z3351,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5816 u43 43) u63 63) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1349,Z7189,Z1349,Z1349⟩,Z2634,Z3800⟩,⟨⟨(R Z464 u42 42),(R Z6166 u64 64),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1649 96),Z7513,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2785 117),(R Z4302 u90 90)⟩,⟨⟨(R u15 Z713 15),(R Z6446 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,Z1937,(R u121 Z3028 121),(R (R Z5072 u63 63) u86 86)⟩,⟨⟨(R u68 Z1002 68),Z6823,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2219,Z3412,(R (R Z5392 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5414 u63 63) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R Z6880 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2235,Z3420⟩,⟨⟨(R u1 Z180 1),(R Z5832 u45 45),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1372,Z7198,Z1372,Z1372⟩,Z2649,Z3826⟩,⟨⟨(R Z517 u43 43),Z6186,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1663 1),(R Z7563 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2833 117),(R Z4338 u45 45)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z6466,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,Z1959,(R u121 Z3039 121),(R (R Z5082 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5502 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,Z6935,Z1135,Z1135⟩,(R Z2293 u112 112),Z3546⟩,⟨⟨(R u78 Z269 78),(R (R Z5868 u63 63) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1398,(R Z7306 u64 64),Z1398,Z1398⟩,Z2683,Z3874⟩,⟨⟨(R u4 Z563 4),Z6262,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,(R Z7687 u64 64),Z1765,Z1765⟩,Z2897,(R Z4484 u45 45)⟩,⟨⟨(R u65 Z845 65),Z6574,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u103 Z2013 103),Z3101,(R (R Z5166 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5576 u63 63) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R Z7030 u64 64),Z1186,Z1186⟩,(R u48 (R u47 Z2461 47) 48),Z3596⟩,⟨⟨(R u4 Z351 4),Z6006,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1472 u30 30),Z7423,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u117 Z2737 117),(R Z4175 u86 86)⟩,⟨⟨(R u78 Z679 78),Z6330,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1837 4),(R Z7839 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2934 121),(R (R Z4646 u45 45) u63 63)⟩,⟨⟨Z935,Z6646,Z935,Z935⟩,(R Z2082 u112 112),Z3259,(R Z5221 u63 63)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5699,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),(R Z7157 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2582,Z3729⟩,⟨⟨(R u1 Z405 1),Z6102,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1638 96),Z7475,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u53 Z2754 53),Z4238⟩,⟨⟨(R u78 Z696 78),(R Z6398 u64 64),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u117 Z1907 117),(R u57 Z2951 57),(R Z4714 u126 126)⟩,⟨⟨(R u4 Z973 4),Z6734,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u106 Z2176 106),Z3359,(R Z5311 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5430 u63 63) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,Z6902,Z1018,Z1018⟩,Z2239,Z3489⟩,⟨⟨(R u65 Z206 65),(R (R Z5836 u45 45) u63 63),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1379,(R Z7237 u64 64),Z1379,Z1379⟩,Z2661,Z3830⟩,⟨⟨(R Z541 u79 79),Z6210,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1692 65),(R Z7577 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2843 117),(R Z4365 u63 63)⟩,⟨⟨(R u15 Z722 15),Z6486,(R u15 Z722 15),(R u15 Z722 15)⟩,Z1966,Z3072,(R (R (R Z5087 u63 63) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5507 u63 63),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,Z6942,Z1155,Z1155⟩,Z2346,Z3566⟩,⟨⟨Z310,Z5954,Z310,Z310⟩,⟨(R Z1419 u32 32),(R Z7387 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2703,Z3879⟩,⟨⟨(R u68 Z577 68),Z6278,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u103 Z1802 103),(R Z7732 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2905,Z4504⟩,⟨⟨Z859,(R Z6598 u64 64),Z859,Z859⟩,(R (R u103 Z2027 103) u111 111),(R u57 (R u53 Z3110 53) 57),(R (R Z5182 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5585 u63 63) u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1205,Z7042,Z1205,Z1205⟩,(R u48 Z2469 48),Z3635⟩,⟨⟨(R u68 Z365 68),(R Z6026 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u15 Z1565 15),(R Z7433 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2741 117),(R (R Z4185 u63 63) u86 86)⟩,⟨⟨(R u78 Z683 78),(R Z6348 u64 64),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u68 Z1853 68),(R u121 Z2938 121),Z4676⟩,⟨⟨Z942,Z6658,Z942,Z942⟩,(R u121 (R u106 Z2115 106) 121),Z3295,(R Z5257 u63 63)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5794 u43 43) u45 45) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1302,Z7173,Z1302,Z1302⟩,Z2605,Z3780⟩,⟨⟨(R u65 Z427 65),Z6122,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1642 96),(R Z7482 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u53 Z2758 53),(R Z4254 u90 90)⟩,⟨⟨(R u15 Z706 15),Z6414,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u117 Z1914 117),(R u121 (R u106 Z2975 106) 121),(R Z4720 u63 63)⟩,⟨⟨(R u4 Z982 4),Z6781,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u106 Z2182 106),Z3376,(R (R Z5328 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5478 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z6913,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u48 Z2259 48),Z3500⟩,⟨⟨(R u65 Z213 65),(R Z5856 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1387,(R Z7282 u64 64),Z1387,Z1387⟩,Z2667,Z3854⟩,⟨⟨Z546,(R Z6230 u64 64),Z546,Z546⟩,⟨(R Z1734 u42 42),(R Z7642 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2847 117),(R (R Z4390 u45 45) u93 93)⟩,⟨⟨Z758,Z6502,Z758,Z758⟩,Z1971,Z3088,(R (R Z5112 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5531 u63 63) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1167,(R Z6970 u64 64),Z1167,Z1167⟩,(R u106 Z2379 106),Z3583⟩,⟨⟨Z334,Z5970,Z334,Z334⟩,⟨Z1429,Z7404,Z1429,Z1429⟩,Z2710,(R Z4122 u86 86)⟩,⟨⟨(R u68 Z589 68),Z6294,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1822 4),(R Z7802 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2909,(R Z4606 u43 43)⟩,⟨⟨Z890,Z6610,Z890,Z890⟩,(R u48 Z2044 48),(R (R Z3180 u30 30) u64 64),(R (R Z5190 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5683 u45 45),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1216 96),Z7070,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3645⟩,⟨⟨(R u68 Z373 68),Z6070,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1586 96),(R Z7443 u64 64),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u117 Z2745 117),Z4194⟩,⟨⟨(R u78 Z687 78),Z6358,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u68 Z1860 68),(R u121 Z2942 121),(R Z4690 u63 63)⟩,⟨⟨Z958,Z6674,Z958,Z958⟩,(R u121 Z2125 121),(R (R Z3311 u112 112) u126 126),(R (R Z5291 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5810 u43 43) u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1341,Z7186,Z1341,Z1341⟩,Z2611,Z3789⟩,⟨⟨Z436,Z6142,Z436,Z436⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7501,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u53 Z2762 53),(R Z4290 u90 90)⟩,⟨⟨(R u15 Z710 15),Z6430,(R u15 Z710 15),(R u15 Z710 15)⟩,Z1931,(R u57 Z3014 57),(R (R Z4732 u63 63) u126 126)⟩,⟨⟨(R u4 Z989 4),Z6791,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 Z2186 106),Z3384,(R (R Z5362 u63 63) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5486 u45 45) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z6920,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u106 Z2272 106),Z3530⟩,⟨⟨(R Z250 u14 14),Z5863,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1391,Z7295,Z1391,Z1391⟩,Z2672,Z3861⟩,⟨⟨(R u4 Z555 4),Z6246,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1744,Z7674,Z1744,Z1744⟩,Z2878,(R Z4410 u93 93)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6526,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,Z1975,Z3097,(R Z5135 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5562 u45 45) u93 93),Z88,Z88⟩,⟨Z1178,(R Z7008 u64 64),Z1178,Z1178⟩,(R u48 (R u47 Z2455 47) 48),Z3589⟩,⟨⟨(R u4 Z341 4),Z5986,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1444 u90 90),Z7411,(R Z1444 u90 90),(R Z1444 u90 90)⟩,Z2716,(R (R Z4134 u86 86) u93 93)⟩,⟨⟨Z599,Z6314,Z599,Z599⟩,⟨(R u4 Z1831 4),(R Z7829 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2930 121),(R Z4630 u45 45)⟩,⟨⟨(R Z914 u90 90),(R Z6628 u64 64),(R Z914 u90 90),(R Z914 u90 90)⟩,(R u103 Z2060 103),Z3242,(R (R Z5206 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5694,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1231 u86 86),Z7080,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R u121 (R u117 Z2551 117) 121),Z3670⟩,⟨⟨Z384,Z6086,Z384,Z384⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7466,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u117 Z2750 117),(R Z4220 u43 43)⟩,⟨⟨(R u78 Z691 78),Z6378,(R u78 Z691 78),(R u78 Z691 78)⟩,(R (R Z1893 u39 39) u45 45),Z2946,(R Z4705 u63 63)⟩,⟨⟨Z967,Z6694,Z967,Z967⟩,(R u106 Z2166 106),Z3352,(R Z5306 u63 63)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5824 u45 45),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1358,Z7190,Z1358,Z1358⟩,Z2635,Z3801⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z6168 u64 64),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1650 96),Z7520,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2805 u86 86) u126 126),(R Z4303 u90 90)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z6448 u64 64),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,Z1939,(R u121 Z3029 121),(R (R Z5073 u86 86) u90 90)⟩,⟨⟨(R u68 Z1004 68),(R Z6828 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2223,Z3413,(R (R Z5394 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5416 u63 63) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z6883 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2236 u111 111),Z3422⟩,⟨⟨(R u1 Z186 1),(R (R Z5833 u45 45) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1373,Z7200,Z1373,Z1373⟩,Z2658,Z3827⟩,⟨⟨Z529,Z6190,Z529,Z529⟩,⟨(R u1 Z1672 1),(R Z7566 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2834 117),Z4346⟩,⟨⟨(R u15 Z719 15),Z6470,(R u15 Z719 15),(R u15 Z719 15)⟩,Z1961,(R u121 Z3040 121),(R (R Z5083 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,Z6937,Z1137,Z1137⟩,(R Z2342 u111 111),Z3547⟩,⟨⟨(R Z277 u86 86),(R Z5870 u63 63),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1410,(R Z7319 u64 64),Z1410,Z1410⟩,Z2690,Z3875⟩,⟨⟨(R u4 Z564 4),Z6266,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z7704 u64 64),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,Z2902,Z4491⟩,⟨⟨(R u65 Z849 65),Z6578,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R u103 Z2024 103) u111 111),Z3102,(R (R Z5169 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5581 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1195,(R Z7033 u64 64),Z1195,Z1195⟩,(R u48 (R u47 Z2463 47) 48),Z3613⟩,⟨⟨(R u4 Z352 4),Z6010,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1473,Z7425,Z1473,Z1473⟩,(R u117 Z2738 117),(R Z4178 u86 86)⟩,⟨⟨(R u78 Z680 78),Z6334,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1838 4),(R Z7842 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2935 121),(R (R Z4647 u45 45) u63 63)⟩,⟨⟨Z938,(R Z6650 u64 64),Z938,Z938⟩,Z2083,(R Z3260 u111 111),(R (R Z5227 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5706 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1276 121),(R Z7162 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2585,Z3756⟩,⟨⟨(R u65 Z415 65),Z6106,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1639 96),Z7477,(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u53 Z2755 53),Z4242⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z6400 u64 64),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,(R u117 (R u103 Z1909 103) 117),(R u57 Z2953 57),(R Z4717 u63 63)⟩,⟨⟨(R u4 Z976 4),(R Z6763 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2177 106),Z3372,(R (R Z5312 u63 63) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5445 u43 43),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z6906,Z1023,Z1023⟩,(R Z2240 u111 111),Z3493⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5837 u45 45) u63 63) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1381,(R Z7247 u64 64),Z1381,Z1381⟩,Z2663,Z3833⟩,⟨⟨Z543,Z6214,Z543,Z543⟩,⟨(R u65 Z1700 65),Z7586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u103 Z2844 103) 117),(R Z4366 u63 63)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z6490 u64 64),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,Z1968,(R Z3073 u64 64),(R (R Z5093 u43 43) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5508 u63 63) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,Z6944,Z1160,Z1160⟩,(R Z2347 u111 111),Z3568⟩,⟨⟨(R u103 Z317 103),Z5958,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1420 u32 32),(R Z7394 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2704,Z3881⟩,⟨⟨(R u68 Z580 68),Z6286,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u103 Z1808 103),(R Z7786 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2906,(R Z4506 u126 126)⟩,⟨⟨Z864,(R Z6600 u64 64),Z864,Z864⟩,(R (R u103 Z2028 103) u111 111),(R u57 (R u53 Z3123 53) 57),(R (R Z5185 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5586 u63 63) u93 93) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1207 u32 32),Z7049,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u48 Z2472 48),Z3641⟩,⟨⟨(R u68 Z366 68),(R Z6028 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1567 15),Z7437,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2742 117),(R (R Z4186 u63 63) u86 86)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z6350,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,(R u68 Z1854 68),(R u121 Z2939 121),Z4682⟩,⟨⟨Z948,Z6666,Z948,Z948⟩,(R u121 (R u106 Z2117 106) 121),(R u96 Z3297 96),(R (R Z5277 u43 43) u45 45)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5795 u43 43) u45 45) u63 63),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1310 u30 30),Z7176,(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2607,Z3783⟩,⟨⟨(R u65 Z428 65),Z6126,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z7485 u64 64),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u53 Z2759 53),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u15 Z707 15),Z6418,(R u15 Z707 15),(R u15 Z707 15)⟩,(R u117 Z1917 117),(R u121 (R u106 Z2980 106) 121),(R Z4722 u126 126)⟩,⟨⟨(R u4 Z984 4),Z6782,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u106 Z2183 106),Z3378,(R (R (R Z5339 u63 63) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5480 u43 43) u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z6915,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R Z2266 u42 42) u43 43),Z3501⟩,⟨⟨(R u65 Z214 65),(R Z5859 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1388,(R Z7286 u64 64),Z1388,Z1388⟩,Z2668,Z3858⟩,⟨⟨(R u4 Z548 4),(R Z6232 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1735,(R Z7659 u64 64),Z1735,Z1735⟩,(R u117 (R u103 Z2848 103) 117),(R Z4398 u93 93)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6510,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z1972,Z3094,(R (R (R Z5114 u63 63) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5551 u43 43) u45 45) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1169,Z6976,Z1169,Z1169⟩,(R u106 (R u78 Z2381 78) 106),Z3585⟩,⟨⟨(R u4 Z335 4),Z5974,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1430,Z7405,Z1430,Z1430⟩,Z2713,(R (R Z4126 u86 86) u90 90)⟩,⟨⟨(R u68 Z590 68),Z6298,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1825 4),(R Z7807 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2910,(R (R Z4614 u43 43) u126 126)⟩,⟨⟨Z894,Z6614,Z894,Z894⟩,(R u48 Z2047 48),(R (R Z3181 u30 30) u64 64),(R (R Z5191 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5685 u45 45) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1217 96),Z7071,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3647⟩,⟨⟨(R u68 Z377 68),Z6074,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1588 96),Z7459,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u117 Z2747 117),Z4196⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z6366,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,(R u68 Z1862 68),(R u121 Z2943 121),(R Z4692 u63 63)⟩,⟨⟨Z961,Z6682,Z961,Z961⟩,(R u121 Z2126 121),Z3331,(R Z5301 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5811 u43 43),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1346,(R Z7187 u64 64),Z1346,Z1346⟩,Z2613,Z3797⟩,⟨⟨Z440,Z6154,Z440,Z440⟩,⟨(R u96 (R u94 Z1647 94) 96),Z7510,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,(R u117 Z2780 117),(R Z4291 u90 90)⟩,⟨⟨(R u15 Z711 15),Z6434,(R u15 Z711 15),(R u15 Z711 15)⟩,Z1933,(R u121 Z3026 121),(R Z5068 u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z6792 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u106 Z2187 106),Z3385,(R (R (R Z5382 u43 43) u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5487 u45 45) u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),Z6923,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2278,Z3531⟩,⟨⟨(R Z253 u14 14),(R Z5865 u63 63),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1392,Z7298,Z1392,Z1392⟩,Z2677,Z3866⟩,⟨⟨(R u4 Z557 4),Z6250,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u106 Z1746 106),(R Z7677 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2880 u64 64),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u1 Z814 1),(R Z6530 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1976,Z3098,(R (R Z5136 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5563 u45 45) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R Z7015 u64 64),Z1179,Z1179⟩,(R u48 (R u47 Z2456 47) 48),Z3591⟩,⟨⟨(R u4 Z345 4),Z5994,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1469 u30 30),Z7412,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2717,(R (R Z4154 u43 43) u86 86)⟩,⟨⟨(R u78 Z632 78),Z6318,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u4 Z1833 4),(R Z7832 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2931 121),(R Z4638 u45 45)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6630,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u103 Z2062 103),Z3244,(R (R Z5207 u63 63) u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5695,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z7081 u64 64),Z1235,Z1235⟩,Z2560,Z3691⟩,⟨⟨Z387,Z6094,Z387,Z387⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z7467 u64 64),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u117 Z2751 117),(R Z4222 u45 45)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z6382,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 Z2947 57),(R Z4706 u63 63)⟩,⟨⟨Z968,(R Z6698 u64 64),Z968,Z968⟩,(R u106 Z2173 106),Z3353,Z5307⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5827 u45 45) u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1363,Z7191,Z1363,Z1363⟩,Z2636,Z3806⟩,⟨⟨(R u106 Z470 106),Z6174,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1651 96),(R Z7521 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u53 Z2807 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z6450,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,Z1942,(R u121 Z3036 121),(R (R (R Z5074 u86 86) u90 90) u93 93)⟩,⟨⟨(R u68 Z1006 68),(R Z6855 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2224,Z3415,(R (R (R Z5396 u45 45) u63 63) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18754 ok18754)
