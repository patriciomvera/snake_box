import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s13994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153049058022850582) (lf 90117) (lf 90117)) (lf 1071952929991475342) (lf 62129454243913) (lf 139654083960944)) (node (node (lf 9887652990688889487364) (lf 140749837140024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12685058221) (lf 62129454063665) (lf 138553766936676)) (node (lf 2214797333) (lf 51132727140421) (lf 1007707) (lf 1022425977802244128)) (node (lf 125905692565667) (lf 16510402710) (lf 3211601) (lf 1153002877996924942))) (node (node (node (lf 565253) (lf 6936768493214165762080) (lf 565253) (lf 565253)) (lf 12550824099) (lf 8855486620552901755048) (lf 1523886)) (node (node (lf 1140973581) (lf 140751447752784) (lf 1140973581) (lf 1140973581)) (lf 13356277955) (lf 974899) (lf 9298140910026889052236)) (node (lf 10805797013) (lf 52232238784527) (lf 1153061709118619870) (lf 1044959919931719728)) (node (lf 3825541159) (lf 14967070927) (lf 3408241) (lf 1153012773601722382))) (node (node (node (lf 335879) (lf 1153018272636338212) (lf 335879) (lf 335879)) (lf 6936804533563976614036) (lf 2056395) (lf 138550545711156)) (node (lf 14026940557) (lf 13893181639) (lf 8389566517) (lf 140754333827084)) (node (lf 2214813711) (lf 62127843434573) (lf 3260681) (lf 140754334285892)) (node (lf 15637881001) (lf 827491) (lf 3539325) (lf 1153043559927758862))) (node (node (node (lf 1646761) (lf 1153043562209460272) (lf 1646761) (lf 1646761)) (lf 103916399648939) (lf 15906676941) (lf 13691732044)) (node (lf 1243022086067363844) (lf 14027399365) (lf 2040055) (lf 1022405086409916438)) (node (lf 6375530511) (lf 16174948553) (lf 3277079) (lf 6789068428839538032652)) (node (lf 97318390243469) (lf 1892455) (lf 13691314252) (lf 6789122477532624715798)))) (node (node (node (node (lf 1138821) (lf 6789194537325686030362) (lf 1138821) (lf 1138821)) (lf 132503030849709) (lf 132506789404901) (lf 918829993038544940)) (node (node (lf 9887797121270329483268) (lf 1153030368875036732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 499769) (lf 141303419363505) (lf 17047535718)) (node (lf 5972959257) (lf 114912724082829) (lf 2056379) (lf 1044959918857977888)) (node (lf 8412490009117514285188) (lf 1549304248486395928) (lf 3227993) (lf 8191029986742780477454))) (node (node (node (lf 1613957) (lf 6936804522011184791584) (lf 1613957) (lf 1613957)) (lf 33538930286629) (lf 909355) (lf 17047175342)) (node (lf 2214731789) (lf 11953832472922519257092) (lf 2007267) (lf 9298276031209849946212)) (node (lf 12684845205) (lf 131405666967751) (lf 17249067257) (lf 124806918504504)) (node (lf 3825606697) (lf 14967070927) (lf 3252619) (lf 7305739393590442262542))) (node (node (node (lf 598057) (lf 1153018272770555942) (lf 598057) (lf 598057)) (lf 9002857884217955877012) (lf 7584194661) (lf 1116994974249844788)) (node (lf 1204243) (lf 4899528773) (lf 2040053) (lf 1022407284896333838)) (node (lf 270359) (lf 12396716465226540220432) (lf 3195149) (lf 124808529117264)) (node (lf 12550758563) (lf 1859779) (lf 102266125213740) (lf 1153018271562596372))) (node (node (node (lf 1812045835) (lf 8191201146618365050936) (lf 1812045835) (lf 1812045835)) (lf 1126003273486385306) (lf 15906480301) (lf 16912957564)) (node (lf 12147925139) (lf 6107537483) (lf 2039929) (lf 1022405086678351898)) (node (lf 1319065) (lf 16443285653) (lf 3309863) (lf 7674566187574735667212)) (node (lf 8707655931444491223180) (lf 131407277777063) (lf 125356808904804) (lf 1153018271696814102)))) (node (node (node (node (lf 1204363) (lf 828747000005984282) (lf 1204363) (lf 1204363)) (lf 1080961229026328744) (lf 132506789404841) (lf 837768498280562732)) (node (node (lf 7527046280383705464964) (lf 1153043563014766652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 466977) (lf 141303419314385) (lf 138555109113976)) (node (lf 10805780629) (lf 936861435992506508) (lf 114852565098911132447113276) (lf 1022420480512458788)) (node (lf 1368103) (lf 137453853434010) (lf 3342685) (lf 8191048001141289992206))) (node (node (node (lf 319495) (lf 8191183119025716002848) (lf 319495) (lf 319495)) (lf 93091568025198314593337380) (lf 1941707) (lf 1080983769014206554)) (node (lf 5436088337) (lf 125907840311491) (lf 2023603) (lf 1144050660229972070)) (node (lf 12684894349) (lf 122609439662223) (lf 17249050865) (lf 140754334187576)) (node (lf 11879653543) (lf 14966988961) (lf 3449251) (lf 8191183109130111352846))) (node (node (node (lf 1384583) (lf 8191183127821809025072) (lf 1384583) (lf 1384583)) (lf 8120639541) (lf 7315693613) (lf 8486529193584326639668)) (node (lf 10134659219) (lf 5436416069) (lf 16980549813) (lf 124804099932174)) (node (lf 778273) (lf 132505178595533) (lf 3162383) (lf 17181728856)) (node (lf 26941055082509) (lf 107598678076773038304280644) (lf 139649520558124) (lf 1153030366190682132))) (node (node (node (lf 13624254603) (lf 1153029269094957112) (lf 13624254603) (lf 13624254603)) (lf 4094074925) (lf 16175194319) (lf 131955220676686)) (node (lf 1482901) (lf 13758980235) (lf 1153058410315284712) (lf 1022431474957811738)) (node (lf 12013838499) (lf 16376168596) (lf 3473717) (lf 7231952416195958210572)) (node (lf 97318524477583) (lf 9076870068535266394278) (lf 139651668041804) (lf 8191183113528157863958)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153043560733065242) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466419) (lf 136905372803273) (lf 1135009372222488620)) (node (node (lf 927820697673220230) (lf 1153035867104346182) (lf 927820697673220230) (lf 927820697673220230)) (lf 4094042145) (lf 9445818464107210014896) (lf 1135032462906196068)) (node (lf 12550627475) (lf 1062963875027648652) (lf 1139548161054703804) (lf 1044959919126413348)) (node (lf 1035920284480454790) (lf 191323345494106) (lf 3457381) (lf 7674566188674247294990))) (node (node (node (lf 1368199) (lf 1153030366995988512) (lf 1368199) (lf 1368199)) (lf 103916265447589) (lf 1958091) (lf 113261777895476)) (node (lf 11879456911) (lf 15369609413) (lf 1126035163149254834) (lf 1022418279878557708)) (node (lf 103364831690892) (lf 8781587041621250719886) (lf 3547567) (lf 124807186972732)) (node (lf 12416524453) (lf 14899871904) (lf 3391869) (lf 1153030365788028942))) (node (node (node (lf 1384593) (lf 1153030368069730352) (lf 1384593) (lf 1384593)) (lf 136351858458776) (lf 16980517101) (lf 9150620987438333214772)) (node (lf 12013756563) (lf 7047159881) (lf 2023543) (lf 1022405086275698708)) (node (lf 221199) (lf 14027432137) (lf 3277077) (lf 5903597691702104670220)) (node (lf 97318390292645) (lf 128108474179749) (lf 102266662084660) (lf 6789095455934860443670))) (node (node (node (lf 11476885643) (lf 101161244491832) (lf 11476885643) (lf 11476885643)) (lf 103916399665325) (lf 17114718415) (lf 17047437402)) (node (lf 1677910037) (lf 14698504387) (lf 1153058410315186360) (lf 1022408385615937568)) (node (lf 55528894341157) (lf 16577519767) (lf 3227973) (lf 1153024868095590412)) (node (lf 1071953480082866342) (lf 1908841) (lf 139652607565914) (lf 1153035863883120662))))) (node (node (node (node (node (lf 155655) (lf 6789122479731647971354) (lf 155655) (lf 155655)) (lf 1450033) (lf 66528037642341) (lf 139654620831864)) (node (node (lf 9887797105876965343236) (lf 1153043562746331192) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 16980091061) (lf 13577312605488510992464) (lf 17047519332)) (node (lf 3825410069) (lf 44535388872717) (lf 2072827) (lf 1022431475360464928)) (node (lf 99517413531813) (lf 189121973256216) (lf 3244369) (lf 5682272792713718054926))) (node (node (node (lf 1155205) (lf 792721501521838112) (lf 1155205) (lf 1155205)) (lf 12550824083) (lf 9150634525732254580904) (lf 15302246500)) (node (node (lf 2214731791) (lf 1153043564356943952) (lf 2214731791) (lf 2214731791)) (lf 13624713411) (lf 679987) (lf 9150621013826612281444)) (node (lf 10805797005) (lf 52232104501263) (lf 1153061709118554334) (lf 140754334122032)) (node (lf 7046766631) (lf 1827023) (lf 3441009) (lf 8191147080333092323342))) (node (node (node (lf 598023) (lf 6936804524210208047140) (lf 598023) (lf 598023)) (lf 9002857885867424759972) (lf 2056363) (lf 17047126068)) (node (lf 11879587985) (lf 15503794375) (lf 7852564533) (lf 1022399588314824718)) (node (lf 270363) (lf 12396716465226540220488) (lf 3293449) (lf 124807858028614)) (node (lf 11745468587) (lf 843875) (lf 3383707) (lf 1153049057485979662))) (node (node (node (lf 7379454317793767374980) (lf 1153049059767681072) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 103916399583387) (lf 15906676909) (lf 15436562534)) (node (lf 10268876947) (lf 15638012101) (lf 17114783975) (lf 1022425977131155478)) (node (lf 778263) (lf 16174948497) (lf 3260709) (lf 6789077436038792790028)) (node (lf 130304007577765) (lf 57731273252903) (lf 13825531982) (lf 720658409925640214)))) (node (node (node (node (lf 1138823) (lf 1153018271965249562) (lf 1138823) (lf 1138823)) (lf 132503030833321) (lf 136904835916005) (lf 927837192293302316)) (node (node (lf 13758472331) (lf 1153035866433257532) (lf 13758472331) (lf 13758472331)) (lf 499761) (lf 132507191877809) (lf 136355548954736)) (node (lf 5973155865) (lf 130306155323589) (lf 2072701) (lf 140752723378208)) (node (lf 8412526037914533249156) (lf 52233044189211) (lf 3277145) (lf 1153003977508569102))) (node (node (node (lf 1105927) (lf 7674674284960909033504) (lf 1105927) (lf 1105927)) (lf 33538930286613) (lf 1958125) (lf 1080976072432812108)) (node (lf 3288473613) (lf 97926681079912863791333380) (lf 2007219) (lf 1144050660095754340)) (node (lf 12684845197) (lf 114912858267791) (lf 17249067249) (lf 124806918537272)) (node (lf 7046832169) (lf 17114587355) (lf 3375481) (lf 7674674275065304383502))) (node (node (node (lf 79791760605869320014184452) (lf 1153024869840420902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 9002857885867424645268) (lf 8389533805) (lf 1135009372759359540)) (node (lf 1543675923) (lf 5436416071) (lf 16712114357) (lf 1022418280012775438)) (node (lf 6375612439) (lf 12396716465226540187664) (lf 3244301) (lf 1044959922079203408)) (node (lf 12550758539) (lf 1859747) (lf 1080958477629521964) (lf 828743701202665492))) (node (node (node (lf 9597722763) (lf 1153024871048380472) (lf 9597722763) (lf 9597722763)) (lf 9224218816401005428890) (lf 7584211047) (lf 2080954)) (node (lf 12147957909) (lf 13893214411) (lf 66527500640313) (lf 1022407285701640218)) (node (lf 1319057) (lf 1999044) (lf 3326247) (lf 1153011673955860492)) (node (lf 8707709976289488486540) (lf 128108608413863) (lf 125356808921188) (lf 6936804516513626652694)))) (node (node (node (node (lf 1335435) (lf 8191183115727181119514) (lf 1335435) (lf 1335435)) (lf 1080961229026328720) (lf 136905372803301) (lf 131952938975276)) (node (node (lf 1171471) (lf 1153049060572987452) (lf 1171471) (lf 1171471)) (lf 401441) (lf 141303419314353) (lf 17047683192)) (node (lf 12416393365) (lf 8707800064226900869260) (lf 1153060609606975724) (lf 1022425978070679588)) (node (lf 1324080283297005574) (lf 137453651968154) (lf 3318163) (lf 1153006176531857422))) (node (node (node (lf 581639) (lf 8560118000500578123808) (lf 581639) (lf 581639)) (lf 93091568025198314593337364) (lf 1941675) (lf 139652607885402)) (node (lf 5436219409) (lf 15369543875) (lf 2056419) (lf 1022401787203895308)) (node (lf 12684796045) (lf 131406606491791) (lf 17249018097) (lf 1022425979681292348)) (node (lf 12416524455) (lf 17248805025) (lf 3187075) (lf 1153022669206519822))) (node (node (node (lf 1646727) (lf 1153022671488221232) (lf 1646727) (lf 1646727)) (lf 136901614280857) (lf 8389501005) (lf 8855464075059188760628)) (node (lf 10403094675) (lf 5973286981) (lf 2007269) (lf 1044959917650018318)) (node (lf 1812127759) (lf 14027448521) (lf 3178773) (lf 17181925464)) (node (lf 33538393350157) (lf 107598678076773038304280612) (lf 138550143148156) (lf 1153035863748902932))) (node (node (node (lf 10403045515) (lf 1153030368606601272) (lf 10403045515) (lf 10403045515)) (lf 8389107765) (lf 16175194287) (lf 136353267253326)) (node (lf 1237015) (lf 13893198019) (lf 9445854497302812360888) (lf 124804905238554)) (node (lf 12013854883) (lf 16376168596) (lf 3350935) (lf 7674674273965792755724)) (node (lf 131403519221927) (lf 8781695141208057757862) (lf 1026933973798649934) (lf 1153022669743390742)))) (node (node (node (node (lf 106501) (lf 6789140497428692369440) (lf 106501) (lf 106501)) (lf 12550840499) (lf 136905372803241) (lf 139650460385324)) (node (node (lf 7600842263877932630150) (lf 1044943972181147718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825606689) (lf 8892402629997261095088) (lf 139653279072356)) (node (lf 12550627467) (lf 1695823) (lf 141304358953199) (lf 140752723410980)) (node (lf 1384489) (lf 1826911) (lf 3359079) (lf 8191075022739054264334))) (node (node (node (lf 1630343) (lf 1153035864554209312) (lf 1630343) (lf 1630343)) (lf 103916265447573) (lf 1958059) (lf 119858847760436)) (node (lf 14026940559) (lf 8412634141899923931268) (lf 8389599349) (lf 1022420478901846028)) (node (lf 103364428988556) (lf 8781650092566125297806) (lf 3178761) (lf 1044959920737026108)) (node (lf 15637749925) (lf 17181687968) (lf 3416479) (lf 1153035863346249742))) (node (node (node (lf 1646737) (lf 1153035865627951152) (lf 1646737) (lf 1646737)) (lf 1116994424494424216) (lf 16175177933) (lf 9150666023434607001652)) (node (lf 1220629) (lf 13490512069) (lf 8121147495) (lf 1022425976996937748)) (node (lf 6375563279) (lf 16174948557) (lf 3326229) (lf 6789041407241773760524)) (node (lf 97318390292621) (lf 9003074085041039229124) (lf 1116991671687872519) (lf 693636812161368086))) (node (node (node (lf 13624369291) (lf 140749837107256) (lf 13624369291) (lf 13624369291)) (lf 12685107381) (lf 17114718383) (lf 126459138850916)) (node (lf 2214797335) (lf 14698504331) (lf 1153058410180968632) (lf 1022413883174158368)) (node (lf 88253503491431971867082756) (lf 16510599366) (lf 3260741) (lf 1153030365653811212)) (node (lf 8781442908838841073806) (lf 62129454243941) (lf 1117018059967332359) (lf 140747555405846))))) (node (node (node (node (node (lf 155659) (lf 720660608948895770) (lf 155659) (lf 155659)) (lf 7583703085) (lf 66528037642281) (lf 139654889267324)) (node (node (lf 81000834017446539126980612) (lf 1153049060304551992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16980091053) (lf 13577312605488510992432) (lf 131956831289446)) (node (lf 5972893717) (lf 51132727140365) (lf 2089211) (lf 124805307891744)) (node (lf 125906229502117) (lf 1549304248486395928) (lf 3342673) (lf 5903633721598635327502))) (node (node (node (lf 1220741) (lf 8191147090228696973344) (lf 1220741) (lf 1220741)) (lf 837768498751226002) (lf 9150666052579047833768) (lf 16107552880)) (node (node (lf 3288473615) (lf 140752387293272) (lf 3288473615) (lf 3288473615)) (lf 13624729795) (lf 2023669) (lf 1144040764490956900)) (node (lf 12684894363) (lf 122609573945547) (lf 1148555360443678942) (lf 1022425979412856888)) (node (lf 3825541157) (lf 2089183) (lf 3457393) (lf 1153018271159943182))) (node (node (node (lf 335889) (lf 1153022670682914852) (lf 335889) (lf 335889)) (lf 9002857885867424759956) (lf 1663147) (lf 927843789899939892)) (node (lf 14027071633) (lf 8486430125394151096454) (lf 16980582645) (lf 1022401787338113038)) (node (lf 6375612443) (lf 12396576851988690042896) (lf 3326217) (lf 1044959921408114758)) (node (lf 12550774955) (lf 1876195) (lf 17046757381) (lf 6789122476433113088020))) (node (node (node (lf 1138699) (lf 7674692312553558081592) (lf 1138699) (lf 1138699)) (lf 1126003273486450858) (lf 16980484301) (lf 16107651184)) (node (lf 12147925139) (lf 15638077641) (lf 2089207) (lf 1022431474689376278)) (node (lf 778255) (lf 8855378520966094717072) (lf 3162407) (lf 6789095450437302304780)) (node (lf 103915728511117) (lf 108203214782563847118798886) (lf 16643981319) (lf 8191075027137100775446)))) (node (node (node (node (lf 1335431) (lf 6936804518712649908250) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 136905372803303) (lf 981880387821846572)) (node (node (lf 13758505101) (lf 140750105542716) (lf 13758505101) (lf 13758505101)) (lf 499745) (lf 141303419347121) (lf 138554572243056)) (node (lf 10805780631) (lf 114912724033677) (lf 14020088513050675347516) (lf 140754333990944)) (node (lf 8412526040113556504708) (lf 104576584825608357357961290) (lf 3342681) (lf 5903651735997144842254))) (node (node (node (lf 122887) (lf 828750298272432160) (lf 122887) (lf 122887)) (lf 31339638464533) (lf 1941731) (lf 1080977171944439886)) (node (lf 5435957261) (lf 11953940559313576148996) (lf 2056439) (lf 1144046262183395430)) (node (lf 10805747853) (lf 122609573945487) (lf 141304224751857) (lf 1044959920468590648)) (node (lf 7046897705) (lf 17114587343) (lf 3408249) (lf 828740402667782158))) (node (node (node (lf 1187975) (lf 6936804530807277813808) (lf 1187975) (lf 1187975)) (lf 1515577) (lf 7584194605) (lf 139650460450868)) (node (lf 1812111379) (lf 5973286983) (lf 16980549861) (lf 1022425976594284558)) (node (lf 270351) (lf 12396716465226405969936) (lf 3260685) (lf 140754334384208)) (node (lf 1417261) (lf 1876069) (lf 1116987273641295879) (lf 1153022669609173012))) (node (node (node (lf 10403029131) (lf 7674728341350577111096) (lf 10403029131) (lf 10403029131)) (lf 1126002723126591642) (lf 16175194343) (lf 131955086458956)) (node (lf 1253525) (lf 13758980291) (lf 13872496543863466164280) (lf 1022418280818081818)) (node (lf 2617548835) (lf 1605780) (lf 3457325) (lf 1153018271025725452)) (node (lf 8707709974640019669132) (lf 135805189808295) (lf 138550948454524) (lf 7674674279463350894614)))) (node (node (node (node (lf 1597579) (lf 1153022670011826202) (lf 1597579) (lf 1597579)) (lf 1080961229026295952) (lf 132506789388489) (lf 17047060524)) (node (node (lf 9961593089371192508422) (lf 936857580050448454) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094107697) (lf 132506789224625) (lf 17047715964)) (node (lf 12416458905) (lf 1062963875027697804) (lf 1153060609606975676) (lf 1022431475628900388)) (node (lf 10847144904496058220550) (lf 68725718605901) (lf 3391845) (lf 6493974567954688507918))) (node (node (node (lf 1171591) (lf 1153022670414479392) (lf 1171591) (lf 1171591)) (lf 93091568025196665124454420) (lf 1958115) (lf 1135039059170656368)) (node (lf 9731956877) (lf 13758963909) (lf 2056371) (lf 1022405085738827788)) (node (lf 87971266199692) (lf 8781650092566125297862) (lf 1157564759124410608) (lf 1022431477239513148)) (node (lf 15637749927) (lf 17248690337) (lf 3219847) (lf 1153024868229808142))) (node (node (node (lf 1646725) (lf 1153024870511509552) (lf 1646725) (lf 1646725)) (lf 101716906541208) (lf 8389500973) (lf 9150611980239078457396)) (node (lf 10403111059) (lf 5973352521) (lf 16443547829) (lf 140752723230734)) (node (lf 221207) (lf 16174948559) (lf 3195157) (lf 17181925468)) (node (lf 33538124849165) (lf 107598678076771388835266596) (lf 17047076999) (lf 140747421220884))) (node (node (node (lf 11476787339) (lf 936849883737489464) (lf 11476787339) (lf 11476787339)) (lf 8389107757) (lf 17114718439) (lf 131956025983066)) (node (lf 1252013892092182534) (lf 14698537163) (lf 1153058410315284664) (lf 1044959918455324698)) (node (lf 8338730055520019054755) (lf 14966907031) (lf 3522881) (lf 828739303424589836)) (node (lf 131403519221903) (lf 9076843046387410583718) (lf 1135020364855738446) (lf 1153024868766679062)))) (node (node (node (node (lf 172037) (lf 8560027928508030550048) (lf 172037) (lf 172037)) (lf 12148170915) (lf 9150666052579048063176) (lf 8855473077860397006892)) (node (node (lf 927837190414786694) (lf 1153043563685855302) (lf 927837190414786694) (lf 927837190414786694)) (lf 1441184869865881632) (lf 9445818464107209818288) (lf 139654084378736)) (node (lf 14698373275) (lf 52232238784583) (lf 9445881521099734106334) (lf 124805710544934)) (node (lf 2751782949) (lf 6376087631) (lf 3260777) (lf 1153009475066789902))) (node (node (node (lf 139271) (lf 140748226494496) (lf 139271) (lf 139271)) (lf 101716973625493) (lf 1859787) (lf 125356405981236)) (node (lf 10805715085) (lf 1630279) (lf 8121131061) (lf 1022425976460066828)) (node (lf 103364831641740) (lf 8781650092566125265038) (lf 3211529) (lf 140752723607612)) (node (lf 12416589993) (lf 140752388227232) (lf 3441021) (lf 140747018534926))) (node (node (node (lf 1384601) (lf 140749300236336) (lf 1384601) (lf 1384601)) (lf 136351858360472) (lf 16175177901) (lf 1144050656874528820)) (node (lf 1243006692703223812) (lf 14027399367) (lf 17114800375) (lf 1044959918052671508)) (node (lf 778267) (lf 14027432081) (lf 3162391) (lf 7674485122781442850828)) (node (lf 103915460059277) (lf 9003074085041039229092) (lf 1135006071204577332) (lf 8191048005539336503318))) (node (node (node (lf 7453250302387237781643) (lf 999900278654992440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685107373) (lf 16040714415) (lf 131956697071716)) (node (lf 3825410071) (lf 8043708269824413548682) (lf 2056315) (lf 1022418281220735008)) (node (lf 88255274414891845003001860) (lf 14899789974) (lf 3342661) (lf 1153035863212032012)) (node (lf 1071953480082866318) (lf 66527500755045) (lf 139653278654564) (lf 140747555438614))))) (node (node (node (node (node (lf 548875) (lf 8191075029336124031002) (lf 548875) (lf 548875)) (lf 7583703057) (lf 108807751456828358694338600) (lf 11678351404)) (node (node (lf 9887797121270128132100) (lf 1153029269363392572) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1135011022429913260) (lf 13577312605488510795824) (lf 136354877866086)) (node (lf 3825475609) (lf 51132458639373) (lf 2056411) (lf 124805307924512)) (node (lf 6641602578041397330052) (lf 1549304248486395928) (lf 3211609) (lf 6789077437138304417806))) (node (node (node (lf 1351813) (lf 1153018272367902752) (lf 1351813) (lf 1351813)) (lf 1482805) (lf 9150666052578913616040) (lf 2080942)) (node (lf 5435957263) (lf 1613893) (lf 2056437) (lf 1144046262049177700)) (node (lf 10403094669) (lf 122609573945543) (lf 17249067261) (lf 1022431476971077688)) (node (lf 7046766629) (lf 17114587343) (lf 3482023) (lf 6936804512115580141582))) (node (node (node (lf 598033) (lf 1153024869706203172) (lf 598033) (lf 598033)) (lf 9002839869819446395028) (lf 9224444023323630321834) (lf 1026922981702271028)) (node (lf 14027202705) (lf 1646665) (lf 16712114405) (lf 1022405085873045518)) (node (lf 2214780943) (lf 101553901283135817486237712) (lf 3178765) (lf 140754334302278)) (node (lf 12550791339) (lf 1892579) (lf 95669055447084) (lf 720657310145576980))) (node (node (node (lf 1006739467) (lf 846777891189915704) (lf 1006739467) (lf 1006739467)) (lf 1126003273486450842) (lf 16980484269) (lf 16644522104)) (node (lf 1220755) (lf 1044949476249747652) (lf 2023655) (lf 124804636803094)) (node (lf 1318945) (lf 6107586579) (lf 3227943) (lf 6789122472035066576908)) (node (lf 103915460010125) (lf 131407277777095) (lf 2080903) (lf 1153012774138593302)))) (node (node (node (node (lf 1597575) (lf 7674674281662374150170) (lf 1597575) (lf 1597575)) (lf 797232803100295312) (lf 132506789404873) (lf 1135002775152721964)) (node (node (lf 13758734477) (lf 140750105575484) (lf 13758734477) (lf 13758734477)) (lf 466993) (lf 132507057660081) (lf 17047617648)) (node (lf 12416393367) (lf 1062963875027697860) (lf 14020088513050138345532) (lf 1022418281489170468)) (node (lf 8412526040113757855876) (lf 137453853434058) (lf 3359067) (lf 6789095451536813932558))) (node (node (node (lf 188423) (lf 828750298540867616) (lf 188423) (lf 188423)) (lf 33538661720085) (lf 2056429) (lf 139651802579022)) (node (lf 3288604689) (lf 13758931139) (lf 2023651) (lf 9298276032309361573990)) (node (lf 12684894357) (lf 122609439694991) (lf 17249050873) (lf 140752723574840)) (node (lf 11342766245) (lf 17248805073) (lf 3424633) (lf 828740402936217614))) (node (node (node (lf 1253511) (lf 828759094633889840) (lf 1253511) (lf 1253511)) (lf 3825639465) (lf 8389501029) (lf 8043699249423435006004)) (node (lf 1812127763) (lf 7047028807) (lf 2072821) (lf 1022431474152505358)) (node (lf 6375612431) (lf 14027448525) (lf 3326221) (lf 127558583386200)) (node (lf 33538393350181) (lf 57731139018789) (lf 1135001673158066220) (lf 1153024868632461332))) (node (node (node (lf 11476770955) (lf 882806688208945208) (lf 11476770955) (lf 11476770955)) (lf 1548349) (lf 17114734831) (lf 17047322700)) (node (lf 12147957909) (lf 14698520779) (lf 141303956185273) (lf 1022425977399590938)) (node (lf 11208532131) (lf 1998996) (lf 3424565) (lf 6936804511016068513804)) (node (lf 97318524510351) (lf 9076870068535266394310) (lf 1026932874152804428) (lf 828744800982728726)))) (node (node (node (node (lf 1597603) (lf 1153024869035114522) (lf 1597603) (lf 1597603)) (lf 1080961228892078224) (lf 132506789388457) (lf 1026922981165400108)) (node (node (lf 783705509597364358) (lf 8560226107782356140102) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094107681) (lf 9445818464107210014928) (lf 1026932877709574220)) (node (lf 6107127827) (lf 1062962225558880396) (lf 1153060609606910140) (lf 124805576327204)) (node (lf 8486285992611741450374) (lf 191321265094732) (lf 3424613) (lf 6789122473134578204686))) (node (node (node (lf 1237127) (lf 1153024869437767712) (lf 1237127) (lf 1237127)) (lf 93091568025198314593222676) (lf 2056431) (lf 12483723316)) (node (lf 10805715087) (lf 15369576645) (lf 1859763) (lf 1022407284762116108)) (node (lf 103364831690900) (lf 8191291231262545068174) (lf 3416479) (lf 124807186939964)) (node (lf 11879653541) (lf 17181688016) (lf 3375485) (lf 1153029266276384782))) (node (node (node (lf 1253521) (lf 1153029268558086192) (lf 1253521) (lf 1253521)) (lf 136351858458792) (lf 16175177957) (lf 8855473082258443518004)) (node (lf 12013723795) (lf 7047094345) (lf 2007221) (lf 140754333843470)) (node (lf 6375563287) (lf 14027448465) (lf 3227925) (lf 140753059471464)) (node (lf 90673421238059478307651620) (lf 130307766132933) (lf 12080701492) (lf 5903651740395191353366))) (node (node (node (lf 13624270987) (lf 1153035866164822072) (lf 13624270987) (lf 13624270987)) (lf 68723570810925) (lf 16040911023) (lf 136354072559706)) (node (lf 83573018345606) (lf 13893197963) (lf 1121531563521933496) (lf 1022407286104293408)) (node (lf 1351717) (lf 16577716375) (lf 3195205) (lf 1153022669072302092)) (node (lf 792729753094504590) (lf 9076870067985174806694) (lf 139651802259534) (lf 1153030366324899862)))) (node (node (node (node (lf 303109) (lf 6789194540624220913696) (lf 303109) (lf 303109)) (lf 12148170899) (lf 9150666052579048063144) (lf 1116991675312308276)) (node (node (lf 927837190347636870) (lf 1044949469739286608) (lf 927837190347636870) (lf 927837190347636870)) (lf 4765294659) (lf 974931) (lf 139654889685116)) (node (lf 981886983751221386) (lf 44535523106831) (lf 1153061709118619886) (lf 1022420481317765168)) (node (lf 3288670247) (lf 1827035) (lf 3285391) (lf 1153011674090078222))) (node (node (node (lf 204807) (lf 140748226527264) (lf 204807) (lf 204807)) (lf 103915996881045) (lf 1859755) (lf 131953475846196)) (node (lf 11879456909) (lf 12027736546106405347334) (lf 8389566565) (lf 1022439170599796748)) (node (lf 2214813719) (lf 1712209) (lf 3227913) (lf 140754334220348)) (node (lf 15637815465) (lf 17181573280) (lf 3473789) (lf 140747018567694))) (node (node (node (lf 1646745) (lf 140749300269104) (lf 1646745) (lf 1646745)) (lf 1116994424494424216) (lf 16980484325) (lf 1144052855897817140)) (node (lf 10182836929063844724740) (lf 15638012103) (lf 16712130791) (lf 1022401787874983958)) (node (lf 188431) (lf 132505178579089) (lf 3211543) (lf 1152999579327774732)) (node (lf 103915728511141) (lf 9003074083391570215076) (lf 139650057429044) (lf 1153006177068728342))) (node (node (node (lf 1155085) (lf 1044936275599786040) (lf 1155085) (lf 1155085)) (lf 16980091067) (lf 1974385) (lf 136354743648356)) (node (lf 5972893719) (lf 1679437) (lf 1024123) (lf 1022420480244023328)) (node (lf 99517413499043) (lf 16510599318) (lf 3342663) (lf 6789068429939049660430)) (node (lf 1071953480082833550) (lf 66528037642343) (lf 139653412872294) (lf 1153043560464629782))))))
set_option maxRecDepth 524288 in
private def p13994 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16422bec5730af916162b9858c8aff15cc2c245778ae615fa2b4c5930ad115962da85768a8b16cc2b2404b8a8a012a2a1c543009514f629e804a8a7714ec025451189fe1442287c4ff0a1d140627f88a8871b14041c643d387820f4a34bc0350d2d11be282846e8e8f00d447b45e988b617a2099c50302650966284825883e706c40f947418a0623921f4c03b07d11c3628488c48a4b06bc46044ef838213ba0ccc03903310b1601d82c48a43141429045238a0a148a28ec5050a39141e28285248313009c0c443918a0e0e42136c50904d90e4e2838392871f141c1c745158a0614520bac3cb02e9026e01a809a813f00d404f43f7878e0fda04ec0350139025e01a8096813300d404c40918046024207bc03701ed0f761e283dc87eb0f1c1fa43f3878e0fca1f8c3c707e10fbe1e383ee830f009c0c3418f804e063a0c5c02703150636013818c857700a415d42658a120992133c50904cd09a6284826884d71424135463589fe22aa1efc3c507bd145e28185168a27140c28945eb804e17aa0cbc039032d073e0e981cf0ed501de04b807500ee111a307c635040a183a03ec43f087a01f446c469f827a04dc03680908d3312a425784f08d2f01dc04c41fb806a00e40fd4413898e104c278464780760df230bc4e1099213d227dc4e106fd0dc6264837089f313e425284fa8bd70144006818a8bd311c41a8849c8bb313242784599897e113c286c4ff0a1915b62d3856c8aab08c42cc85a70ae11546012802906d9147e21d849c8997012c2a8808888df11bc28f44a789c213c2099c133094e132a29fc5a70b31132e012802906e110362d4853f00950d2e1a5823991f6012a099c40d0bd2132c20d8437026612742aa847f0471162625f844f0782091c122817704de0f4c28684ad8b2e16c42de42398e9a129c25682390e1a02c4274875305aa04241a585830b5216241c4440d894e12b42f484cb083610dc099849d0aaa08e4206847f09d21d3438680b109ea1d4c084874d0ea60b5418d84ad070e16242d48583069a17ac2ec8381017217ce08780628bd70fa43a083010ea908e611c84f48abb16cc2ae4239822a08e22ecc74d0e8e0c7c36b41338996106c2f481330aaa12b425384f511860dba2a0c54100951556256803700760e022a4c58709fb16d42aa41338266132c2a4849507f2031439184fd0e191546129853c89fb12fc22783c109fa129c1b582a707a2165c2d885bd053214322a4c5050a121a7a259c5a90b1111062d9855087b71604129c5b50a9108e60618062826717a425984ad086e129c09982530472104c24c849707b613cc1ee81bd018e00a403184410a121cfc13a82730b9206142ec44418a1217b211cc5e9086e08e422081bd083612622f4c4ad094e1064278444184a604cc21b8441093a142439f8723053217ac2f4870d0bdf0314031444184a604cc28484410e7e09d430b85eb0bd21a5a220c5090d3108e61298133095a129c279841b08321cfc3988297052a1c3439184950471094e09984ad0a12129c265873f09ea104c34c825308260c4e13986468473110421b849d0e9a0c4c0618063117200d43a383390dae0c7c2f94133826612b425384f48267132c20c81c1047217bc09945418a8203742cf85588d830e241afc04b118e162a099c437093a110c28484a706d60dbc11d811300520a1c09981e90316005c00682bb06be018a2f7c4a7119608e426584950e9a110436083150bdd23ee47d853e91ff0b540848389069a23f62c488fb8b52160a34bc20d00c517be2f783050ea917be284869686271d34220802900460c4c3a086c1060617ba265c4ad094e13c211cc4b3086e14242538413047212641ee81df050d08e625984ad0996104c279823907b907f623981fc914f140c45348cd85420daa12cc27d04b11976111822105d9192628188cc8c3f192432e83a50c3d23e6153836a91ef02e404c42af895608841b582af003123d60de825e91e70d4419c48f185c6018a46ec50911da09ac1c9822104462372477c8c7009523b62848445072516e622d84968a6f14dc2dc48eb838e111a474c509038e11ec29284b104d9239e255836e91c314240e3847b04ca12c4292461f8cba187c284847b11c1163e2e1858e91cb133c28a48e3899e0dba109c1bf041d0846109805904212386272852491bf142408e839085e70bdc179801891ab0bac46a4197878e0f2c0cb48dd85f60be400c42ed85e20bb400c48db840a121246cc3c90796006246bc5b90b76168246ac4691179234e102848691a30f14266845f07b9233e04781ec919b133c28948cb82660dba464c58f0b8616da463c59f0a810fa615082c483e700e41f481f3032d092e01381af02de062a120c2410956092a462c21b04c9230e012811300c523060b78188917f135c12248bd8a1207142234001800e000415448bb807206cc03148b980760b7c03148b7878e141427184b889df0b942778491084922d60d7803902de0662406c8b3101a048c3b748b3826204943b2435986b2018a458c2e500c50f561e084c308a20f52457c21b049114662818518915b140c14285188aeb0f141ed45398a7215d21d4c50707520bd41c748ab8982115413b850c87ab05e41ea4259838a09a212bc25900ba095a454c4bb08a61432453c4cf0a31107e02b805d042d107620e8061083d) (q (ReplayFast.packedGroup 6 0x7bc0fa8446916b03342a2430981820c240388090916303342a4c10501ba15241c148ad833a05b40be4751838206e41ee409b80ea07bc04d46cf818e22c2010c02105a623ba0f6c43f03d917ee05186ce83db07b42fd81ea8e9b1204381465588ce12a44564653860602b40444651878a0f1c328865507fe194a386c22f02f51b7605a806b012d1b5e013802303d9196e03480808bf70f141e58904880f101c32c45e584ae1d3412e45db8a7a13f4070423d847a0da22e6c06b0135165e02c805704bd13e602f806104bd101e1fd865a86d30f141e58368864f12bc1e383c907020dfc19382c487db1d5c3a884eb0e5d0fae1e283cb0376062a1e7c32d120d096e012825a86f31c6436e822d0e590da60dc818a86bf070412a425b81a601b446c424b850a010e2668518807f00bc01f878a80830d7c1c1403f806600c43dc87a106f20fac1f6836909e21ef412583cd0e1a00c43d0825b0f6600cc3dc837907d61f0c1f08043008213ac20385970b1600fa125c70d00621e8412d87b30daa1b5c01987b906f20fb41b4831907d61f0c125879f0f7a13ac2ed85fb045205e43da85cd04fa12e40b9822486d300cc3dc80310f420de41f587c30e1a1324269825b04961ecc3cf83690f790de601887a100661ee436b86d509f206640b9837900661ee401887a109f21ef445a879f0e1a1324269825b0f660da43e182df08450da626984c9079e13ac3db85db06d208b43c044f98f7a00c43d081b30f6606d43e184eb09f21792386c0330f721b5436b84d706f21c34496879c807f00fc02183850f790f3e27583cf0bf524c62bd858a925b043407b80d706f30de425c470d80621e8449880330f7205cc0cc892d05221c343d94931836206cc14dc7a505361eca497c1b3033124b61f583ed09e124ae0b78186925308840e48264924f0f7c0dd8574924b11a40f6448f816e23da245c48f0916111a46dc45b06b6125a2d0c3ab0a0d120e2df8593090516561fd846b0b290bbe1cf82ee83af08140eb4595889a236a2bbc1bb031d15ae20584f6848b16542d0421f88060f4c27685950b59039610f80e5048914ee2a880628633035c25c4193832614ea06fc0cb01bd0c4618c843106211516164829f01ba246c15443d787c6065212dc10f0366096a15fc3e3032a0afc2bb856a832715140c9430b87ae0c2c15d433d8866111418a4337866e0cf2491c4750a0d2486154857d8afa153a48fc4a506dd24762158439062919b6234866c923715f42ad490d820a243248cc44b098209cc286491789a2146248ac0cb01e9238605a88e09227032c06e49118cea0372486c0cd01b9241e03580b5013124160db818a8493135c0788245049206e40c448f1805223c21a5c2d501620d2a281c5090c221424281864b0a12140c30cc2710c3123860358090895b0bac48043c1895a0f021a4c1130476097a1a1c343008e0d2243ec2d50e9508e60ce82388e9b044c124470d821e09720bdc16d02f51a360f081888c2309d413986108d0b037c27e855e846715bc11946758a9a1562042c0ad069a0f6c042450f88a6143a338c1c504fa0992261c17909860f4a336c1c3088d18fe23d85068c4b09ec386437184f60dc2309c2f3088d135626a85748b77139c1f843718436099a02ac05506e1136634784d90a4e1d3226cc5bb09b21a3c31286130cea0e441d484e506fe035407b805f00ae04341b283b88c27184c34746258d1e0bbc33a8613873a2414338459f89a60b6c15d44d98b7613641c8811d0cc9136634685bb0e9a19d443e83950cda1a3c29486650d1612ec312827b04fa18fc309825111fe16f42c8890709b2138c276859f0d091896470862490fb1d342dd890d10fa243e26b80f106dd2436294868e90fb1a2c31f825704a221f2485c21b0489230613e88c09213043407b49078a0e11ec312490588f223762728506868f047446e423984720d1a472c0ed11c9027e03a809e92070714386451d89c611d428e490188d2023c18a48ff88aa09d428648fb82420dba47cc16b077d20ee25f88f9078120e641d8839063e1e722d5c2bb06d5166e2cd85aa86e31384030805f00b6176445c82e3070223941b848f780e6025a472c0d101ed233e29b85ac91970354463c10f01ed2316262838c9183071413548ab83821092454c27b04d51dae0de82548eab071c132475380e6027a3a6c6250b76148c34745c38572134c1b545bb874a1a3a2dac0730e8d16ce039809889bb11ec26e851c85df0bbc1c7452388f6148a2cfc3f907fa19f4230859e8b63117c32445af817602722d4c4650a2d0e36232851285d30ba41c645a7837e10822d2c0d501ed167e26982b90ae9162605c809c866f10e419b42af84460aba265c01b099513fe27f858880ef00d403b459d816223fa1f2c10f04a90f4623488ce87830f041e8417d803e05f20bdc01f02f50aae01082aa8553008415442ad80420ab2042c01b0109021e00d80868103006c04040838036020a044c01b011103d601780f481bf007406f4095805a02520cac0310329064e018819281c3007407040dd803a037215fc033057d0f0e1e183e48b2b16ec2ca459b8b86166a2bdc59f0af5158e2cf85628a9b167c2a645978b3e16722bcc5a90af1159e2d485668aaf16a42ab45938b4e16922c8c5b10b5d15be2d8856e8b1b16c42cb45738ae6) (ReplayFast.packedGroup 6 0x21639d87390e221c7c35d8735060a074424080848d4f26a438046a58d4a0f141e3868b0d4e1ab23a7c74f05b20b5c3a4474f90fa1d3a4d4c6f907c61c2211dc1130475267e254836a8b4710fc25b899e890b168c242492d878a0f2c49649a78d6a1bec0e886f6934b12dc2548287025e091a4d1c12f06dd268618682ba8b5710d41e283c909520c5c2d548f5895223d4089836e933f254c135483b825a048403e46b186620fa2355c42d0952144a2d1c5a30b1a12a441d405b878a0f1c02d805908411a961e386a508060fec35846a5878a0f1c35286aa933b12bc1d9837a92b70f141e581df125b06dc0c4474d8e121d3437d4923895e12a427b48f389520dba451c005124514861d285209133115449645118856256a119c2330a2108ee11d825486471eec1918898913b228c44e831f0f81138e238803b006a0bac479447588ea138c3b9432588e210c41928496933707d403b4423878e0f14211450d889614324ccc3950a21265e0dd8188932b08840e4826c93271fd40a387b493231e9c0a387ea931f01b400c430f888a0c3a4c6c35b077d1a1606580f90d0911a6093831482ff031c1b240eb88d203ac0bf498b8876141a4c4c45b09a1261e05b80968d530ffc1fd86a88187030c10b46758cea244a3fcc31f0ff126161ad831092730b9449c498384a212f427644138a66104a1eec4d307b92586111826c862f116c1ad849a830311a40e2827d07a2023c15c818112c20c5a485c4d7121516e61a884710b7125be15380db06e5229e22d898289a314244b744c388ae1342228c4510985064e0188192857f068c15f4285850a119c45346a787fa1a9a28bc4670a2d260e1ad849c93030e94272852092ff017c4bf42f785060bda4bfc05706c925f6295846e924b0e8c492497b85b2010245ec2a10575184e238833889a311b445e42b588e2184a031c4d706d60dbc15a8062881f05bc19442f789a21452077c8e112c60bdc19d406381de018a1f8c37f09ce0fa20f1c4e708ee0fc20ecc1d903c6111a1f7c46d07e50b0e20784e708da0b0c1f7497981160bc418a42b188c20bb4158801892ef139c1bf42b185620c3a4bac1c5041d16860de88c2846708cc2de43ab8b4210e41d5457588ae15d2212c45d03d50f7e0c383df084925ce05b80988b4313942d0497184da12c428348d3889a234a4b7c47311d522f6204849a8eeb116c1a88774895b0d44256417f8502086c0e288bd07a205fc4b0418384a209c40c149698aae160a492c34f0771213e1e9884e91531b5c0414823843622a23b9c03900760fda3b8c44503d118fe27283a50c7d1b5e1ed8344868f09f41a3455587fe136c27643d38522208a10fc77306021dc20c1c44d02f2100c10f83d309421552075c08f01d6060a1acc47912d103ae140816901d61a420c1c4690876247449286d703060d624b4c2eb12d125b61a7877585d60c52181c87506061dd24b5c05d00ae083a4b1c0bf01210a8e15182fc9207240c41887e102c21e5a481c9630fe2053c3c34691811e04f213cc27912051126224881e84bb016402b825c8bcb17943484969869e0cea404c1c704d11126404814510a1087e224821e92cf10ac21c830e929f253c135404b809615fc1a24595924e1a4a122c44907f6165412284c292cb06fc10b46a587fe1a924acc07b00da0c52493c2510c85190606382168b3707e43a38200884b10941ee43df87be0184171818707b90f0e26d846b07fe0f0c2cd84ec8bcb094432043df87be249c0c3452388ba12721c7c3a50a450d7617c838e84871794121435986ba0d624a4c34f095924162348925120a07aa1a5c10906950e2616c83889263040c4a4492b85c224c22f7c0370bdd1c360ce870c9247040406e43d783460f5a194c1bb12b10c2e172830a85bf0b7c19449178506245a462c2e3125505ee0ce817a8497117c12541ed885a07b2346c1b70d19173629788c4813702e404d403f805a00fa292c0b50b9911962718922885f11944534133885e04ca1f4c2db07d1009e013852492c7051c0a587b092c30bb432e811904d5145e14285168afb11dc1f940158576005404844d5836e061a155c02f01fe1032024c18709aa0622022c049008a02242be82aa92bf02ec19685b292bb11c424d895b88620cea23ec47d067125661ec818a92af117424d438982160e224aac0b911ed252611680e0926300a4060830d00c6003c15d46cf818225221f3c1bf0d9d01e603d8079088d0ca61f383290589005e00b8188918311c4175845b088d167e48f836f06da167c1c045ef821a17ba154c2d1060224c4154446f89ca11ba45ec8c1117a254e08d811911b1235e0fa80b900ed121e46b848692a30f241e384af06f60b7616e82c483ff116432441f783fe10ec0fb404388be010a4a7c4330a31253605b85b287570eac1c7494b88da0fba489c0f9122525261868090857f026418d82be928f0c144a2c0670142020a1c4c4eb0711250e1988906927f02ec49f493d865a02ec04c49218606248449e494185aa0e0a49fc32b013124c64988382927b02b4181808292770c14041493380d2020a1d6c4e5075a24ca49cc1c100c506ce0d98254926f018412e40098012002c0314935860e020a038c2a3057501be0378071088d24ae1ec82ba835f06bc4954541803a1502499c4790a0d24b625d850c83eb))) (q (ReplayFast.packedGroup 6 0x34407180e90dc223c41f580ff033606d40df86f70df21bec00f816d0166064a031c3c9078a016c38282e305760bfc1e384f30922021427782bd0d6a108438086fd0df607b40cd8033059a042c12d405b806a016c17080bb01a623cc2d08705078e021406981970d4e018c37b8709095e0f1425486fd09ee13ac04386a302f203c432c40d389520dbc27986b50df602ac03189a70e120f1c04283c507920b8415d82ff01761bdc0d3802901a6021c37486fd00d2044c04188bb0a961be4353856702da065202dc70900c61bdc0d3801f006a00a421a843f085a0f1c1e5870305ae23cc382805b0df61d3424d823d016606f415586e101a2236403589a703d2187449783c5085a0f2435382db12f20aea0dec0b3006a00a42c1870701ce0d3446c830500d61ad202dc7050e1212bc1e384a9032e016c37e84f709d61a1c1dc86b10d4d016e47980350e06016c05686b500d6018c37b81970df205b405c870905ae06f446182db057e1c0202dc063032e02e447980350df200c438287090e060b5c37b81a7003e016c477858b047e0e2437e423f8e120b5c37b81a70df200c400f805b0a8615a40b681bd11860b6c1eb870080b71c1408586fd01e223d4294805a80c7018c479423d8dfa1c2425784a909d613dc11f4063847a1bf43848063095e0f141e584a901a61c1427b84eb047e1a344ad8138847f10d4216874d09361a2a11ec23d11e5018e01a8029078a0f2417080bb057608fc0dc806306d108fe1e380850e020b3c27986b500360f141e586fd06260734496818d004e1bec11386f90156074c37f823f0db2040c07084fd09090c4e04386fc84b702ac2654087878a0f2417082bb05fe13cc35a84a90e0a0dbc06986e900d2021c2a584b30711009601180250e15080e2a6858a83db0f141e581cd132e269a042c32b07d100964cf8085076e0e8c0124093878e101c328407d887a0f1421683c9095201f2042c99f078a10b41e482e109e60aec4b683b112a1009621e83c5085a0f24254802500fb0aec1b7812d0629009636a816b120e0264032842d086a0b8c24b8699058e0184029816b0d5600a41e283c7079623cc09780f10b4607b40c584f9042e0fb404283130c221aba011c99f004600944cf809300fa14b204ac74b063e1d1203ec4a906de267c279809300520ff44cf83c706360fa427a4025878e0c6c1f48701063e1c0c1e283c905c20aec17f84f30d6a25142a584a906de12cc27986b50142006c1708029078a0f2c0788705059a009437082ab01fe066c1c2818b09d21bdc21181a70e11009607380ed012600dc2d2807c8047267c1e283c70792008c012870107d20b6c15d834f078a0f2416d82bb007612a404a836f04b6080c3744095887a10b418a4025933e0f141e4809505c213cc15d82ff08821af404984a90b4e1b8c01b802506dd169e4a2854b0aae054c48986ef02421b6a220c3c507920b8415d83c7069e0fa204ac99f012614b2011c093133e008c22080950a5913fe09684fe8a8f0e243a440958a8e0f141e482e1012a0aea2a3c4f30a8e1acc0ad83b10d7d151e25488fa857b0f141e382bc88830f141e4870305c213cc15d86b5012b0bfc03380a10106151c2208094857b12542d34023857a008c38342bd933e024c19f852c80470af4049833f0596267c0ac80230a5b13fc09688f289ff10f41e2842d07920c5415d805311e60096073802480471ba401180a70d6a019c18288a88047008c27ac4af0701080e0498435087a0f1c1f4833b06ea080a279c3c507920b844d04023806e035401141f181a22362069c03501a5008e1e583c90046263a0cbc1b103e2065a276c067010112661828088890b00c40d1853c87fb0484068803700f90fee0ea817a86f31cb438c82290e750d2e019870f0e521b2c393801f034e0c7c1a54025804a20ea189c2c7085a192434583c509520dac1708757048e1aa41898084848f0ff41fd868a84071c7c0fcc13f02821b0a02dc24700b61a541e28683097e07e431382030e6a082430a88ff0b7a164449683c70d1214cc34983fd09b613b449380f106f1080e1e2868300b61a5422781f904060f1c34483f9048e124c347846b0909091e02d8695086a10fc0fc87390c4e08042f383c50d061ab425b84a909ea082430a892d04ea1cbc38d873d052205e43858643134a091c069826c80b707e432a849900b61aaa24cc49903f219544968615078a1a0c356872d0e320a240bc84ff0e7512661e38689078a1a0c35684af09520fe41fd83fd0d1e1a4c29684f283f30f1c34483c50d061ab424c81f90d4a0fec1fe868f0b561a4c29686948b5707e435686a50a1616aa352c72d051e1c820fcc435087e1c440fc86268933189c35684af086a10fc21684a903f21c4424c405b8926016a27fc2830c850de61e286830d5a12dc254837909fe190a27ac6ad078a0f1c27a841d0d4913d625784a909e91ce61e383cb0362066239ac5350d5a248a2d5c6ad07f2248c1fc85aa8e3f1b840a986c68b571c7c21a842d0a6a126c1b085aa8e3f1ab42578435085a12a424cc4f309321a92069c02507960f2403980d30031016e02d89648e230f1c1e581b503311a9635287568d77017c49b46ad933e0f1421683c90952243c24082bb06de1ab44b6812d12491ab624084af078e0f2416288e50701120602f806104a9) (q (ReplayFast.packedGroup 6 0x87c182830710d908760db821d031d073e0e783231139139e05380b30f49121e05580ad10b5112e22584870a1913464c98836898b05243f444bf814602a43af44b981f2040c3f942eb85d611f2197c32f13350a3e483813480db01b40484241851e208210ec8bf043a0902255c293109d10860df842083631f8c0aa880482e706c40b94483851e0a44412446988621dc20f2c13503ca04da201c44b09061304286411f88d2047a1b9c4ab06e50c3e219830e844b112c20183c0823f08943c6815f0fad004e009811e834f12e441981a7103512e60d281ad103912be0a4878689531e9440581530fd1125605680a10f75121600e85da816b01c405a42e181620b82240c77d09da1eea23bc6530102019c3db4421806a1082004c009012111a6112814d02921e0a226c44d08d202b4053875888d31da40508798889b02a405880a30eb90e5e1c5839685c3028c3dd40c185c20302220c16902d614ea211c8530522209a205c2050c1903060608422858b0b8c150808708160b121e0c599097e0f0221fc2050c1510f623b8772886b1fcc40a81530f65074e165889a8113074c044442d840a171a211c0090d9d052e3fa814b1121016e019805a870f032c2a44321860222d2168c2d1053e248218fc1e112c50c7648d823c847f139c1c0422582b2050c0aa878483e719d404041d9820615020e8c7a5063e21620e7c89d06420c743dc41bd8ebe0c7c3bd418b8316073c0e8411587760edc08a80c5047d066625b81bc82df03fc1c3400186020b4405683450b0616042bc8253000224d2038c1050212042c3e2401787b2005c462402782de07cc01c82e307b2009c0ec82ed00e1004e009822482e705cc0cc4421817214ea1abc3d90aed08960088224836b00e40da853a86a70d5c1a9853a8827058c3ef440789620ff61b7836b11ca021c1c0421d843a06221f6c3a508c90fae01184b880ab14bc2e684c509c2238c2d8805511ca0dac45e838087cf015c12a43e5803602ac47743d7840a18aa037c06f0121022e186808b05610f4e2708412879714cc1e2898d02d2096c29d43c992fe0ee21e3c1b904a90f161b188f8870b1c3411785630ab2037a075c55101d506062a88180856b154415a42b18aa20ac21a3c551068d0de62a885ee86ef15441f343698aa21a7a1a7c5510cb90abe2a882ae85e7154417942ed8aa20bb200cc55100310bf615d836c83a31de40e8884680f701ec17e434b8aa212d41118221038a0ad2031c03300c500a60548028847302b411c40df81f2037a19cc2751131039626b80e4830712f40c141d7889a075a195c28f07a5018e0588062864f1ff43df8147107d0c6613f804284b700ec01b825a862710ac2188338857f032c07c8544857b12941c041fb842e07ea156c45f122d096e2708380848f0efc096836c817f16e42f481bf08b611c41758775017e008c46a84d1041d043e08780f706ee0c6211fc551127108f614f82c9055908e618281d50111080e270837a83f315441f38495083d07a619e891d062207a41ec895683e313241b741ed89c217620dec551096a1974475419785260a3c41a4195821a16920c9c551006e17ca0c5c8550eda0754420411384a22212074c4d7115d038e085804081a7132429984f0816b041c3e5409589ca0dfa049c039006a111421c8200811b251418f86d6810f0b6c45e402984a613f40144063859623ba02dc2cf11dd00a64518082804b0b541a288fd0705008e011899f00520f141e383c90952009417182bb06de243c07682ff07d602542798127011a024c02d8423084222e401b8035005600e4274847f00c6021c05a87490e2e1d0c368871d0596007c18f8238816b1674378813f0dc90256254836f01ce03b407b899f004a0b8c1e283c9057610b421e832706290096254836f01da039c07b802480fb080c1c14025933e0094170832680c7042407d86e6804b008c4cf843d078a10b41e484a9004a018c03e809503f21b1405a82bb08d20dba05ac2db09e90256049890f07c901f60a6802280c7267c01a805b004a243c2404025933e024c03e802500c5024e030805100b501f61e283cb121e062a031c023010e01f43a7899f00c61b4c36886cb0d9206b4275801f0d8200cc01586cd05b6016a031c8f30046021c03e874f005a02d404980630de61bd437581ad003e23bc2c5838880c71d3c011807d010e23cc05a809300c600b4094812706f2034c0d688ef0b160a5c1c48736812700b4393872b0e5a1bb438781a7024e007c29e86b904a6251a03ec109020e1ca2031c02d11e6008c04384af095213dc3a7899f005210d421e83c5085a0f2405a80930252049c48783150576014c16d89530672034c03e8645012a018c0d3847f11de038c2c5834b063e151a071c733052e1c9203ec71500fa1c4a069c01f00361ada05ac1410045024e0a388e50dbd021e05885fa80fb0c7c322402591e6267c01288e509e9016e01483c5085a0f2425482bb06de25e407388d8804b00d401484af078a10b41e383c909520fa416d833105760dfc1b7897903e1008e4cf83c7004a008c02d899d05b6021403e406b80d601cc09d4063878e194404982470806195a02dc023004a267c47983b509fd008e4cf802500461b1c47983c50792016c17182bb006a00a421e842d07961c140318703062a0b5405a806b0032) (ReplayFast.packedGroup 6 0xf9402d82c90f860ca43db4065844e1d7c028800d00621e7c0c381cd006e1e2c07e87bf00ca1e74090879302ae033c3e080f50abe094c1e083b10f75019603282970f6901961138051001a00c43cf8187049a077c14d4031806e1e2c11682290f021ed409781290f3a00a609f8792802f1a14211400583360b34002819f0f66001c17280c703260e1c3c54005859a068401f80a10f3a040400d853d0aca094c47785591262150424280290f3e001411382ff037602040e68017031e1edc012c3cd0479008611780de802b0b342a44007802a217408280070f91005600a885c800f001c47287e8802b001c3f4820307a2005400387e9006e008408a886305b222c4465880a80430ec442d82d5004222c440540218762216c01083a3006100564298015121a202c01283d080632534273402581c208ac09288548043001c3f4885f07620dd41d1885b129a07440128305010900561e8885300f21db42ad85850712218c2ac8563000e1fa408680bd00fe01941728379036a066c0dd8849108200c411688ad004205ec1e68857039a0c3400a407f8ab6161403f40798ab616141c485730ab2158c2a6806500f201fe023838280f3218c172885f00fe001c3f48099104e04341d880c506f201e40da88610376202c424838b10820e5c32d8399045a22b418381d5074d01e6172810d018a0de40da81bb10922104116817b024a062a032c55b0b0a250442d400787a201e416987c9000e121c16f400780f2054c42f885d076e0b4c3e4800710ae216c16a81111016019442c80f3025a1db400d8069011a020c3d2854b0a9e00d405b84b3055615fc0b7819b069a1014478886281e70c1416f406580f2054c42f83b710b603cc15484a90662250c4b9876d00ca24ea154c07910ba216c16a80ff00f9001e42d82d501fe03cc1548383000e0a7c254858710b2250c129876d090e24d216fc12d0ed90b4e0a9880b019e01e442d83cb10b9054e0a981210f91054e42f807910b60b4c3d280f90196054a169c07910b6048c4a6876d0636048424387c901f2032c16988590596217c182834512d20372169c079129a0cc41db4153810a24444a340798762218442e807910ae0b4c1e9408582461db203cc3b110c221743918419054202143e48157070e202c16c886306160b7c03c8161127e1e92042c419076203cc0a989770109054e3d2812102a6202a20cc3b110c2217442c82cd07a70e1c3e481570242202a1e8c8270133131404c815110c1026604c8167032d026604c88c681a30b34458409981aa202c0a087a501320cb442d885d05aa03443e480c90a91026606a880b02821e9406887c90192004442e80990176216c1e5c2d50a91080e47287c883031f4c3c087d50fa20c140464171892a120424a84768267239409e410f821e071413e83d102e219c2087c1c504fa023c0c0890481a70f4c0698533026613241e58087021e080a1e5c4c906d5034e069841908360f2a069c52d0a660d6c21884eb01a604b448f452d8a66263228fc0370c8d0fae27084c907d512262448446867709cc1d342cf88e20cea0ecc1d9059d090e26b8242892f115c20a84968a1b09cc32740d981b219c227fc27b1215102e205863087af0f5c30441db8052161a011c02303b50836011820c865f008c19740278046009a037c02300dd13de011898889eb008c46b4079804601e2279c0231181122e011848a8957008c3364077804601da223c023088d0d26219843b092d0b1602b809883db058c3f0410f80460e8c270861703da043c1628380866f1aec45541f58b12008c05c81f483b305440ec4325864a05740a881650f190c96255880702b21e6a140c325066d028603f80a081b31174140401381b2004a0e0c1c1069113c6346813c89df184430c864a87ab0f5430944ed89da05540a4880289db1f840a187d888c7118c276879702a61f82276c141027e1e1a26dc9911051074e16b82d503a50f9e0d1805a82ff1904030817e869f10cc28f433d82060dba18ac33d062a0d3c13642b5803a006c3b0410789b61a22081c4a506fd02d615a867280e302d4038882d0206041c3e3402d806600b43d4405980b20f9a22cc4590c7513ae1ad845b062911661288676854b1164298851280f70a9403d44c789be131c2b544c3838e25d221cc4730412148a0bac1c9044205d2218c4310872125a192c3250c2512de1a881fc83b305740b187d6814312fc050879c814b06a405281d884ab03b40788254893b06e40c3441782b205543c44415882e105429d428985121e5a167c49d059d113e22d844e8957050c0a68790893b050c0a481510fb90d46219843b09350a260ac880284830a241208828843b078410e42cf900e05543f2428b859e2252144c28b0512207a0edc35111821dd421d81db0a450f56218843909390cae19584ab105d08d61ea896f04690f8e3fb880107c61f9a24cc08709860fa2231c7d90f1e051c40141b1836205240a187da856b094431c4261806a00ec19b420d8446098415a420b8416083429d444f923a126a0fac69703e90d2e3fe815f0f7d0a0625b834a811b0b2c04640eb850203aa1e0c0ad093102d608080b4874f113c1e0416f859a05ba1acc3a706b1108e07c8914802f06ec00b41e988c607a2046c0ad011908ce2608232832f065c2114323890621441498830843f)))) (q (q (ReplayFast.packedGroup 6 0x222c3bc83cf0f69009e435873f034206a40d6884b10aa224c20780e5004d007621d81dd00dd000e00e83830a92161c2c5800309fa23bc12780e0806b06fc01a40af8512050c0a6878e81430dac1f48380813309cc4c188cf0a01024e0e5811b04d1023617f84e5074a016c1bf404d809a0012045c2d505b2225a03bc43b086602ec03b4005800a043a042c005092d020e00280d88103001418a407f800a105203cc0050419019e002820a80cb00142204063800a0d4a029c005011501460028198809f00140fc404d800a03aa01dc005056100e60028346806f00141bb4035800a23c2015c005055d00a600282f280330014176400f800a0062006c0050a7500260af87dc800b00244c0800f006a00dc002800d0ff6051c41e400d806a0014006803707621fec0b088a4801f0034014835b0be2003c1d8851e801f003c1dd8035006e0e7c2fc8395064d00a6007800d067e180448785df0982171401d8039005600dc13989190baa16f42c8802909d2018c2ff846b0896100c10381ab07f2100436080ff07c500a62ef860304a21554032400f8c0a07fc007400d801200a4027800d001e18042f885d5009a17e41ca88a10682014c2fb404d807600d403c85f7073e073a007c601009a145c302400d801200a40278601006a001401d800d0baa0bac03f85f7001e01340e6808f0386020448782b9092a019c0f98147120a06040978838809b013402882170ba208140034081807600d40de877c80ff01340288311061e259c04781fa80f30e841304053807600d4049847c809f00ec01b83a506f900a60048029009e014c237803b006a00dc2fb861305ea17e41ca834a80a7014c27185e080a700a42f1404f805200240ff8035007617d430980930ba5003e01a8005007600dc0074029801200ec01a8037000a057c007c7f90fed002612d851f0012013c1f08053074a18043028285001e00a42e885df048a17f2029c51f074a142c28f8535009f0ecc298852b0a661814301804f007600d401b8051057a243c1b7825f0bbe09cc12884db0252118a004c51f00120e942ff4009807600e423a807900fe0fe4029853108da10241fb86050bfa002448782a70676177a029c07900fe11d40268039006a01440298535084e092c18c821703ee18a203fc475007600e42be83f507e60fbc252842b0a6a146413f862880f311d403185d480cb00ec01b823f0bfd018e26f843c8053117c266800d00a20a141ef800f850a0034007805305060ab4078802906e6092202dc8e5008b247c1b7836d06f6134c04340418a4e147201fc8e5027500c61be810307e20daa014c42f00860aea012c8e506dd007e00f8319003e133c13f842f080e253a00fc3a50cd5005e02b85b2801312941b5400580a2005c3d980050f6a002401d87b9006e1e2c06580150f79002611d8780800b00c401280050f3a007c096878100721e8401b878b001e014c13a83850f3e00a40188275004a00143ce801f025a1e04091803b0f7200dc3c5804f009a014402980090b920bfc41182bf0986071c3db8007085a03041a785ca806300143ce801f025a1e0401b878b004a0bdc091803b0f72013c026805100a600c40e6800905fe0afc3db80c10bda208c261834f038e183c0034031800a1e7400f812d0f0200dc3c5802505ee00e43d0800f00a60e142e7879f0053061404782fc804b00143ce801f025a1e0400b87b300721e8401b878b009e00941c283c70f3d0096002879d003e04b43c0826f002e1ecc027804d001a014402981cd093a00243cf85a9045e09d42ee401f804a1d7c00b87b300721e8401b878b009e1e0400f879f121e0f1a010c47f0185007e0ea838480170f3418e80dc800b0014005879f003e1d7c25f801b0bd60f34028800d030e073401b878b01f600e43d0803f00421edc1ec87c30f7a068c4bd402180761ee4032801b007e0a7c11e85650a7a00c4022401f800a002c3cf8051001a061c0f08299000d002e01b878b01f600ec3dc80390f42013c028801f033a002c3db804100521e041c28021039a156406080630f7500a601b878b024e00a2020c0390f42067400f80370f1603ec01d87b9007e12fc03280410f79002e01c87a1033a00dc3c580fb00761ee401f82c900161d7c25f81d5099600c618387be8017002c3c08025802e1ecc0288254801700e43d080370f1600ec3dc804f009a01440298385039a002417f82be800b00ec3dc80390f4200dc3c5804f009a014402980f10f02001425f80af05c2001c005879f070a073406080250011002e01d87b9006e1e2c027800b00a2078418f80c1004b0bfc15f87b6800b089c01b878b01e21e0406f85590af6153427e801d01f6059c137803b0f7200e43d0800d007e0f9c3e180310f3e016c29e819f000e01e43db802500721e840cf800700761ee4006805103121a340e6875f02e200143de407987b213c202dc03b00ca1ee2018c227006e1e2c078878101be15642b1801d01f600ec3dc80390f42013c028803f033a05b41fd817d00c623bc3af83cd0f760b2449587b6802f00dc3c5803100b6005c3c04065859a1ef202dc0f10bae00c60068051044e00c43cf818700b6079c0f087b5052a001a02dc051044e0034018879f030e00e401b87a103421e2c07e803b0f7200fc3af801b00ca1e04211822b0ac21ed40ef80070156) (q (ReplayFast.packedGroup 6 0x95c1d484590e6200d40238023017e01a201ac73106aa21dc44082ff00aa0c04438805d01d60d540b4816b08e2021401a808707a900d62388085006a021c140405d8166017204ec3390181017e11080c280b3037c06840478a1a031a015c221008d0076221801c804f017c0134013921e138426481f106d603b447284fb07020e8c16d88cd014201641af8255036616ec25381e3085610dc1d983af013a1d441f5811f0576004c4ac802a81e7002c33c40f19252135200cc01909ed03ae1aa83a30779003e0ba800e81d302dc04b80e180222422019c03303e902ae40c81550ffd02260558088814f11cc05388a711b603844c640e5867202f2071c0df000503860df82e300c9031608e80c481bf09cc005890f0c85036e1aa8438818318d430f403d83a6030401e889e81b30d3c109834881af1fcc0a48834813f1ecc0af87f280fb071c04f401f803e01f206ac01f09dd034600f85e480af007c02b40cf803e1a52066c01f050d032e00f865e818f007c35040c591da26541c9826d05f20bec061c223001d030616b82d90515002e272800b0a4102f630a800b071e181a034c01f00d1029e4c2835b048d023622880408117090414880a680ef12240f5406d82f216342b7823480a7014c3f0815f0f2d01564408877060a1dda021c883102a0e2c440401f8086007c3a084cf13460efa021c4cf06de007c28a812f0776144c23382a5071a010c1d1817e8087007c0218055071a0a9428a812f0776065c27c859707460d92027c21f060621ba021c2f7003f002c29880770d3a133c1b7807700160a1430d806d121e19340c1869b0086081425e82510a5e036c0978129003e0ee419f808b02ee23440e0804f0891022e13882370ae215b42c981d70852234a03bc06d0a62002c4878319050a1854347864303060102036c00b0a5e1a4a02ec8e10872148c238852480af002c29a403f80ee00fa024c00f05660daa01bc03700ae0e7c17783b507520d7402d804880af0e7c02b83b9073e06541c8403780ae0e7c01b839080af0ea41cf803080930e7c4bb837d05ba0ee201bc1950775002e29480370cce149c295803700ae1994334800b0092239426b84d306da13bc02082a70449015e01b85290cce00dc29585270a0a19a426c84bb0c4211ec04681c30cc2252425582f1121e18dc128859b03220f0c1f68662809300940054037801601b4024852b0a5200dc2d283ad00ba015c31f83a50756139410a8507087618940458482806f0e94472803711ce09b201bc8e900da0ee401b832480db0ecc060806c8013105c0048790809301241d980bd018324240ca80d709ca262c13640bd809201b61d988dd0a360dfa024c049017a0e9403688e5120501b606083a5017a0124295890301aa0eb4061863f00d9030e13e8691079203da036c3a511be149c29580bd00920844036840b0c1e01b41958323072a0e741eb8359087e18b2060c0bd009202ba05ec3a50c7e02f41dc80370b5e11e44b840bd8c7e0eb43a940a784820a34149884c80930124294825680db01b40b281510f2901b63d1814d10490126024827b01e203a2029c14d095d012610d84d7116e14ac1b8852904f218942198263039203c408c821b09fe04f412e8337037201b40248053014d02ee02b85a4816b02d43c78813029e200a05ac0b50f2e05143d840b58282056c41840b38dba07bc483820909e62382020c683008225f433e40418d060e9434180410a52137431140418d0619fc02086810976243c31e891904a216f42c8855508ca19ea020c67f0d0611fc293804105ee19ec20e863d04ae0ffc08940b184da04ac13240a99202023c23440a78312090a039c95f00e624fc1be40a580b600c204ac16302ca05743c1408b816a0e7422c407d84e614d4001407990d21fac0b087a680ef0654099406b837e0f144c6820f00ca023c171898480d30a1c2778002808f12d403c4033866600ca013c4d3004d0076219801c807b0b340454037888601da019c0b9065d009e15b807f0ae9002e1d280948007000c3fa800b0f9e032c07c80dd0aa61574211400b801600cc00580271116000c3fa815707622242013c88d05aa000c3fa80ff006e205c44780270ef20c14056807d126500de090800a8067048440b4027825a002e005883700061fd41df803312be009a019c00309a1009e09f8816801720dc0a580038016000c1dd400b8016065440b400b8006223c448888d001623943e7400b81b624342ad80450ae60bfc1cb40038006002c0138779015a02f2013c3751112009c4438003015221ac05d812d102e1f3c446888f02160c8405e4027800602a443580bb001604b440b87cf019a22340138855121a156c2c2810d0762222c05383890f6a224c1718420804f1f3c01e8047014a02cc3da888b00d60cb44b9400b911a000c01b8779025a02ec40b87cf019a02a4435810b06ea222401982cd0a8206a40d2802710aa211c443800b043900de01b8375111100de05480c10176205c03480a910d6000c08681a9035a009c42a8893016200dc44540c1911a0b34019801b01c621aa05ec3b1111502ee0ca800281630b44443402790d606940138846814704240ed8382800702a44728375111220dc051886b0f9e223416688370212000a054c0a91196205a054c8e50f9e22341ba80d11111028e05880a90146) (ReplayFast.packedGroup 6 0x2600a8013001a089c00f85b5044e00340098015003e241c3a380110012008e47289090269007e08e8257003e025403d8032803f047412b801d803a019c0ca83b8803b1ec40af814d0fe2065441840158006004c0068227023a095c0078109013602340198005038e25ac00582630b4a09cc03c400b80160252009c003001a003c05f8013002a0034113811d04ae003c0198003017e142400280f10042007402780ef11c203aa00ec509023200740148929024a0ee200ec00301e202fc19a84470106021a00ac003017e0034113811d04ae00cc2848005132a0054134826d01e2088c01580210052020c2888335010e23840274015800600cc007800d088a072c08481c7008602e404b40138866110c222810909ea010a006c00d00060ed402e8014801b000c006804700b2089c08e825700260ebc2d9801e8027000c006805d008e0164113811d04ae16cc02d8902801b000c02c8227023a095c00683b50762007c4b980e1013d00360018059044e047412b800d03b2239414780b4801b000c02e8047044e095c1d7802311ca04dc09a801d004e003418485090025009e113825703ca065a011c227023a095c276401381ba065a007c00301a600d4046800300260e6c007802f01fa036c03283bb018e0ee2007c00300260e6c06f83f90132260c01085ad00ba14dc0728599001e023c1db80d10089004e06f83f90026009c4c185ad0a6e008a009c3f9006e03cc00985c30041009e001803701e60fe400980210092009c06880a700d5012606f802381ca16640078022804f000c25080130042017406f8251097a16fc2de853f0ade08c40bb80a9004d004e06f83950132127c009404581fe008a01cc00301ed002e005806e806b002c3494033801619aa017c00b020d009600586428047002c34d40138a1e23241744003921e002c3358003001f00e40074003817a023406f800300ae132400585090c4e071c32184c1123216f406286790026046c1f58219044201b402480408027130413682690432239c4d1806d11ca01042e180130361003e0078004800700d40014013872a0082007c4c909c20134012800f0026131c1bf83a301410086005866e801f132427083fc800f000400788f70b2e255406a80070115003e00086dd01aa04e4003c48f130e01d413440018002001c01f8907124a2382003c257023a00040228007001e20c40a487f0801f035428182570002202408d800f0116030c019400f927a0efa003c05701ad000606a88090242065400083b3067900064a6831b04ae048408e8123056a065406a8119023605a405b80230fe61f3401784b9000e01840cd80730eee220402a8877000202b4438804b05ae0b2c442887306ae06d4150800e800f1ddc18d816900ca018c01082c700aa21dc2438007068a0f6c0444069905e05243f7404380b2044a018c5a500a50056018801501a6001200ac03100d2243c00a807d02d6034c1d880f9008603641348123024200fc03f4043838e095c2ca887b10ee0b54021826b086a2394473407d813a01f44a68268813b000c0698022802b01a409780d3121e03e403f83751212095c2ca80c90f9a21ec00a887280d301a41db4031921e00c41d8806980b20292018c06901f20444314400d819a0da2004c1d9013e13ec00481d9016e02740b4805706fa040c018836b067a233405f82c1025a03dc00682ba813f0ed404ec0ab02ba104a03bc0e9038e01da04ac7b102b2204a03fc91f06da0e04150859e80130254004407b80ce01dc0b281510f2d01de0ca89611211019e0b281630f0d01160a881ec808721ec0ca81210fe60e1c3e6401f8f66027c0ac814d102a065441a4005921e096400f8039000a09f40e2804500f6049c0768077021e010c033407b91ce19c203bc11b016609f40e285090242049c07683bf021e01dc03380d1054601ec173404580b20e8c1dc81210089007e13e800b00fe007c046c00b019d01fe03f827d00ae038a03fc00b019501be317839d006e18ca01ac1cd040a001c01a826f023a0734102800700de1dac00580cf013a170429c829d0292050c3f985a5102900d6037876b0c2d009e04680bc801b009c041807f001a0f740db803480930dbc07380488077024c494811f044600ea08fc46112f224a41338119007504760058594822f114c4cc402380461362053c0a709b1006600c84d881b3036426c4115896e136203bc07709b1007e23f801e804f009c26c406b80d61362069c0d309b1044e16784d8822310e426c410f884a1362086c94b09b101fe03f84d88217113c26c410986a21362082c1fd09b1040624c84d8805700ac26c406780ce136207fc1e909b103f616184d881f70c5c26c40f992fa136207bc77509b103d646d84d881e313cc26c40eb92ba136206ec48b09b1015e23f805681b7104426c40d189261362063c49109b1030e24684d8818311cc26c40bf88e21362059c45d09b1021622d84d88107115c26c406f88fe107a02ec35b09b101661aa84d8808f0d8c26c404386c2136201ac49b09b1008e01180db075a020c31440238046095c02c803506aa21dc440850300d2011c18d847f06861604129805d00861dda02ec26f011208e400380f11089010e2c1855706aa11c402e80eb02d6048c096806f008620543e6831306ea045c25c80dc808f02fc25680688047))) (q (ReplayFast.packedGroup 4 0x1b7405740118066031404684c1000a02f422a80f304de00241cd800d044e047412b800f072a045c43a887f0b6e0b5c2c782e909460d9c119854910f1002e00180850072042c040875312d6049401840018016000c01981c7018200140068227023a095c007826f04d21d54494809300020464258805f020a080400c896302e6008402782a10219002e0018033038e0304002850900120034113811d04ae003c005801105fe02144bc80f101ea03ec028859b03ea0ecc058826d035e1134029801302520dd400d8071005a00f400a8945029a152c0d3840c802b1e5c3d680a30efd004600580210022004c00a801d0f5e007c03488e5026a0e8c00b85a4803f00743d7812500ee20440aa87ee803b05640a68811024a20ba00ac305002a1eac0ac814d101e04944154015803a20ac0a18149101e00543f6401d876621da009c0130eb600743b38077101a05543b1401d828605243b28763002b046c2d283a30589004e0ac814d11661d9a008c8e1025604c4057400b8006071c13489290126219c432811900320084182876f11c2258c082400980060034113811d04ae003c00980090022045400e800a8023000c00a800f001a00240098227023a095c483810b0042013c080801f12e60044011837c803f07644728134802b004c006894d0771) (q (ReplayFast.packedGroup 2 0x1c182876e8013004417f80330016024c0028009001a089c08e825702d60ecc0488054802300cc0028227001624a400680210076063408e8257017a023413b884302f20102007c00b006600140068227023a095c43280bd04ee0232005c001006600140068227023a095c00780110042002c09581310027) (ReplayFast.packedGroup 1 0x243c012800301a6089c01980050002002c049800f0022002417f811d04ae001c4708091002602ec0294007823a095c01f805300d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13994 : (runProg 6 (evenMask 217) (s13994,get4 s13994 0) p13994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h91 h96 h106 h107 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s13994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7292 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1181 u95 95),Z2672,(R Z4720 u63 63)⟩,⟨⟨(R Z249 u14 14),(R (R Z7729 u64 64) u110 110),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u78 Z1543 78),Z2878,(R (R Z5497 u27 27) u91 91)⟩,⟨(R u4 Z557 4),Z1935,(R u57 (R u53 Z3122 53) 57),Z6322⟩,⟨Z897,(R (R u107 (R Z2239 u105 105) 107) u108 108),Z3690,(R Z6900 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7424,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u121 Z1279 121),Z2715,(R (R (R (R Z5208 u23 23) u27 27) u29 29) u91 91)⟩,⟨⟨(R u4 Z335 4),(R (R Z7839 u64 64) u110 110),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u65 Z1689 65),(R u57 Z2922 57),Z5685⟩,⟨(R u78 Z679 78),Z1986,(R Z3260 u95 95),Z6486⟩,⟨(R u4 Z978 4),(R u112 Z2429 112),Z3827,(R Z6970 u64 64)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z7511 u64 64),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1335,(R u117 Z2749 117),(R (R Z5325 u27 27) u91 91)⟩,⟨(R u68 Z373 68),(R u107 Z1796 107),(R u57 Z2953 57),(R Z6028 u64 64)⟩,⟨(R u15 Z707 15),Z2033,Z3355,(R Z6628 u64 64)⟩,⟨(R u68 Z1016 68),(R u57 (R u53 Z2512 53) 57),Z3879,(R Z7035 u64 64)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7686 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1478,(R u117 Z2785 117),(R (R (R Z5419 u27 27) u29 29) u91 91)⟩,⟨(R (R Z466 u14 14) u42 42),(R u68 Z1857 68),(R u121 (R u107 Z3028 107) 121),Z6174⟩,⟨(R u15 Z723 15),(R u112 Z2073 112),Z3427,Z6737⟩,⟨Z1114,Z2613,(R (R Z4324 u27 27) u91 91),Z7191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7332,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1212,Z2693,(R Z5061 u23 23)⟩,⟨⟨(R Z254 u14 14),(R Z7753 u64 64),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u32 (R u31 Z1607 31) 32),Z2894,(R (R (R Z5502 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z564 4),Z1954,(R u121 (R u117 Z3149 117) 121),Z6342⟩,⟨Z913,(R (R Z2268 u42 42) u48 48),Z3727,Z6914⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7434,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1299,(R u53 Z2729 53),(R (R (R Z5234 u23 23) u29 29) u63 63)⟩,⟨(R u4 Z345 4),(R Z1734 u42 42),(R u121 Z2932 121),Z5860⟩,⟨(R u78 Z684 78),Z2009,(R u112 Z3296 112),(R Z6514 u108 108)⟩,⟨(R u4 Z987 4),(R u107 Z2438 107),Z3854,Z6985⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7577 u64 64),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1339,(R u53 Z2754 53),(R Z5337 u29 29)⟩,⟨Z387,(R u4 Z1822 4),(R u121 (R u106 Z2975 106) 121),Z6046⟩,⟨(R u31 (R u15 Z711 15) 31),(R Z2054 u48 48),Z3373,(R Z6654 u108 108)⟩,⟨(R u117 Z1067 117),(R u121 (R u117 Z2550 117) 121),(R Z4136 u29 29),(R Z7117 u64 64)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7694,(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1497 u95 95),(R u117 Z2789 117),(R (R (R Z5429 u27 27) u29 29) u91 91)⟩,⟨(R u106 Z476 106),(R u53 Z1879 53),Z3052,Z6234⟩,⟨(R u112 (R u78 Z797 78) 112),(R u106 Z2182 106),Z3505,Z6787⟩,⟨Z1125,Z2646,(R Z4398 u29 29),(R Z7237 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7349 u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1230 u96 96),Z2699,(R Z5074 u29 29)⟩,⟨⟨Z277,(R Z7767 u64 64),Z277,Z277⟩,(R u32 (R u31 Z1612 31) 32),Z2902,(R (R Z5506 u27 27) u91 91)⟩,⟨(R u68 Z583 68),(R Z1972 u110 110),Z3183,Z6362⟩,⟨Z917,(R (R Z2344 u105 105) u110 110),Z3749,Z6929⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7441,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1310,(R u117 Z2740 117),(R Z5288 u23 23)⟩,⟨(R u4 Z352 4),Z1744,(R u121 Z2938 121),(R Z5867 u63 63)⟩,⟨(R u78 Z692 78),Z2021,(R u112 Z3304 112),(R Z6532 u64 64)⟩,⟨(R u68 Z1002 68),(R u112 Z2489 112),Z3861,Z6989⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7640,(R u68 Z162 68),(R u68 Z162 68)⟩,(R u32 Z1407 32),(R u53 Z2760 53),Z5403⟩,⟨(R u65 Z415 65),(R u4 Z1831 4),(R u121 Z2979 121),(R Z6082 u108 108)⟩,⟨(R u31 (R u15 Z715 15) 31),Z2059,Z3382,(R (R Z6686 u64 64) u108 108)⟩,⟨Z1088,Z2581,(R Z4188 u63 63),(R Z7157 u64 64)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7711 u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 Z1511 32),(R u117 Z2835 117),(R (R Z5460 u27 27) u91 91)⟩,⟨(R u106 (R u78 Z485 78) 106),(R u117 Z1907 117),(R Z3099 u108 108),Z6270⟩,⟨(R u65 Z845 65),(R (R u106 (R Z2186 u105 105) 106) u108 108),Z3568,Z6831⟩,⟨Z1161,Z2661,(R Z4512 u63 63),Z7245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7396 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1235,Z2709,(R Z5113 u29 29)⟩,⟨⟨(R Z329 u79 79),(R Z7822 u64 64),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 Z1620 32),Z2907,(R Z5575 u29 29)⟩,⟨(R u78 Z631 78),(R Z1976 u110 110),(R Z3209 u110 110),Z6394⟩,⟨(R Z967 u91 91),(R (R (R Z2371 u14 14) u42 42) u48 48),Z3780,Z6940⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7473 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1325,(R u117 Z2744 117),(R (R Z5316 u27 27) u91 91)⟩,⟨(R u68 Z366 68),(R u106 Z1755 106),(R u121 (R Z2945 u105 105) 121),Z5986⟩,⟨(R (R u78 Z702 78) u110 110),Z2026,Z3339,(R Z6554 u110 110)⟩,⟨(R u68 Z1010 68),(R u112 (R (R Z2502 u108 108) u110 110) 112),Z3874,(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7672 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1443 u91 91) u96 96),(R u117 Z2781 117),Z5409⟩,⟨(R u65 Z430 65),(R u4 Z1838 4),Z2999,Z6110⟩,⟨(R u31 (R u15 Z719 15) 31),(R u112 Z2067 112),Z3417,Z6716⟩,⟨Z1103,Z2602,(R Z4260 u29 29),Z7177⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7723 u108 108) u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1531,(R u117 Z2846 117),(R (R (R Z5487 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z548 4),(R u117 Z1914 117),(R Z3103 u108 108),Z6298⟩,⟨Z882,(R u107 Z2235 107),Z3635,(R Z6847 u64 64)⟩,⟨(R Z1177 u95 95),Z2666,(R Z4648 u63 63),(R Z7282 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7296,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2677,(R Z4728 u63 63)⟩,⟨⟨(R Z250 u14 14),(R Z7731 u64 64),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u78 Z1545 78),(R Z2880 u64 64),(R (R (R Z5498 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z560 4),Z1937,(R u121 (R u117 Z3136 117) 121),Z6326⟩,⟨Z901,(R (R (R Z2264 u42 42) u43 43) u48 48),Z3691,Z6901⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7430 u110 110),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u121 Z1280 121),Z2716,(R (R (R Z5216 u23 23) u27 27) u91 91)⟩,⟨⟨(R u4 Z339 4),(R Z7841 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u65 Z1692 65),(R u57 Z2928 57),Z5854⟩,⟨(R u78 Z680 78),Z1995,(R Z3261 u95 95),(R Z6492 u64 64)⟩,⟨(R u4 Z980 4),(R u112 (R u107 Z2432 107) 112),Z3828,Z6979⟩⟩,⟨⟨⟨(R u4 Z147 4),Z7512,(R u4 Z147 4),(R u4 Z147 4)⟩,Z1336,(R u117 Z2750 117),(R (R (R Z5326 u27 27) u63 63) u91 91)⟩,⟨(R u68 Z377 68),(R u107 Z1799 107),(R u57 Z2955 57),Z6034⟩,⟨(R u31 (R u15 Z708 15) 31),(R Z2051 u48 48),Z3357,(R Z6634 u108 108)⟩,⟨(R u117 Z1053 117),(R u57 (R u53 Z2518 53) 57),Z3881,(R Z7036 u64 64)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7687 u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1481,(R u117 Z2786 117),(R (R (R Z5426 u27 27) u29 29) u91 91)⟩,⟨(R u106 Z470 106),(R u68 Z1860 68),(R u121 Z3036 121),Z6206⟩,⟨(R u31 (R u15 Z724 15) 31),(R u112 Z2076 112),Z3493,Z6753⟩,⟨Z1115,Z2623,(R (R Z4328 u27 27) u91 91),(R Z7198 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7342 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1221,Z2694,(R Z5062 u23 23)⟩,⟨⟨(R u78 Z263 78),(R Z7758 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,(R u32 (R u31 Z1608 31) 32),Z2895,(R (R Z5503 u27 27) u91 91)⟩,⟨(R u4 Z566 4),Z1962,Z3158,(R Z6346 u64 64)⟩,⟨Z914,Z2299,Z3729,(R Z6916 u64 64)⟩⟩,⟨⟨⟨Z88,Z7438,Z88,Z88⟩,Z1300,(R u117 Z2737 117),(R Z5254 u23 23)⟩,⟨(R u4 Z346 4),Z1735,(R u121 Z2934 121),(R Z5861 u63 63)⟩,⟨(R u78 Z686 78),Z2010,(R u112 Z3298 112),(R Z6518 u110 110)⟩,⟨(R u4 Z989 4),(R u107 Z2439 107),Z3858,Z6986⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7596 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1340,(R u53 Z2755 53),(R Z5338 u29 29)⟩,⟨(R u1 Z389 1),(R u4 Z1825 4),(R u121 Z2976 121),Z6058⟩,⟨(R u15 Z712 15),(R Z2055 u48 48),Z3375,Z6666⟩,⟨(R u117 Z1069 117),(R u121 (R u117 Z2551 117) 121),Z4176,(R Z7123 u108 108)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7696 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1498,(R u53 Z2807 53),(R (R (R (R Z5430 u27 27) u29 29) u63 63) u91 91)⟩,⟨(R u78 Z478 78),(R u117 Z1900 117),Z3072,Z6238⟩,⟨(R u112 (R u78 Z799 78) 112),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),Z3506,(R Z6805 u64 64)⟩,⟨Z1126,Z2649,(R Z4400 u29 29),Z7238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7350,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1232 u96 96),Z2703,(R (R Z5098 u27 27) u91 91)⟩,⟨⟨Z281,(R Z7768 u64 64),Z281,Z281⟩,(R u32 (R u31 Z1614 31) 32),Z2903,(R (R (R Z5507 u27 27) u63 63) u91 91)⟩,⟨(R u68 Z586 68),Z1973,(R Z3205 u110 110),Z6374⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2346 u105 105) u110 110),Z3756,(R Z6931 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7442,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1311,(R u117 Z2741 117),(R (R Z5291 u23 23) u63 63)⟩,⟨(R u4 Z353 4),(R u106 Z1746 106),(R u121 Z2939 121),Z5966⟩,⟨(R u78 Z695 78),Z2023,(R u112 Z3307 112),Z6542⟩,⟨(R u68 Z1004 68),(R u112 Z2490 112),Z3866,(R Z6991 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7642 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1436,(R u53 Z2761 53),Z5404⟩,⟨(R u65 Z418 65),(R u4 Z1833 4),(R u121 (R u106 Z2980 106) 121),Z6094⟩,⟨(R u15 Z716 15),(R u112 Z2061 112),Z3412,(R (R Z6688 u64 64) u108 108)⟩,⟨Z1090,Z2582,(R Z4248 u23 23),(R Z7162 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7717 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 Z1513 32),(R u117 Z2836 117),(R (R Z5461 u27 27) u91 91)⟩,⟨Z493,(R u117 Z1909 117),Z3100,(R Z6274 u108 108)⟩,⟨(R u65 Z851 65),(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3613,Z6833⟩,⟨Z1162,Z2662,Z4532,(R Z7247 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7400,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u121 Z1268 121),Z2710,(R (R Z5114 u29 29) u63 63)⟩,⟨⟨Z330,(R Z7825 u108 108),Z330,Z330⟩,(R u32 Z1623 32),Z2908,(R (R Z5576 u29 29) u63 63)⟩,⟨(R u78 Z633 78),Z1977,Z3242,(R Z6398 u64 64)⟩,⟨Z970,Z2401,Z3784,Z6943⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7478 u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1326,(R u117 Z2745 117),(R (R Z5319 u27 27) u91 91)⟩,⟨(R u68 Z367 68),Z1761,(R u57 Z2947 57),Z5990⟩,⟨(R (R u78 Z703 78) u110 110),Z2027,Z3351,Z6562⟩,⟨(R u68 Z1012 68),(R u112 (R (R Z2503 u108 108) u110 110) 112),Z3875,(R Z7026 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7677 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1444 u91 91),(R u117 Z2782 117),Z5412⟩,⟨Z440,(R u68 Z1848 68),(R u57 Z3001 57),Z6142⟩,⟨(R u15 Z720 15),(R u112 Z2070 112),Z3420,Z6720⟩,⟨Z1105,Z2607,Z4303,(R Z7184 u110 110)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7726 u64 64) u108 108),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u78 Z1532 78),(R u117 Z2847 117),(R (R Z5494 u27 27) u91 91)⟩,⟨(R u4 Z551 4),(R u117 Z1917 117),(R Z3104 u108 108),Z6302⟩,⟨Z885,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z3637,(R Z6868 u64 64)⟩,⟨Z1178,Z2667,Z4683,(R (R Z7286 u64 64) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7303 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u32 Z1197 32),Z2684,(R Z4732 u63 63)⟩,⟨⟨Z251,(R Z7732 u64 64),Z251,Z251⟩,(R u78 Z1546 78),(R Z2881 u64 64),(R (R Z5499 u27 27) u91 91)⟩,⟨(R u4 Z561 4),Z1939,(R u121 (R u117 Z3142 117) 121),(R Z6330 u108 108)⟩,⟨Z908,(R (R Z2266 u42 42) u43 43),Z3696,Z6902⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7431,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1282 u91 91),Z2717,(R (R (R Z5218 u23 23) u27 27) u91 91)⟩,⟨⟨(R u4 Z340 4),(R (R Z7847 u64 64) u108 108),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u65 Z1698 65),(R u121 Z2930 121),(R Z5856 u63 63)⟩,⟨(R u78 Z681 78),Z2005,(R Z3263 u95 95),Z6506⟩,⟨(R u4 Z984 4),(R u112 (R u107 Z2433 107) 112),Z3829,(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7521 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1337,(R u117 Z2751 117),(R Z5329 u29 29)⟩,⟨(R u68 Z378 68),Z1814,(R u121 Z2973 121),Z6038⟩,⟨(R u15 Z709 15),(R Z2052 u48 48),Z3359,Z6646⟩,⟨(R u117 Z1058 117),(R u121 (R u117 Z2538 117) 121),(R Z3970 u63 63),Z7071⟩⟩,⟨⟨⟨Z175,Z7691,Z175,Z175⟩,(R Z1495 u95 95),(R u117 Z2787 117),(R (R (R Z5427 u27 27) u29 29) u91 91)⟩,⟨(R u78 Z472 78),(R u68 Z1863 68),(R u121 (R u107 Z3037 107) 121),Z6210⟩,⟨(R u31 (R u15 Z725 15) 31),Z2079,Z3498,Z6768⟩,⟨Z1116,Z2635,(R (R Z4359 u27 27) u91 91),Z7199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7343,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,Z2697,(R Z5065 u23 23)⟩,⟨⟨(R u78 Z269 78),(R (R Z7762 u64 64) u108 108),(R u78 Z269 78),(R u78 Z269 78)⟩,(R u32 (R u31 Z1609 31) 32),Z2900,(R (R Z5504 u27 27) u91 91)⟩,⟨(R u68 Z577 68),Z1963,(R Z3180 u64 64),(R Z6348 u64 64)⟩,⟨Z915,Z2316,Z3732,Z6917⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7439 u108 108),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1302,(R u117 Z2738 117),(R Z5264 u23 23)⟩,⟨(R u4 Z347 4),(R Z1736 u42 42),(R u121 Z2935 121),(R Z5865 u63 63)⟩,⟨(R u78 Z689 78),Z2012,Z3301,Z6526⟩,⟨(R u4 Z990 4),(R u107 Z2444 107),Z3859,(R Z6987 u108 108)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7633,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1394,(R u53 Z2757 53),(R (R Z5339 u29 29) u63 63)⟩,⟨(R u1 Z392 1),(R u4 Z1827 4),(R u121 Z2977 121),Z6074⟩,⟨(R u31 (R u15 Z713 15) 31),(R Z2056 u48 48),Z3376,(R Z6672 u64 64)⟩,⟨Z1076,Z2560,Z4179,(R Z7127 u64 64)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7706,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1499 u95 95),(R u117 Z2833 117),(R (R Z5450 u27 27) u91 91)⟩,⟨(R u106 (R u78 Z479 78) 106),(R u117 Z1903 117),(R Z3074 u64 64),Z6250⟩,⟨(R u1 Z814 1),(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),Z3531,(R Z6828 u64 64)⟩,⟨Z1127,Z2659,(R Z4416 u29 29),Z7242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7352 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1233 u96 96),Z2704,(R (R (R Z5101 u27 27) u63 63) u91 91)⟩,⟨⟨(R Z304 u23 23),(R Z7818 u108 108),(R Z304 u23 23),(R Z304 u23 23)⟩,(R u32 Z1617 32),Z2904,(R (R (R Z5508 u27 27) u63 63) u91 91)⟩,⟨(R u68 Z589 68),(R Z1974 u110 110),(R Z3207 u110 110),Z6378⟩,⟨(R Z940 u23 23),Z2356,Z3776,Z6934⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7443 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1313,(R u117 Z2742 117),(R Z5308 u23 23)⟩,⟨(R u68 Z361 68),(R u106 Z1749 106),(R u121 Z2941 121),Z5970⟩,⟨(R (R u78 Z700 78) u110 110),Z2024,(R Z3312 u96 96),Z6546⟩,⟨(R u68 Z1006 68),(R u112 Z2500 112),Z3868,(R Z7000 u64 64)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7651 u64 64),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1441 u91 91) u96 96),(R u53 Z2762 53),Z5405⟩,⟨(R u65 Z424 65),(R u4 Z1836 4),(R u121 Z2981 121),(R Z6098 u64 64)⟩,⟨(R u31 (R u15 Z717 15) 31),(R u112 Z2064 112),Z3413,(R (R Z6700 u64 64) u110 110)⟩,⟨Z1093,Z2585,(R (R Z4252 u23 23) u63 63),(R (R Z7169 u64 64) u110 110)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7719 u110 110),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 Z1515 32),(R u117 Z2843 117),(R (R Z5484 u27 27) u91 91)⟩,⟨(R (R Z517 u27 27) u43 43),(R u117 Z1911 117),(R Z3101 u108 108),Z6286⟩,⟨Z859,(R u107 Z2233 107),Z3619,(R Z6835 u110 110)⟩,⟨Z1165,Z2663,Z4548,(R Z7256 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7409,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u121 Z1270 121),Z2713,Z5183⟩,⟨⟨(R Z332 u79 79),(R Z7831 u64 64),(R Z332 u79 79),(R Z332 u79 79)⟩,(R (R u32 Z1632 32) u64 64),Z2909,(R (R Z5583 u29 29) u63 63)⟩,⟨(R u78 Z635 78),Z1982,Z3258,(R Z6430 u108 108)⟩,⟨(R u4 Z973 4),(R u15 Z2416 15),Z3797,(R Z6945 u64 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z7482 u64 64) u108 108),(R u4 Z144 4),(R u4 Z144 4)⟩,Z1328,(R u117 Z2747 117),(R (R Z5321 u27 27) u91 91)⟩,⟨(R u68 Z371 68),Z1765,(R u57 Z2950 57),Z6002⟩,⟨(R (R u78 Z704 78) u110 110),Z2028,Z3352,(R Z6566 u64 64)⟩,⟨(R u68 Z1013 68),(R u112 (R Z2504 u110 110) 112),Z3876,(R (R Z7030 u64 64) u108 108)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7681 u64 64) u108 108),(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1445 u91 91) u96 96),(R u117 Z2783 117),(R Z5416 u63 63)⟩,⟨(R (R Z462 u14 14) u42 42),(R u68 Z1851 68),(R u121 Z3026 121),Z6162⟩,⟨(R u31 (R u15 Z721 15) 31),(R u112 Z2071 112),Z3422,Z6725⟩,⟨Z1110,Z2608,Z4308,Z7185⟩⟩,⟨⟨⟨Z225,(R Z7727 u110 110),Z225,Z225⟩,(R u78 Z1534 78),(R u117 Z2848 117),(R (R Z5495 u27 27) u91 91)⟩,⟨(R u4 Z554 4),Z1919,Z3105,Z6306⟩,⟨Z888,(R (R u107 (R Z2237 u105 105) 107) u108 108),Z3641,(R Z6873 u64 64)⟩,⟨(R Z1179 u95 95),Z2668,(R Z4692 u63 63),(R (R Z7289 u64 64) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7304,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1202 32),Z2690,(R (R (R Z5058 u23 23) u27 27) u91 91)⟩,⟨⟨(R Z253 u14 14),(R Z7747 u64 64),(R Z253 u14 14),(R Z253 u14 14)⟩,(R Z1548 u96 96),(R Z2883 u64 64),(R (R Z5500 u27 27) u91 91)⟩,⟨(R u4 Z563 4),Z1942,(R u121 (R u117 Z3148 117) 121),(R Z6334 u110 110)⟩,⟨Z911,(R (R Z2267 u43 43) u48 48),Z3726,Z6906⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7433 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1288,Z2718,(R (R (R (R Z5221 u23 23) u27 27) u63 63) u91 91)⟩,⟨(R u4 Z341 4),Z1712,(R u121 Z2931 121),(R Z5859 u63 63)⟩,⟨(R u78 Z683 78),Z2008,(R u112 Z3293 112),Z6510⟩,⟨(R u4 Z986 4),(R u112 Z2435 112),Z3830,Z6982⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7530 u64 64),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1338,(R u117 Z2752 117),(R Z5334 u29 29)⟩,⟨(R u68 Z379 68),Z1818,(R u121 Z2974 121),Z6042⟩,⟨(R u15 Z710 15),Z2053,Z3372,(R Z6652 u64 64)⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z2544 117) 121),(R Z4124 u23 23),(R Z7077 u108 108)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7693 u110 110),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1496 u95 95),(R u117 Z2788 117),(R (R (R Z5428 u27 27) u29 29) u91 91)⟩,⟨(R u106 (R u78 Z473 78) 106),(R Z1865 u108 108),(R u121 (R u107 Z3039 107) 121),(R Z6214 u108 108)⟩,⟨Z758,(R u57 Z2102 57),Z3501,Z6782⟩,⟨Z1119,Z2645,(R (R (R Z4368 u27 27) u63 63) u91 91),(R Z7226 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7347,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1229 u96 96),Z2698,(R Z5071 u23 23)⟩,⟨⟨(R u78 Z274 78),(R (R Z7765 u64 64) u110 110),(R u78 Z274 78),(R u78 Z274 78)⟩,(R u32 (R u31 Z1611 31) 32),Z2901,(R (R (R Z5505 u27 27) u63 63) u91 91)⟩,⟨(R u68 Z580 68),(R Z1971 u110 110),(R Z3182 u64 64),Z6358⟩,⟨Z916,(R (R Z2342 u105 105) u110 110),Z3733,Z6921⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7440 u110 110),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1305,(R u117 Z2739 117),(R (R Z5267 u23 23) u63 63)⟩,⟨(R u4 Z351 4),(R u106 Z1743 106),(R u121 Z2936 121),Z5866⟩,⟨(R u78 Z690 78),Z2018,(R u112 Z3302 112),(R Z6530 u64 64)⟩,⟨(R u68 Z999 68),(R u112 Z2488 112),Z3860,(R Z6988 u110 110)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7639 u110 110),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u32 Z1405 32),(R u53 Z2758 53),Z5355⟩,⟨(R u1 Z398 1),(R u4 Z1828 4),(R u121 (R u106 Z2978 106) 121),Z6078⟩,⟨(R u15 Z714 15),(R u112 Z2058 112),Z3380,(R Z6682 u108 108)⟩,⟨Z1087,Z2576,Z4184,(R Z7136 u64 64)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7708 u110 110),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1500,(R u117 Z2834 117),(R (R (R Z5453 u27 27) u63 63) u91 91)⟩,⟨(R u106 Z482 106),(R u117 Z1905 117),Z3096,Z6266⟩,⟨(R u65 Z840 65),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),Z3566,Z6829⟩,⟨Z1158,Z2660,Z4490,(R Z7244 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7361 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1234 u96 96),Z2705,(R Z5109 u29 29)⟩,⟨⟨(R Z328 u79 79),Z7821,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 Z1618 32),Z2906,(R Z5526 u29 29)⟩,⟨(R u15 Z612 15),(R Z1975 u110 110),(R Z3208 u110 110),(R Z6382 u108 108)⟩,⟨Z966,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3778,Z6935⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7452 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1314,(R u117 Z2743 117),(R (R (R Z5313 u27 27) u29 29) u91 91)⟩,⟨(R u68 Z365 68),(R u106 Z1752 106),(R u121 Z2943 121),Z5974⟩,⟨(R (R u78 Z701 78) u110 110),Z2025,Z3331,(R Z6550 u108 108)⟩,⟨(R u68 Z1008 68),(R u112 (R (R Z2501 u108 108) u110 110) 112),Z3873,(R Z7015 u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7666 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1442 u91 91) u96 96),(R u117 Z2780 117),Z5408⟩,⟨(R u65 Z427 65),(R u4 Z1837 4),(R u121 (R u106 Z2982 106) 121),(R Z6100 u64 64)⟩,⟨(R u15 Z718 15),(R u112 Z2065 112),Z3415,(R Z6710 u64 64)⟩,⟨Z1098,Z2598,(R (R Z4256 u27 27) u91 91),Z7173⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7722 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1518,(R u117 Z2845 117),(R (R Z5485 u27 27) u91 91)⟩,⟨(R (R Z540 u79 79) u91 91),(R u117 Z1913 117),(R Z3102 u108 108),Z6294⟩,⟨Z864,(R u107 Z2234 107),Z3633,(R Z6838 u64 64)⟩,⟨(R Z1176 u95 95),Z2665,(R Z4552 u63 63),(R Z7277 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7423,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u121 Z1271 121),Z2714,(R Z5205 u23 23)⟩,⟨⟨(R Z333 u79 79),(R Z7835 u108 108),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u1 Z1663 1),(R u57 Z2921 57),(R (R Z5586 u29 29) u63 63)⟩,⟨(R Z651 u79 79),Z1984,(R Z3259 u95 95),Z6454⟩,⟨(R u4 Z976 4),(R u112 (R u107 Z2428 107) 112),Z3823,(R Z6958 u64 64)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z7485 u64 64) u110 110),(R u4 Z145 4),(R u4 Z145 4)⟩,Z1331,(R u117 Z2748 117),(R (R Z5323 u27 27) u91 91)⟩,⟨(R u68 Z372 68),(R Z1790 u43 43),(R u57 Z2951 57),Z6018⟩,⟨(R u15 Z706 15),Z2030,Z3353,(R Z6568 u64 64)⟩,⟨(R u68 Z1015 68),(R u112 (R (R Z2506 u108 108) u110 110) 112),Z3877,(R (R Z7033 u64 64) u110 110)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7684 u64 64) u110 110),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1446 u96 96),(R u117 Z2784 117),(R Z5417 u63 63)⟩,⟨(R Z464 u42 42),(R u68 Z1854 68),(R u121 Z3027 121),Z6170⟩,⟨(R u31 (R u15 Z722 15) 31),Z2072,Z3424,(R Z6730 u64 64)⟩,⟨Z1113,Z2611,(R Z4312 u63 63),(R Z7187 u64 64)⟩⟩,⟨⟨⟨Z228,(R Z7728 u110 110),Z228,Z228⟩,(R u78 Z1536 78),Z2859,(R (R Z5496 u27 27) u91 91)⟩,⟨(R u4 Z555 4),Z1924,(R u57 (R u53 Z3110 53) 57),Z6310⟩,⟨Z895,(R (R u107 (R Z2238 u105 105) 107) u108 108),Z3651,Z6890⟩,⟨(R Z1180 u95 95),Z2671,(R Z4708 u63 63),(R Z7291 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13994 ok13994)
