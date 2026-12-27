import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211577) (lf 7231916392896497319958) (lf 90117)) (node (lf 105014032031895) (lf 1026907583170314270) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 9372026966613175435342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 8559964867118130970636) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646737) (lf 3359083) (lf 1153043560733065242) (lf 1646737)) (node (lf 3288670247) (lf 6040240172) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531337228) (lf 1130491477332590612) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584210991) (lf 7231790287708884205582) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 8926216236) (lf 8191102056431446442020) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 8486430111093989425198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777813) (lf 1022408385884373028) (lf 1777813) (lf 1777813)) (node (lf 1728691) (lf 7231979438893234110478) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 102262903357447) (lf 8560262124484747264048) (lf 10805780629)) (node (lf 105015911276699) (lf 126450682921014) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 1022439174357893188) (lf 52232909938719) (lf 52232909938719)) (node (lf 3416479) (lf 7674638249566820237332) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3211591) (lf 8560145016600784257046) (lf 1204359)) (node (lf 2214846481) (lf 7896044219945569435678) (lf 2214846481) (lf 2214846481)) (node (lf 98531217821732469624815622) (lf 1144039658134405220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 1153009474932572172) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 3449251) (lf 8191102054232423186464) (lf 11476885643)) (node (lf 12416589993) (lf 117653516156972) (lf 12416589993) (lf 12416589993)) (node (lf 131406606508239) (lf 1130491477466808342) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040714415) (lf 8559964868217642598414) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 1153043561404153892) (lf 14161207443)) (node (lf 1080961229026295952) (lf 9372026949020989390894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 1022425978204897318) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 8191327224318187470862) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008776339) (lf 963883578881130574) (lf 1153035866164822072) (lf 102815008776339)) (node (lf 1024045) (lf 126452159529014) (lf 1024045) (lf 1024045)) (node (lf 6376071249) (lf 1022439175163199568) (lf 6376071249) (lf 6376071249)) (node (lf 3326221) (lf 7969885233938512265236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3260753) (lf 8560289131788860375062) (lf 1351813)) (node (lf 1351717) (lf 1144001175227154462) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 8191147079233580695564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723245044522893318) (lf 8925921287) (lf 7969822190140798730272) (lf 81605370723245044522893318)) (node (lf 3288703019) (lf 125351037190188) (lf 3288703019) (lf 3288703019)) (node (lf 5436465229) (lf 1130491477735243802) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347153) (lf 7010483402019495477262) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1482901) (lf 927840488345157684) (lf 8191246172719034187814) (lf 1482901)) (node (lf 3825639445) (lf 927840484519936052) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061571222) (lf 1022431476434206768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 6493947549655459119124) (lf 2056315) (lf 2056315))) (node (node (lf 18144022454287) (lf 1080981567373705302) (lf 1153040264614051902) (lf 18144022454287)) (node (lf 34638576082975) (lf 1026922976333479994) (lf 34638576082975) (lf 34638576082975)) (node (lf 59930430971973) (lf 140754334580840) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293463) (lf 7010456384819777716246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3318163) (lf 8191147086930162090010) (lf 335889)) (node (lf 56628540203047) (lf 95665833492524) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 1022407284896333838) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 7969885229540465754124) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 1035914784774340638) (lf 1153029267484344352) (lf 2214731791)) (node (lf 105015240155307) (lf 8855247898978539700270) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080978823360086160) (lf 1022421579755667488) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958515) (lf 8191102044336818536462) (lf 958515) (lf 958515))) (node (node (lf 963857191810515078) (lf 126452897726518) (lf 7674701315354766327856) (lf 963857191810515078)) (node (lf 93696104730989123407855654) (lf 98964368736308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844702937114) (lf 140752723574840) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887647) (lf 1153009475469443092) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52228882882575) (lf 1080990361923141639) (lf 8191327255104513048646) (lf 52228882882575)) (node (lf 516145) (lf 8322236492) (lf 516145) (lf 516145)) (node (lf 57731273252903) (lf 6789068428839538032652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 8191075027137100775446) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 1153018271696814102) (lf 548871)) (node (lf 122608365592731) (lf 783713200205316126) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953832472922519257092) (lf 8486529212276024311894) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807456308923179341512744) (lf 8191048000041778364428) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767374980) (lf 3506539) (lf 6789140497428692369440) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 8321941548) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 8559955861018387841038) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 126452763508780) (lf 7674638258362913259556) (lf 1204243)) (node (lf 3288719405) (lf 8855401021365870575662) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 1022431475628900388) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8560145012202737745934) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 113258757996620) (lf 1153049059767681072) (lf 14563942553)) (node (lf 1126004372998078618) (lf 1080977167783411766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 140754334285892) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 1153018271562596372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3375437) (lf 8560172038198548529174) (lf 1335435)) (node (lf 10805829785) (lf 837756400431480862) (lf 10805829785) (lf 10805829785)) (node (lf 127008023060679) (lf 124805308178464) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 7969732107153134878732) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 7010555469509138186272) (lf 9887652990688889487364)) (node (lf 1400875) (lf 131948912148524) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1022413882503069718) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 6789095451536813932558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 963865986829303854) (lf 7969786164642314584102) (lf 1220629)) (node (lf 1466419) (lf 963869282075590708) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1022435873809694758) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 1153043559927758862) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805797005) (lf 1026933973798649934) (lf 1153049060304551992) (lf 10805797005)) (node (lf 4228341807) (lf 1080966172667117626) (lf 4228341807) (lf 4228341807)) (node (lf 193520355442768) (lf 140752723771472) (lf 193520355442768) (lf 193520355442768)) (node (lf 3260687) (lf 8191291198819703324692) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3490135) (lf 6789122479731647971354) (lf 188423)) (node (lf 88255274414891845003001860) (lf 1035914784036143134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1022431474018287628) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 7231952416195958210572) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 139646903238663) (lf 7231979448788838760480) (lf 113811198713999)) (node (lf 3288702989) (lf 139646433181740) (lf 3288702989) (lf 3288702989)) (node (lf 62127843418185) (lf 1022435873004388378) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314353) (lf 7969714093854136991758) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 30238650327059) (lf 1080962875676033076) (lf 8191327237512327004198) (lf 30238650327059)) (node (lf 101716973740197) (lf 1080962874132234292) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1044959919931719728) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8559982885914686996500) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121431) (lf 125353251864666) (lf 1153030369411907652) (lf 34636831121431)) (node (lf 69823216672799) (lf 8855464078357723643962) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280644) (lf 6493893502061884063756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598057) (lf 3490145) (lf 8560117997202043240474) (lf 598057)) (node (lf 88859811120685952419553286) (lf 98961147199532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1022418280012775438) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 8560226075896518934540) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 86870479306782) (lf 7969930276531855818784) (lf 3288473613)) (node (lf 105015240155279) (lf 95663551856686) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 1022425977802244128) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7231916388498450808846) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 139646432886791) (lf 1153025970023153712) (lf 3825410071)) (node (lf 3825655861) (lf 1080962874937835572) (lf 3825655861) (lf 3825655861)) (node (lf 6376087639) (lf 1022431477373730878) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 7231862348601457147924) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86441664369572614550765582) (lf 1144040758250029158) (lf 1153043563685855302) (lf 86441664369572614550765582)) (node (lf 4228259873) (lf 1144046255204073548) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777063) (lf 7674512144379207122956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 7010501420816051503126) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8191183113528157863958) (lf 286739)) (node (lf 122608365592719) (lf 783713204902936606) (lf 122608365592719) (lf 122608365592719)) (node (lf 15369543875) (lf 1144031961553010774) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 6493974566855176880140) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812062219) (lf 3441009) (lf 8560027928508030550048) (lf 1812062219)) (node (lf 7046897705) (lf 963872580610506796) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 1022431474555158548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 6493929531958414721038) (lf 17114734831) (lf 17114734831))) (node (node (lf 5570207763) (lf 8926494764) (lf 7674674287159932289060) (lf 5570207763)) (node (lf 7583703085) (lf 95665833852974) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254295) (lf 140752723410980) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 1153029266276384782) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 126452763508812) (lf 1153025970560024632) (lf 50031738740763)) (node (lf 483381) (lf 117656066375734) (lf 483381) (lf 483381)) (node (lf 122609976598687) (lf 1022439174492110918) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260681) (lf 1153022669609173012) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3408207) (lf 1153030366324899862) (lf 1597603)) (node (lf 2617548835) (lf 7896134291938117009438) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1022399588180606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 6494001588452941152268) (lf 909421) (lf 909421))) (node (node (lf 9731940491) (lf 3506557) (lf 7969786161343779700768) (lf 9731940491)) (node (lf 3959808043) (lf 1080977167783411756) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1022431474689376278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 7969687072256372719630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243022085866012676) (lf 1080959577141149742) (lf 7674674288259443916838) (lf 1243022085866012676)) (node (lf 12148170915) (lf 98964368441396) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 140752723427366) (lf 122609976631447) (lf 122609976631447)) (node (lf 17248886969) (lf 6789077440436839301140) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269901) (lf 1080977169327194190) (lf 8191246185913173721150) (lf 1269901)) (node (lf 4228309023) (lf 8412643141396086767674) (lf 4228309023) (lf 4228309023)) (node (lf 193519952724000) (lf 1044959922616074328) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227925) (lf 8560262109091584475156) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8191075029336124031002) (lf 1237127)) (node (lf 810740302977712260) (lf 95661135872044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 1130525561656688652) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1153022669072302092) (lf 1958091) (lf 1958091))) (node (node (lf 113811198828687) (lf 810734803405406238) (lf 8191210140623480274976) (lf 113811198828687)) (node (lf 34637904994343) (lf 126452159529004) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965201) (lf 1130493677161185312) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 6493992582353198022670) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517546404981246148614) (lf 1144013270459334708) (lf 7010591507102250238000) (lf 84023517546404981246148614)) (node (lf 101167217918100) (lf 927840487606960180) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564384969) (lf 140754334122032) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087))) (node (node (lf 52231030448159) (lf 8926494810) (lf 8191327254005001420868) (lf 52231030448159)) (node (lf 140200551768223) (lf 9372026955618059157562) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132901) (lf 7674485122781442850828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522847) (lf 6125039690877872898070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384583) (lf 3408231) (lf 8191210137324945391642) (lf 1384583)) (node (lf 127005338427555) (lf 1035926877187244076) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 1022431474152505358) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 1153040261258608652) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 98964972404780) (lf 8191327234213792120864) (lf 5436219409)) (node (lf 96218744414351) (lf 837765196524503086) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 1022435873407041568) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 8191147080333092323342) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 927843783054671879) (lf 7674737344151785357360) (lf 5972893717)) (node (lf 12416622761) (lf 927843783054671926) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 1130525565012131902) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099197104318) (lf 6494001592850987663380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122606352326811) (lf 139646903238780) (lf 8560289163674697580624) (lf 122606352326811)) (node (lf 3825606689) (lf 9371909873022863589454) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 1153002877862707212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 6789149499130388987926) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7305766419586253045782) (lf 1138821)) (node (lf 8191210140627843104910) (lf 810734802667208734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 139646433460314) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404873) (lf 7674566187574735667212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3391859) (lf 7010510433512864399392) (lf 13624254603)) (node (lf 15637749927) (lf 1080966172666970156) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 1130525562193559572) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 7305586271203111387150) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 139646432804871) (lf 1153025969217847332) (lf 12013707411)) (node (lf 132503030849705) (lf 8855473078959908634670) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151126) (lf 1022418281623388198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 1153030365788028942) (lf 2023655) (lf 2023655))) (node (node (lf 10671579275) (lf 8926494796) (lf 7674737348549831868472) (lf 10671579275)) (node (lf 8389091381) (lf 139646433181750) (lf 8389091381) (lf 8389091381)) (node (lf 122609909481630) (lf 140754334302278) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195149) (lf 8191210134026410508308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3539279) (lf 1153035863883120662) (lf 303109)) (node (lf 11476983971) (lf 963857187716382750) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1022407284762116108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 7231916387398939181068) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 7010591498306157215776) (lf 81604190059559036492267526)) (node (lf 11745452171) (lf 1035945568885194796) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1130525562327777302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 6051252710184853962766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 1144009971924451374) (lf 7674701309857208188966) (lf 12147925139)) (node (lf 837768498751226002) (lf 8412553066105004310580) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 855780692867924016) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753999036600) (lf 8191029990041315360788) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1220749) (lf 117656804606038) (lf 8560226103384309628990) (lf 1220749)) (node (lf 8523341855) (lf 963872580879171642) (lf 8523341855) (lf 8523341855)) (node (lf 1892579) (lf 1130531064717836382) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1153049057888632852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3440987) (lf 8191102050933888303130) (lf 204807)) (node (lf 1026919682362613892) (lf 963865983540641836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 1022398488803180558) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 8560145011103226118156) (lf 2056395) (lf 2056395))) (node (node (lf 7600842271574581174406) (lf 927828393717252126) (lf 7674728328156437577760) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 139646433460268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422773448) (lf 1130500274231050272) (lf 131955422773448) (lf 131955422773448)) (node (lf 9445818463007429755056) (lf 8560027918612425900046) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 711652314142883974) (lf 113258757996598) (lf 8560118009296671146032) (lf 711652314142883974)) (node (lf 34638441930791) (lf 963869284625989684) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 1022439173552586808) (lf 1777865) (lf 1777865)) (node (lf 14093884496544365527102) (lf 7674566191972782178324) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696870927) (lf 1035953267681312868) (lf 7969930297422576746566) (lf 34636696870927)) (node (lf 1144019321196232862) (lf 1144027563506122828) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062977070778040484) (lf 1152999579327774732) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260709) (lf 7231844335302459260950) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3178857) (lf 8560226083593100328986) (lf 1384581)) (node (lf 1035923583082487942) (lf 102258474139692) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 1044959917650018318) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 5903624714399380570126) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 5100634119) (lf 1153043561135718432) (lf 14026940559)) (node (lf 131404458745999) (lf 95665833738286) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564352197) (lf 1044959918857977888) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 7674674275065304383502) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 8191291214212866113584) (lf 10268893333)) (node (lf 4228341787) (lf 102262903357494) (lf 4228341787) (lf 4228341787)) (node (lf 6375989279) (lf 1022425980218163268) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 6789194534027151147028) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282383) (lf 86865042833438) (lf 1153049062854688862) (lf 105014166282383)) (node (lf 13356277955) (lf 1026933973060452430) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 6789077436038792790028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424567) (lf 8191102048734865047574) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 7674638250666331865110) (lf 90119)) (node (lf 122606218076311) (lf 1080950779504066590) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 1144027563506499662) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1153003977374351372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3391851) (lf 1153049058291286042) (lf 1384601)) (node (lf 3825541159) (lf 125351036895276) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1022407285298987028) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7674512145478718750734) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 9060433964) (lf 8560036937906308562980) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 8855364992568851546158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 1022413883442593828) (lf 14564237461) (lf 14564237461)) (node (lf 1126035161941164210) (lf 7674701296663068655630) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416393365) (lf 102263642095674) (lf 1153040263674527792) (lf 12416393365)) (node (lf 105015911211163) (lf 8322121782) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1130525565414785092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 7969786154746709934100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3227975) (lf 1153025968278323222) (lf 1335431)) (node (lf 270367) (lf 837756398149779486) (lf 270367) (lf 270367)) (node (lf 98531217821735768226848774) (lf 1080990362728530022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388489) (lf 6789140486433576091660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624369291) (lf 3187075) (lf 8560036935707285307424) (lf 13624369291)) (node (lf 15637815465) (lf 6040420396) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 1022407285433204758) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 837765192095219719) (lf 6789194543922755797030) (lf 12013756563)) (node (lf 131953275027600) (lf 1144009971320455214) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610110881991) (lf 1130512369261789222) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001705) (lf 8560262105793049591822) (lf 17249001705) (lf 17249001705))) (node (node (lf 102815008776331) (lf 963883579015348302) (lf 1153040264211398712) (lf 102815008776331)) (node (lf 8389042221) (lf 131949717749814) (lf 8389042221) (lf 8389042221)) (node (lf 6376071201) (lf 1130525566220091472) (lf 6376071201) (lf 6376071201)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3408215) (lf 1153043560464629782) (lf 1613957)) (node (lf 55528894341157) (lf 8486529181489698734110) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022421578413490188) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 8560081960708442816524) (lf 1958125) (lf 1958125))) (node (node (lf 96216999387275) (lf 113258623778823) (lf 8191183119025716002848) (lf 96216999387275)) (node (lf 3020251149) (lf 126450683035692) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 1022424877887946778) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 7231844330904412749838) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 98965106933812) (lf 1153030367398641702) (lf 1237015)) (node (lf 31339638464533) (lf 963869282075770932) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1130517867491098672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7010456383720266088468) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121435) (lf 117656670666838) (lf 8560289153779092930622) (lf 34636831121435)) (node (lf 69823216705583) (lf 1080966172667232314) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971941) (lf 5534662810227242549260) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326231) (lf 7305604289999667413014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3375457) (lf 8560081968405024210970) (lf 598033)) (node (lf 88858040197222780681601030) (lf 1144009971319816236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 1022408384407977998) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 1153030365653811212) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 1080950779503951879) (lf 8191246169420499304480) (lf 3288473615)) (node (lf 97318524510351) (lf 810743598760230958) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955422724240) (lf 1130507970812559392) (lf 131955422724240) (lf 131955422724240)) (node (lf 974947) (lf 1153012773601722382) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 131948911968263) (lf 7969849220534656024624) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1144013269855060020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388194831515674) (lf 140754334187576) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 6493992585651732906004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52231030431767) (lf 1080990363466727526) (lf 8560262136579375169606) (lf 52231030431767)) (node (lf 516129) (lf 125352647884876) (lf 516129) (lf 516129)) (node (lf 108203214782563847118798918) (lf 7010429357724455305228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 8560009908611962896406) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7010591492808599076886) (lf 155659)) (node (lf 105014031999119) (lf 783713201681711134) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 1026938371106963542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 1153006176397639692) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3285391) (lf 7010501426313609642016) (lf 1138699)) (node (lf 7046766629) (lf 139646432886828) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 1022424877485293588) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 1153002877996924942) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 126450682658823) (lf 8191147092427720228900) (lf 1543675923)) (node (lf 62125695688749) (lf 963865986091106350) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1022435873675477028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1153025967741452302) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 9060433996) (lf 7674701319752812838968) (lf 14564139161)) (node (lf 1126004372998013082) (lf 113258019799094) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232641437727) (lf 1022431477910601798) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178761) (lf 7231952420594004721684) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1153029266813255702) (lf 1597579)) (node (lf 10805829777) (lf 9371783745845017919518) (lf 10805829777) (lf 10805829777)) (node (lf 118211393151171) (lf 1022395190134030348) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145161) (lf 8191093036038052151308) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 7231916398394055458848) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 8322121772) (lf 3154485291) (lf 3154485291)) (node (lf 122609439694991) (lf 1022418280549646358) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510992432) (lf 7010456380421731205134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1026916381612605486) (lf 8191147093527231856678) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 98962086740020) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022439172344627238) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 1153049057485979662) (lf 16577798329) (lf 16577798329))) (node (node (lf 1319067) (lf 1035941173053407310) (lf 1153029269497610302) (lf 1319067)) (node (lf 4228341791) (lf 102262903504954) (lf 4228341791) (lf 4228341791)) (node (lf 1585318751787155488) (lf 140754334384208) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3326223) (lf 8560226080294565445652) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3539287) (lf 7010483408616565243930) (lf 319495)) (node (lf 125905424130211) (lf 1080950780309930014) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028805) (lf 1130517865075179532) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 7674674273965792755724) (lf 1941675) (lf 1941675))) (node (node (lf 96217938911371) (lf 86870478651422) (lf 7305766425083811184672) (lf 96217938911371)) (node (lf 3020201997) (lf 125352647884844) (lf 3020201997) (lf 3020201997)) (node (lf 7583965261) (lf 1130525562596212762) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 8191075022739054264334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447049751) (lf 98964972994612) (lf 8560262118987189125158) (lf 47832447049751)) (node (lf 101716973740181) (lf 98964368621620) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 140749300326448) (lf 5973401673) (lf 5973401673)) (node (lf 2089211) (lf 1153006176934510612) (lf 2089211) (lf 2089211))) (node (node (lf 52229017165847) (lf 125353386082394) (lf 7969930296323065118788) (lf 52229017165847)) (node (lf 105015911243935) (lf 1026922977944174650) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 6789041407241773760524) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277083) (lf 8559982887014198624278) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 7305766421785276301338) (lf 79791760605869320014184452)) (node (lf 96218610196643) (lf 927840484519739436) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302231115) (lf 1022421578547707918) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 1144001175697211422) (lf 8191291205416773091360) (lf 5435957261)) (node (lf 131404458762415) (lf 95665833558062) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 1130512368859136032) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7305703364793423233038) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 139647037456438) (lf 7674728336952530599984) (lf 5972893719)) (node (lf 31339772813353) (lf 9372026952319524274228) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376087631) (lf 1130517868430622782) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106334) (lf 7674584206371291693076) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357615255) (lf 131950321827952) (lf 8191327260602071187536) (lf 88521357615255)) (node (lf 466993) (lf 139646433460300) (lf 466993) (lf 466993)) (node (lf 135805324288199) (lf 7969660049559096819724) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440943) (lf 8191093041535610290198) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8560117995003019984918) (lf 548883)) (node (lf 7010483411371519295630) (lf 9371729702649489375262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15369576645) (lf 125352647884890) (lf 15369576645) (lf 15369576645)) (node (lf 15638257893) (lf 6789122472035066576908) (lf 15638257893) (lf 15638257893))) (node (node (lf 9597722763) (lf 3457393) (lf 1153011675298037792) (lf 9597722763)) (node (lf 11342766245) (lf 102260621656108) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 1130517865612050452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 6789077437138304417806) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812127763) (lf 8321859591) (lf 8191183121224739258404) (lf 1812127763)) (node (lf 7583703081) (lf 1144009971320176686) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 140754334023716) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7674737325460087685134) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404224882845061103626) (lf 126452897726540) (lf 7674728341350577111096) (lf 10404224882845061103626)) (node (lf 483373) (lf 126450683035702) (lf 483373) (lf 483373)) (node (lf 140202699579551) (lf 1130525565549002822) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293449) (lf 7305766418486741418004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7969930271034297679894) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 927828390697353246) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022401787203895308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 8191102043237306908684) (lf 893027) (lf 893027))) (node (node (lf 79174300680324) (lf 3359103) (lf 8191147090228696973344) (lf 79174300680324)) (node (lf 3154468875) (lf 113258019799084) (lf 3154468875) (lf 3154468875)) (node (lf 8191291231262545068174) (lf 1130517865746268182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 8191048001141289992206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243022086067363844) (lf 95666572329006) (lf 8191183122324250886182) (lf 1243022086067363844)) (node (lf 12148170899) (lf 837768491838160948) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 140754334040102) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248755897) (lf 7010438369321756573716) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805747853) (lf 113258758373454) (lf 1153030369009254462) (lf 10805747853)) (node (lf 8523341879) (lf 8855364999165921312826) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 140752723837016) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1153040261795479572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3342681) (lf 8560009910810986151962) (lf 1368199)) (node (lf 1026913085091496068) (lf 837765192095219756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 1044959917515800588) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 7305766414088694906892) (lf 1958059) (lf 1958059))) (node (node (lf 6420178585566483398790) (lf 86870478733342) (lf 8560145022098342395936) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1144040757645852716) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 1022408385615937568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 6789140487533087719438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517546408279848181766) (lf 102258474139655) (lf 7231952435987167510576) (lf 84023517546408279848181766)) (node (lf 828761849185206420) (lf 963869282344288308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777879) (lf 1022424879901212728) (lf 1777879) (lf 1777879)) (node (lf 14093884496544902529118) (lf 6789122476433113088020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 17044242358287) (lf 9060712538) (lf 8560262135479863541828) (lf 17044242358287)) (node (lf 105015844126878) (lf 1144016568390221882) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 7969633027961332547596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 6493974572352735019030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3424615) (lf 8560145018799807512602) (lf 1646727)) (node (lf 783718705347707014) (lf 1080962874132037676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 1130517865209397262) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1153043559793541132) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 102263507337260) (lf 8560262115688654241824) (lf 9731956877)) (node (lf 105015105904783) (lf 9371783754641110941742) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 1130522264463933472) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 8560081961807954444302) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 927843786880041018) (lf 8191246178216592326704) (lf 3825475609)) (node (lf 12416622745) (lf 963872580610506806) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 1044959920871243838) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 6789149498030877360148) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357582479) (lf 139647037456508) (lf 1153043564356943952) (lf 88521357582479)) (node (lf 1441185969377509408) (lf 113258019897422) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805189808295) (lf 5682272791614206427148) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 7010510428015306260502) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7674701301061115166742) (lf 1204357)) (node (lf 8191210140627843072142) (lf 837756396002263070) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687948871) (lf 1035953266943115364) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 7969714092754625363980) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3424627) (lf 7231871362397781671968) (lf 10403045515)) (node (lf 11879653541) (lf 102262903357484) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945543) (lf 1044959918052671508) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 7674521152677973508110) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 139647037456428) (lf 7969885242734605287460) (lf 14161191059)) (node (lf 132503030849681) (lf 1035923580129165358) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038939215052822) (lf 1130504672680280102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023639) (lf 7969930266636251168782) (lf 2023639) (lf 2023639))) (node (node (lf 12550660251) (lf 9060712524) (lf 8191246182614638837816) (lf 12550660251)) (node (lf 8389091373) (lf 1035953265466703926) (lf 8389091373) (lf 8389091373)) (node (lf 139652943757470) (lf 1022435876628267088) (lf 139652943757470) (lf 139652943757470)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3178833) (lf 8191327228716233981974) (lf 565253)) (node (lf 12013854883) (lf 963857189998084126) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022408384273760268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 7305703363693911605260) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 3473791) (lf 7231952427191074488352) (lf 81605370651179753903570950)) (node (lf 12550758563) (lf 1080981565829988396) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 1044959918186889238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 6125039686479826386958) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957909) (lf 98965106638900) (lf 8191210143922015158310) (lf 12147957909)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1022424879364341808) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753998905528) (lf 8559964871516177481748) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 87971266199692) (lf 1026938371845161046) (lf 1153035866567475262) (lf 87971266199692)) (node (lf 34638576148527) (lf 8855401027962940342330) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 140752723886174) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 5903651740395191353366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598023) (lf 3473755) (lf 7010555466210603302938) (lf 598023)) (node (lf 1368103) (lf 95663551791148) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1022399588314824718) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1153025967607234572) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574514024582) (lf 963857190736281630) (lf 7969876233336327274528) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 810743594062610478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912791167120) (lf 1022418281220735008) (lf 114912791167120) (lf 114912791167120)) (node (lf 974965) (lf 1153011674090078222) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 117656804573238) (lf 1153022671488221232) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 9371909858729212428340) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777817) (lf 1130525564609478712) (lf 1777817) (lf 1777817)) (node (lf 115457101795695841518534718) (lf 7969714097152671875092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915343) (lf 1080989262411497479) (lf 8191291226307494019142) (lf 52228882915343)) (node (lf 139650795946142) (lf 1080981565829988428) (lf 139650795946142) (lf 139650795946142)) (node (lf 1044961022799544484) (lf 5903624713299868942348) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309861) (lf 7305631311597431685142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3228009) (lf 1153035864151556122) (lf 1646725)) (node (lf 1035923583015338118) (lf 5100716076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 140752723230734) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 6493920524759159963662) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 9060319276) (lf 1153049058693939232) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 1130531060557086752) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 8191183109130111352846) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 1080966172666970119) (lf 8560226095687728234544) (lf 10805780631)) (node (lf 3959840811) (lf 1144016568389681206) (lf 3959840811) (lf 3959840811)) (node (lf 8523603999) (lf 1022431477776384068) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 7010555462912068419604) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326799) (lf 837756396002181150) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624713411) (lf 8855473096552094679118) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 7010438364923710062604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473719) (lf 1153012774138593302) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 7969786155846221561878) (lf 155655)) (node (lf 105014032031887) (lf 86869740453918) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530236715075) (lf 117656066408534) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454227497) (lf 5903651734897633214476) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646745) (lf 3441003) (lf 6125057710773940551712) (lf 1646745)) (node (lf 7046766631) (lf 126450682740780) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 1022408384810631188) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 7969660050658608447502) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 125351036813319) (lf 6789194542823244169252) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 927837189072076846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1613973) (lf 1022418281489170468) (lf 1613973) (lf 1613973)) (node (lf 8389566565) (lf 7969849201842958352398) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 8560289146082511536176) (lf 14563877013)) (node (lf 102816351084699) (lf 139646433067062) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909873183) (lf 1044959921273897028) (lf 52232909873183) (lf 52232909873183)) (node (lf 3514795) (lf 8191147083631627206676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3260743) (lf 7674728322658879438870) (lf 1597575)) (node (lf 270361) (lf 8412553054010376405022) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1144040757646032998) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388457) (lf 7010501415318493364236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1153012774809681952) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 125351037075500) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 1022408384944848918) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 5903651735997144842254) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 837765197262700590) (lf 7010555472807673069606) (lf 14161240211)) (node (lf 1080961229026295952) (lf 837768490630168628) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653084887) (lf 1022431475763118118) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249001689) (lf 1153040261392826382) (lf 17249001689) (lf 17249001689))) (node (node (lf 837756402512576650) (lf 113255738097669) (lf 8560289150480558047288) (lf 837756402512576650)) (node (lf 1564735) (lf 139646433460278) (lf 1564735) (lf 1564735)) (node (lf 6376005665) (lf 1044959922079203408) (lf 6376005665) (lf 6376005665)) (node (lf 3211535) (lf 1153030366190682132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3424599) (lf 6125039693076896153626) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1026907584781385758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1153018271025725452) (lf 1941731) (lf 1941731))) (node (node (lf 96217938927759) (lf 131950455947269) (lf 8560118000500578123808) (lf 96217938927759)) (node (lf 3288703013) (lf 131948912263212) (lf 3288703013) (lf 3288703013)) (node (lf 7583965263) (lf 1022431474957811738) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 7305631307199385174030) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238650343447) (lf 1026919680147488820) (lf 8191291208715307974694) (lf 30238650343447)) (node (lf 3557072917) (lf 98962086920244) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 1022439173015715888) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165851) (lf 117656804884566) (lf 1153043563148984382) (lf 52229017165851)) (node (lf 34638307647519) (lf 102262903619642) (lf 34638307647519) (lf 34638307647519)) (node (lf 64328477483045) (lf 5903597691702104670220) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162395) (lf 7674539171474529533974) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335897) (lf 3408225) (lf 1153018271965249562) (lf 335897)) (node (lf 88859811084653856798556166) (lf 98959670804524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 1130494775464869902) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 7969930265536739541004) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 1080950781048127518) (lf 8560181050895361425440) (lf 5435957263)) (node (lf 105015240155303) (lf 837765192095285294) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6789194530728616263694) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 131950455947318) (lf 8191210149419573297200) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 1026919679409291316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 6789140490831622602772) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52231030431759) (lf 126452763689062) (lf 1153040265150922822) (lf 52231030431759)) (node (lf 4228325425) (lf 126452159529036) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 1153009475603660822) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7231952421693516349462) (lf 286731)) (node (lf 122606218043535) (lf 7600842271570151194654) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940561512800755716) (lf 1035945570361720918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960348811304) (lf 6051252709085342334988) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 3375473) (lf 7674584212968361459744) (lf 1006739467)) (node (lf 3825606697) (lf 102259682132012) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 1130511268542185492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 5682272792713718054926) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 131948911886343) (lf 8560081973902582349860) (lf 1812111379)) (node (lf 3288719401) (lf 1035923578652672046) (lf 3288719401) (lf 3288719401)) (node (lf 52232775720983) (lf 1130525563267301412) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7674728318260832927758) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 125351037075463) (lf 8191210153817619808312) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 117653784674358) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364418591) (lf 1130517868967493702) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3490125) (lf 7969885235038023893014) (lf 1335443)) (node (lf 88521290481808) (lf 927828389892030494) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 1022398488668962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145129) (lf 8560027917512914272268) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 7305703374689027883040) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 139646433067052) (lf 3959791659) (lf 3959791659)) (node (lf 122609439662223) (lf 1022424877619511318) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510795824) (lf 7305604285601620901902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243006692703223812) (lf 1035923580867362862) (lf 8560081975002093977638) (lf 1243006692703223812)) (node (lf 3959873587) (lf 1035926877187260468) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1130525563401519142) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 5903633724897170210836) (lf 16577667257) (lf 16577667257))) (node (node (lf 10403094669) (lf 1080977169192976462) (lf 7674737351848366751806) (lf 10403094669)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 193520355442720) (lf 1022439175700070488) (lf 193520355442720) (lf 193520355442720)) (node (lf 3178773) (lf 1153035863748902932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3178841) (lf 7305631313796454940698) (lf 581639)) (node (lf 125906229436579) (lf 1144001175227432990) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1022435872064864268) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 8191183108030599725068) (lf 1958115) (lf 1958115))) (node (node (lf 113810124955787) (lf 783713199668314119) (lf 7674701306558673305632) (lf 113810124955787)) (node (lf 7315234829) (lf 1144039658134208556) (lf 7315234829) (lf 7315234829)) (node (lf 5436448785) (lf 140754333941786) (lf 5436448785) (lf 5436448785)) (node (lf 141303419117745) (lf 8560009904213916385294) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84022336846697872777953286) (lf 98965107212340) (lf 1153040263003439142) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 8486430114392524308532) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 140752723509296) (lf 5973401625) (lf 5973401625)) (node (lf 2056379) (lf 6051252713483388846100) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121423) (lf 126452897726554) (lf 8560226106682844512324) (lf 34636831121423)) (node (lf 140200551866543) (lf 1035930177198932026) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 7010402336126691033100) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408159) (lf 1153006177068728342) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187975) (lf 3424613) (lf 7674701303260138422298) (lf 1187975)) (node (lf 127004935774371) (lf 98962086723628) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107537483) (lf 1022424877082640398) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 8191327223218675843084) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 1144001175831429150) (lf 8560226086891635212320) (lf 3288604689)) (node (lf 131403519221903) (lf 1144009971319881774) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 1022431475360464928) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 7674638246268285353998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 102263507484730) (lf 7969876242132420296752) (lf 2214797333)) (node (lf 3825655849) (lf 1144013269855338548) (lf 3825655849) (lf 3825655849)) (node (lf 8523604059) (lf 1130522266477199422) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106302) (lf 8560027921910960783380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615247) (lf 131950456045680) (lf 8560262142076933308496) (lf 88521357615247)) (node (lf 466977) (lf 963883575995449422) (lf 466977) (lf 466977)) (node (lf 135805324288167) (lf 8191020978444014092300) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457327) (lf 8560027923010472411158) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 1153022669743390742) (lf 548899)) (node (lf 8191075032088930599054) (lf 6862999530218191224862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026930679425286276) (lf 126452159529050) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 7010483400919983849484) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403029131) (lf 3482023) (lf 6494001599448057430048) (lf 10403029131)) (node (lf 11879653543) (lf 1026922976333217836) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300615) (lf 1022435872601735188) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 7010438366023221690382) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 9060712492) (lf 8560118002699601379364) (lf 10134659219)) (node (lf 7583703057) (lf 8486529190285791756334) (lf 7583703057) (lf 7583703057)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7969885230639977381902) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 131948912148487) (lf 8191237175415384080440) (lf 10404368998033136959498)) (node (lf 1024059) (lf 131948912263222) (lf 1024059) (lf 1024059)) (node (lf 140202699514015) (lf 1044959921408114758) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326217) (lf 7674701299961603538964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3457359) (lf 8191291199919214952470) (lf 106501)) (node (lf 11476967587) (lf 927828392979054622) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022405085738827788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 6789194529629104635916) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3383707) (lf 8560081971703559094304) (lf 1171471)) (node (lf 11745452195) (lf 117653784674348) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 1022435872735952918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363537) (lf 8559982882616152113166) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 8560118003799113007142) (lf 12147925139)) (node (lf 12550824099) (lf 7600896326860307644468) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1022418282294476848) (lf 135804653068487) (lf 135804653068487)) (node (lf 15638143161) (lf 7674521155976508391444) (lf 15638143161) (lf 15638143161))) (node (node (lf 1319061) (lf 1144027563506122757) (lf 7969930293024530235454) (lf 1319061)) (node (lf 4228243487) (lf 927843786141843514) (lf 4228243487) (lf 4228243487)) (node (lf 843875) (lf 140754334449752) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 8560289130689348747284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3359067) (lf 1153009475872096282) (lf 1630343)) (node (lf 8412526037914533249156) (lf 95662612267052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 140752723214348) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 7969849200743446724620) (lf 1859787) (lf 1859787))) (node (node (lf 7600770206283894702214) (lf 837756396002066439) (lf 1153025968949411872) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 131949717749804) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595529) (lf 1130494776672829472) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107209818288) (lf 7674584203072756809742) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171548823) (lf 102263641554998) (lf 7674674293757002055728) (lf 118208171548823)) (node (lf 99517749035156) (lf 8412679166894570913844) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564384969) (lf 1022431476971077688) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 7010483405318030360596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696870935) (lf 139647037456474) (lf 1153040265016705092) (lf 34636696870935)) (node (lf 139650796044462) (lf 1080977167783411788) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307497435301) (lf 8190993956846249820172) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195173) (lf 6789122477532624715798) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3457383) (lf 1153025968546758682) (lf 1187973)) (node (lf 8486285992611741450374) (lf 98964368425004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113263322349706) (lf 1022439170734014478) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177957) (lf 1153049057351761932) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 102263641554988) (lf 1153040262600785952) (lf 10805715087)) (node (lf 105015105872015) (lf 927837185985052718) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1022439171941974048) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1153018271159943182) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 102263641817146) (lf 1153030368069730352) (lf 5972959257)) (node (lf 101716906541208) (lf 102260621656118) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376054815) (lf 140752723623998) (lf 6376054815) (lf 6376054815)) (node (lf 17249067249) (lf 7010510426915794632724) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014166282391) (lf 783713199668428830) (lf 8560289168072744091736) (lf 105014166282391)) (node (lf 1597507) (lf 1144027563506221134) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 5903633720499123699724) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7305658333195195957270) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7969849206241004863510) (lf 1335429)) (node (lf 8191210140077751713934) (lf 86869740535838) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 9371981942711529554020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 8191075021639542636556) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3506547) (lf 7305658338692754096160) (lf 11476787339)) (node (lf 12416524453) (lf 1144016568389681196) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 140754333892628) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 7969669057857863204878) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 95661135872007) (lf 1153035864822644772) (lf 10403111059)) (node (lf 97318457376912) (lf 9371981913024715604014) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038389123694614) (lf 1130507971215212582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 8560226076996030562318) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 139646903238732) (lf 8191291218610912624696) (lf 12550627475)) (node (lf 434221) (lf 125352647884854) (lf 434221) (lf 434221)) (node (lf 139652943691934) (lf 1130522267685158992) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260685) (lf 1153025968144105492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3211601) (lf 8560262110191096102934) (lf 1155205)) (node (lf 12013887651) (lf 9371909846634584522782) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 792710506875322380) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 7305739403486046912544) (lf 81605370723237347941498886)) (node (lf 12550758539) (lf 117656066375724) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 140754333909014) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 6493974567954688507918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253525) (lf 837768495797583924) (lf 1153025969352065062) (lf 1253525)) (node (lf 3557187621) (lf 837768495059386420) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 1022425978875985968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135255501242552) (lf 1153003977911222292) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1302559) (lf 1035945571099918422) (lf 8191327250706466537534) (lf 1302559)) (node (lf 34638576148511) (lf 963872583160873018) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 140754334498910) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 6493947550754970746902) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598021) (lf 3490139) (lf 7674638252865355120666) (lf 598021)) (node (lf 30239724216359) (lf 1026916379263352876) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 1022401787338113038) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1153029266142167052) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 86870479028254) (lf 8191237162221244547104) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 7600869301964008489006) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080978823360086160) (lf 1130504672277626912) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958563) (lf 6494001589552452780046) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 9060433974) (lf 7231979457584931782704) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1026919677798596660) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 1044959920468590648) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358953183) (lf 8191075026037589147668) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 52231030431771) (lf 1144039658604183652) (lf 8560226107782356140102) (lf 52231030431771)) (node (lf 1144019321196232862) (lf 117656066375756) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062975421309026468) (lf 6051198665889813790732) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162407) (lf 7674566193072293806102) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3260777) (lf 8191327230915257237530) (lf 1253521)) (node (lf 1384489) (lf 113254932594732) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 140754333843470) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523751535) (lf 6789068429939049660430) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 113258757996588) (lf 7674593222366639472676) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 927837186790375470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728709) (lf 140752723378208) (lf 1728709) (lf 1728709)) (node (lf 1859795) (lf 8560117990604973473806) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 102262903357445) (lf 1153035865627951152) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 113254932774966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 1130517868833275972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 7231916391796985692180) (lf 3260675) (lf 3260675))) (node (node (lf 122608365609119) (lf 927828389891768350) (lf 122608365609119) (lf 122608365609119)) (node (lf 13624729795) (lf 1035941172315209806) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7674521151578461880332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 6789194535126662774806) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 8191147084731138834454) (lf 286727)) (node (lf 122606218076303) (lf 1144001175226777630) (lf 122606218076303) (lf 122606218076303)) (node (lf 55530505183301) (lf 1144031961552732246) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282160193960349040712) (lf 6493947545257412608012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1646761) (lf 3457387) (lf 6493992592248802672672) (lf 1646761)) (node (lf 3288670245) (lf 131948911968300) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 1022413882368851988) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 8191020979543525720078) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 125353386082348) (lf 7010555471708161441828) (lf 7674638256168252850316)) (node (lf 1450033) (lf 963865983809404974) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 1022424878559035428) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389566517) (lf 8191210130727875624974) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 1153043562209460272) (lf 12416458905)) (node (lf 1126004372998078634) (lf 113255738097718) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451359) (lf 140752723673156) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 8560081965106489327636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191237156723686408214) (lf 1204363)) (node (lf 270353) (lf 8855274911780210950174) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 1144046255204171888) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 7231862344203410636812) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3375485) (lf 6789194540624220913696) (lf 1155085)) (node (lf 8560118009301034123428) (lf 126450682921004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 1130494776001740822) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 6493947546356924235790) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 927837189810274350) (lf 7674638259462424887334) (lf 7748434236364146507923)) (node (lf 131953274978448) (lf 927840484519755828) (lf 131953274978448) (lf 131953274978448)) (node (lf 122610110881943) (lf 1130517866820010022) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001657) (lf 8560289127390813863950) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805797013) (lf 113258758094926) (lf 1153043562746331192) (lf 10805797013)) (node (lf 4228341815) (lf 927843783054819386) (lf 4228341815) (lf 4228341815)) (node (lf 5973352481) (lf 1130531063778312272) (lf 5973352481) (lf 5973352481)) (node (lf 3244303) (lf 7969930269934786052116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3473751) (lf 6493974574551758274586) (lf 122887)) (node (lf 88255274378863047984037892) (lf 9371972897029367824414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 7010591487311040937996) (lf 2056429) (lf 2056429))) (node (node (lf 113810124972175) (lf 131950321729543) (lf 1153022670414479392) (lf 113810124972175)) (node (lf 26941055082509) (lf 8322236460) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465169) (lf 1130517866014703642) (lf 5436465169) (lf 5436465169)) (node (lf 141303419314385) (lf 7674566188674247294990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832447000599) (lf 1035926879402246196) (lf 1153035864956862502) (lf 47832447000599)) (node (lf 7852171301) (lf 1026919677798481972) (lf 7852171301) (lf 7852171301)) (node (lf 9076798001593970114710) (lf 1130525564072607792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8191048004439824875540) (lf 1007707) (lf 1007707))) (node (node (lf 18144022421519) (lf 1144031962157006934) (lf 1153049060707205182) (lf 18144022421519)) (node (lf 69823216672815) (lf 1144016568389943354) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 6124958620587021942796) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 7969687076654419230742) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598041) (lf 3473761) (lf 7674674281662374150170) (lf 598041)) (node (lf 88859811120682653817520134) (lf 837768490630152236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 1022413881966198798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 8191291194421656813580) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 86870345089054) (lf 1153030366995988512) (lf 2214731789)) (node (lf 97318524477583) (lf 927837185984872494) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1130511269347491872) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7010555459613533536270) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 9060712502) (lf 8560145030894435418160) (lf 2214797335)) (node (lf 1515577) (lf 1035926878664048692) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 936853182742134846) (lf 1826911) (lf 1826911)) (node (lf 140204310257855) (lf 7010501419716539875348) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86441664369572614550798358) (lf 126452897906790) (lf 8560289158177139441734) (lf 86441664369572614550798358)) (node (lf 4228325409) (lf 131949717749836) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 7305577262904345001996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326247) (lf 6789140491931134230550) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7674674279463350894614) (lf 548875)) (node (lf 122608365592727) (lf 8855220868584682405918) (lf 122608365592727) (lf 122608365592727)) (node (lf 13490495683) (lf 1080981566635507798) (lf 13490495683) (lf 13490495683)) (node (lf 13282160193960214593576) (lf 6125039685380314759180) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1812045835) (lf 3408241) (lf 8191093047033168429088) (lf 1812045835)) (node (lf 7046832169) (lf 927843783054671916) (lf 7046832169) (lf 7046832169)) (node (lf 100948774286038799349235726) (lf 1022425976996937748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 5903633721598635327502) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 131950455947308) (lf 1153018272636338212) (lf 3422724115)) (node (lf 7583703087) (lf 1080959575597465646) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 7969876223440722624526) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 125353386082380) (lf 8560145035292481929272) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1035945568885194806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699579599) (lf 1022435875957178438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3359055) (lf 8191246163922941165590) (lf 1597587)) (node (lf 1335331) (lf 86869740716062) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1130484879725854732) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 1153011673955860492) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270329483268) (lf 3473789) (lf 7674638256163890004000) (lf 9887797121270329483268)) (node (lf 3154468899) (lf 1026933971449659436) (lf 3154468899) (lf 3154468899)) (node (lf 131405532684431) (lf 1022425977131155478) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363561) (lf 7674539167076483022862) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182836929063844724740) (lf 1080959575597105159) (lf 1153018272770555942) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 1080962874132054068) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1044959919260631078) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248887001) (lf 6493929535256949604372) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269909) (lf 1080977167783411719) (lf 7969885257028256448574) (lf 1269909)) (node (lf 4228309039) (lf 927843783860142138) (lf 4228309039) (lf 4228309039)) (node (lf 193520355377184) (lf 1130525566756962392) (lf 193520355377184) (lf 193520355377184)) (node (lf 3195157) (lf 8191327227616722354196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3211609) (lf 7969714100451206758426) (lf 1171591)) (node (lf 125906229469349) (lf 810743593928343596) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1022439170599796748) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 8560117989505461846028) (lf 2056431) (lf 2056431))) (node (node (lf 113811198697611) (lf 783713205641134110) (lf 7969849211738563002400) (lf 113811198697611)) (node (lf 1433647) (lf 1080990361923141676) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1022407286104293408) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107210014928) (lf 1153009475066789902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84023517438318590189256710) (lf 1144013270325116980) (lf 1153043561538371622) (lf 84023517438318590189256710)) (node (lf 101167217918116) (lf 8855364995867386429492) (lf 101167217918116) (lf 101167217918116)) (node (lf 1549287205854838808) (lf 140749300523056) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1711436586065756268) (lf 6125039689778361270292) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52229017165839) (lf 131950455947354) (lf 1153035866970128452) (lf 52229017165839)) (node (lf 140200551866527) (lf 1080966173472718906) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132933) (lf 7305550241306580729868) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490079) (lf 6051252714582900473878) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3457381) (lf 7969849208440028119066) (lf 1253511)) (node (lf 127005338443943) (lf 1026919677798285356) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 1022425976594284558) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 8560262104693537964044) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 95666571690028) (lf 1153035864554209312) (lf 5436088337)) (node (lf 105015105904807) (lf 837765194242801710) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728707) (lf 1130517866417356832) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 7969786151448175050766) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 102263641702458) (lf 1153029268558086192) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 102259682132022) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087583) (lf 1022439173955239998) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099733975230) (lf 1153011674492731412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282395) (lf 1144046255204073479) (lf 1153040265822011472) (lf 105014166282395)) (node (lf 401441) (lf 963883578277150798) (lf 401441) (lf 401441)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522863) (lf 6494001593950499291158) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7231979443291280621590) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 8412526032412612132894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 131949717749850) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7231844329804901122060) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3506545) (lf 6789149504627947126816) (lf 11476770955)) (node (lf 12416524455) (lf 1035930175722176556) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945547) (lf 1022439171136667668) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 7231799294908138962958) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 139646903238700) (lf 7305766427282834440228) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 9371972905825460846638) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 1130500274633703462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 8191246159524894654478) (lf 2089207) (lf 2089207))) (node (node (lf 10671579283) (lf 131950455947340) (lf 8560172056890246201400) (lf 10671579283)) (node (lf 3959857197) (lf 8322236470) (lf 3959857197) (lf 3959857197)) (node (lf 139652943757518) (lf 140752723689542) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178765) (lf 7969849205141493235732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3490127) (lf 8560226081394077073430) (lf 172037)) (node (lf 12013838499) (lf 9371873817837565493278) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1130491476795719692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 7010555458514021908492) (lf 892971) (lf 892971))) (node (node (lf 43433863667727) (lf 3408255) (lf 1153018272367902752) (lf 43433863667727)) (node (lf 12550791339) (lf 1026938369496236076) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 1022439171270885398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363505) (lf 1153006176531857422) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220755) (lf 1144009971319816199) (lf 1153022670817132582) (lf 1220755)) (node (lf 12550824083) (lf 837768492777685044) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1130504673351368752) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999036632) (lf 7969669061156398088212) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1319053) (lf 1144027564110495822) (lf 8191291221909447508030) (lf 1319053)) (node (lf 8523341871) (lf 9371873833230728282170) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1044959923018727518) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 1153043560330412052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3391835) (lf 6493992588950267789338) (lf 139271)) (node (lf 1026919682161262724) (lf 927837185984806956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 140754333827084) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 8191210129628363997196) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 86870478913566) (lf 7305793446681575456800) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 1144046255204073516) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 1022413883174158368) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464106941382832) (lf 7969732108252646506510) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171532435) (lf 113254932594695) (lf 8191183127821809025072) (lf 118208171532435)) (node (lf 101167217803412) (lf 8855401024664405458996) (lf 101167217803412) (lf 101167217803412)) (node (lf 14564384921) (lf 1130517868027969592) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 7231844334202947633172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52228882915351) (lf 1035953267547095140) (lf 1153043563551637572) (lf 52228882915351)) (node (lf 139650796044446) (lf 113258019799116) (lf 139650796044446) (lf 139650796044446)) (node (lf 1062977070778040516) (lf 8559928838321111941132) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227941) (lf 7010483406417541988374) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253509) (lf 3539303) (lf 7969930273233320935450) (lf 1253509)) (node (lf 1035920284480454790) (lf 1144013269854748716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1130525561790906382) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108069092) (lf 5534689832924518449166) (lf 16108069092) (lf 16108069092))) (node (node (lf 11879456911) (lf 8926101548) (lf 8560289137286418513952) (lf 11879456911)) (node (lf 131403384938639) (lf 1080959575597350958) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777875) (lf 1130525562998865952) (lf 1777875) (lf 1777875)) (node (lf 2056419) (lf 7231952417295469838350) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 1026922978682372154) (lf 7969930285327948841008) (lf 5973155865)) (node (lf 1531963) (lf 1080966172666970166) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 140754334236734) (lf 8523604047) (lf 8523604047)) (node (lf 17249059056) (lf 8191102047635353419796) (lf 17249059056) (lf 17249059056))) (node (node (lf 122606352326807) (lf 810734797835304990) (lf 1153043564893814872) (lf 122606352326807)) (node (lf 4765294659) (lf 8486529207877977800782) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 6493929530858903093260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 7674593214670058078230) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8191210135125922136086) (lf 1138823)) (node (lf 1318945) (lf 1144001175226859550) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 9372026978707803340900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 8560009903114404757516) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3252619) (lf 7969741125347505913888) (lf 13624270987)) (node (lf 15637749925) (lf 113254932774956) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 1022405086409916438) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 95666571755566) (lf 8191327236412815376420) (lf 12013723795)) (node (lf 131953275027624) (lf 1080959576402952238) (lf 131953275027624) (lf 131953275027624)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 1153035863346249742) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 139647037456460) (lf 8560226100085774745656) (lf 12550627467)) (node (lf 1024053) (lf 1144039658134208566) (lf 1024053) (lf 1024053)) (node (lf 1144036915261587614) (lf 999913473130086480) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293453) (lf 1153029266679037972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3244369) (lf 1153040261929697302) (lf 1220741)) (node (lf 8338730055520019054755) (lf 86869740830750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7969786150348663422988) (lf 614443) (lf 614443))) (node (node (lf 81605370723245044590043142) (lf 3539327) (lf 7674674284960909033504) (lf 81605370723245044590043142)) (node (lf 837765199679471754) (lf 1144031961552699436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523156041) (lf 1022405086678351898) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856689) (lf 6789122473134578204686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147957909) (lf 98965106819124) (lf 7969885243834116915238) (lf 12147957909)) (node (lf 3825639461) (lf 9371783757939645825076) (lf 3825639461) (lf 3825639461)) (node (lf 8191327264458147414166) (lf 936845486160740400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753059381432) (lf 5903651739295679725588) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 18144022454295) (lf 1080981565829988359) (lf 8560262132181328658494) (lf 18144022454295)) (node (lf 69823216705591) (lf 9371909862027747311674) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 140753059471464) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 6789095455934860443670) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3539291) (lf 7969786158045244817434) (lf 204817)) (node (lf 30239724199971) (lf 1035923578652311596) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012101) (lf 1022405085873045518) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7674737324360576057356) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 1026907585519583262) (lf 8560172043696106668064) (lf 1140973581)) (node (lf 97318524510375) (lf 810743596478529582) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422773392) (lf 855771896774901792) (lf 131955422773392) (lf 131955422773392)) (node (lf 958547) (lf 7305658328797149446158) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 125353251864630) (lf 7305766433879904206896) (lf 963857191877664902)) (node (lf 34638307581975) (lf 1080962874132348980) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 1130531062167699512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358953151) (lf 8560009907512451268628) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696838159) (lf 1144039658738401380) (lf 1153035867104346182) (lf 34636696838159)) (node (lf 516153) (lf 1144031961552699468) (lf 516153) (lf 516153)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7969714098252183502870) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384593) (lf 3309929) (lf 8560262112390119358490) (lf 1384593)) (node (lf 2751782949) (lf 117653515976748) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 1022405086275698708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 7010429358823966933006) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 117656670355500) (lf 7969741127546529169444) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 8412643134799017001006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777861) (lf 140754333990944) (lf 1777861) (lf 1777861)) (node (lf 1859763) (lf 1153022669206519822) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 102263507877946) (lf 8191327243009885143088) (lf 14563877015)) (node (lf 105015911276715) (lf 117653516156982) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 1022435875822960708) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326211) (lf 7305703368091958116372) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 86867458752542) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 1080977168588996686) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 7010555464011580047382) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p37361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27124bccb3926721bdc377864f0da21b3c39c9333054204144bc933d0112495402a85f71a3a279a4bcc979267b01040218dc11a26171c6c44979820a1bbc39c82a12666022492a864f0dee1bbc2fb80550e9a34741ca89789a3b370469985e11b312f2e1308d1c96734ce437b86ef0c9e2ce45e586210da21b3c2eb8739054204140218089267a1d349a0c3a1267f0e5447a533d8e9a4cee4c1839312294ce6377864f0c561b3c99bc4610e6d2f2e3a68bcb07420e5454a4bcb8e9a2f2c1c98aca96731bbc3a6933316721cec6b18189266b0fb467f4b398c420dcc59c8bcb07222d9259cc3730c420e7c1ca8b38a6671bbc39b818b0e714cc63cc88a50f754cbe2ad873a9397154c2cb8dbc9393272c4e48088a65b09843a5874d07aa09e468e47918f2204b444587b2907f1e3c44f883ea6570cec1ba53298cb6193c92a8089009e0c12993c047006a023406f80b904921e9c3ebc89f0fad4c964ee89df01114c8e07c8088a64322ec98392f2a63f0eb46bb531d8316022298dc58317dd4c6634a8300a62f040c116808509c14af63a5869f25792036406881310bd4c563a5871d0d2e1db2989c749077e21a2913c5af10ab489c42a5311820208b2422c8a11089220e33f84c30c82220c246483790d620da987c18b05420414044530d90262032985c4610a7d4c263fd9307912a21d2982c30905b54c0e21885f4a603139c2b4855ca5ff1d240c8856f0ac14bf608284e3010e0c9a3c4c85504461e2443185aea5f722ac432478191521e0443292d2a5f3229c417c8b5105d4a3e2da928ea5ef1c2c3418752a5eb03dc06a52f38836178a956c85725594bc622f80888f8b228c3e25277a4ee01aa977c3b92389220e44188ab106120164308804a5db139c28c52eb8cfa1d4a974c8870c814b9e348876aa5cb1a5417e52e38e3e1daa970c78111514b7e26186aca53f1d1c236866f253d4b7615b865ea5b7034425b52d98e9a0adc1e6869f070e1bd43b952d7916a2152956c7470ac2157c31c92ac8eb31d143ac52d590ca16ba969c2230b5d4b46344875891671a443b848698e1e1d5a42bc743116622dc3c48781114e215c96847858f0a21a2968c5610abe18d436f874ea59f04740b052cd8cfa1c3c3a952cb89de13c401952c98e9a0f3c3b952c7818e0c72191c2a306390c7e191807f063d151642a8789111a1ab2135c26b060914fe2a286f30a7d1d5634587450e1e0f1c3aa52c588e611c401952c38e8a1d3c3f792c18e8a1c2c34187548bcf16d42f352bf8b721a6421887210bf94af61e6876ca5770a6414985d8a57316e42de827491031e24440864090bb1e1442e52b78cde48662c18745256a1d3c453878910aa22cc90c52b58b0611bc34487450db61b7c3a984df0ab94ace455885689bf137c42b52b18cce22cc3c4888d0d570c4435552afa52622e2956c6e50ea54aae2dd85bd00654aa638685890ea520ae44a882aa54f06840d18032a54b22a4455888ea54713b42a152a188da1d1494fc8b70f02215c4598789114e1d3c36f855ca53316e494c529d8cfa4a6e3a28754a53319242ec5283847609ea3f7d28311651e1e3c387ee8f071d143c1529787d60d8294ac7eb25272284439529185620b62902d2050c814a3e20d85e6908f21d444a8846a51b03f4192478385560edc3c147ed8c82216c44a88868f071d6c45d87830fda0c2416c528b8c7e12423a9c7450ea54a262ae847f250f215445a8828a50b2154941c8b5114d4a0644a87eca4ff1fb444a88baa4fb036c06c802700fa056a93dc2730d3609da93cc05304e61a6c91d527791161e4293ac3f90869046e029829505ca09ca08cc11b02321c0a939c32f070d149637a87010a79147e28f85250e0549c693890a7052242d2938c28d051e4312937d26f21e6113c874526f88a21134876526d807e060c044526b8bde116492852698b7217c432f52678466094a932c49709b5498e865844521a5497e92f90df088e43b286bd0d721ca10fc86f50d7888a112c86b526184720afa92fc44f08964362000c00f00021022842c281050e421292ed25d214609fc848525d850a0a2c842525b85020a3c851525180a6494292cc28f0516421a92bc00d00020b14122525580a60a5c044525387a61a7c1eb525184ee00c421b524f8a6a14bc3815237a12e48ec91b82872111493622a849b09c1492e02a8459011149263098254a48f43ec35390eea48b3d843b28f5ca48742cc3b290b6a48316e43a5871d0e0548fe1aa83748fab22943ea401d80a6007291dc293247548f60c3822ca477014c1198276a47343b439890eea46f42e48539097246b0b94919401d84ee0074044523380a60a5413c481f9146207a918c7450e1e0f243ad522f88c60222916c6a1097548ae38d85550a7948a690985a8a44f22d443144df8f0222da26cc4d90102137a912c42b0065488e26085aea4430cbc1aa521f842e0ba410a521d8b6e175a90dc7bd113e1e9a90cc7450d1211bc3a986e50ab920463c38810a42f117439b521583220df2909d20310c548460a581e6a41f1d143ab87590db618c43a748079156201a906c4c10b51482e3a2885510ae1e243c088a7116e1d3c3188752a4131d1434582ab0eaa481e32088b7240b22ac4415203916a22ca900c14106a147fe1fe843aa3fb15c4235841b091947ee03e8083064d) (ReplayFast.packedGroup 6 0x2ce62ac873693e31a4c26b86d4938716d43438713138522a697d88a8938709842f249118b72270a479c717114123c648888f107420e5447949d18e2e4af24c8c22319f923c648889d10742264447849e58f8a064a4e8c39f1221270e30b8719110d267634786d09333139c2bf855e906b225441a4921876e0eb4490497f8afe1d4a4a5c3390e052446488839d129626444bf8910932300fc020922092ff0e4c4bf4873861221ca4bcc32b06d20d824b6c6530da922d638085068fd322d43f4490984fe34ba47fcd2300d523de17182e9071d239e0358d23015d2286348876c910f1a3c2fb48858b264b9a439c2ab05b11d062db8740908f21cc45088328e8318842eb466b844643e203ad339167225e4423866b00ea00f40218ca7133119ae42389790c2e2ce433487050cd600f4021874b0e82329c4ce4741807a010c3a68ca7132225b41d692c28cd72ce44238979267201d636586170bfe16cc3a587410df21bbc3a688f70cd623fc4e889f112fe2794488846d055a1c2c3418641110a221c450889510e6216c2f1841708da01d426d930125fe270c47385911203154c29e48ff807e010c3a587410df21c1428385531a26245c480890911fe11b42b6870b24164c02689c03d0082344a437c89510dd344e6a88d13058e315a47bc96d13320e6c47b4ca79b56362423c8c5691571a0c2f1478f913e1e3c035483f907e01aa423c6ef267225e4316864f194e1b5459c884711564d4467f93570e6a358a436c86d114222b26b1c3ed1ac54d5e6d586ef26a233fc2d38db4a6ab05f4044535385ca09d29a8d33d1b321cea426c84d0f73228c3dc534fa60e216a999c74b26a136660c393329157193c3348659009e015425a934f0e6a4d4c6cc9354913322ac44c86ec9b3336ac6cc848718f94d5637c805100aa1bbc2a189a31b6a143c6cc535380a232f29a7c659009e193c02a84b500a21d2c9a78cbd26a60d746b1535380a634ca9a7c95d12b248644b54ca79672211c4bc862d0bfe4ce43658ca7269e4d4c377873b0e0a19a42d987410df249b428384030b9221b445088ad0e9d1e463c8806aa6a736d46a886f90dde196c3278051009e014c02a8cbd18fa34cc17f8d990a860b4c28789288f5f22943d7534fa6722ce44bc8847194e1b2c2ff80dd01fe040c07c934ea6a3165c9198d92a69f1c1433485b30e8235446da8cff18ae31f40ba8035011a011c3a788af112a21bc2e585c9050e0b1c224934d80d602a4691c7990f19329e3658735194e040c6b1934f1aa1329e39a86cb0c5a4d32632c053009e01446328ca71a4634b428a848b13454d366b18d51269a02240c4934f87e233fa9a6c64f009e196c02982ff00a2358c6a88cbd18fa34cc1ae82d3123d4d1e085814ea4671d2c91993458ad215ac2b68bf0a4671d2c5f6c8751397301c2b88bf490eb15cc2bb8bec908f25e430b862d0bfe2ce499c874b0e821bbc32d864f108e1b5443a873b268e4d14919934d0dde1cec3a584d7139548ce377873b2466135c9a6c55b011148ce377873b0aa648ca9a5c17f02b14d2621b84baa68b16cc027805313a627cc4f382ff0d061c2c499896704c215b49a285e490eb21d49a3c74b0e9a4cd45e99329874e2e9298dc983077e259a5e5c36311721fe645087f890eb25e439a88470c2e18b459c933926362f2c037818302fa21d49948277006216fc37c9346a637193c42386d509ae03e403689790e6a185c31693391aee1d2c37c86ef0cb6193c3a6887507ae0bfc13b8031086a4d2429e931aa6931d2c37c86ef041e150c2cb5347882a141a5e5c74b0cb6193c0449255009e27cc17f8bcaa6871c2444dc8a111361bb23d1c8a30f454ca63a586f90dde196c327874d05fe0bf41eb821101a2150498dcdbd24671d2c2c48c19180615f460845898b124c6c60245898afe16245f948758e961d34994484792f2185c31685ff16724ce437786cb108e1cec9a1923300fa0dcc0be8874a6530f546bb48758e9a4cd418e887526514cd61d683b316f121d66bb82e910e94ca63a68bcd07222d9a43ac5b30e821be437786590c9e1d34996933510ea4ca2996c70b0d06150c9968540a68b4abc3ad53358e161a0c25b84b5265b159c20b875b255e178a994c74d177a4c861c88b5890eb1c2c34185730eb622ec44a887525e64c7e5da8393156548ce31686170dde1cec9a186cb0bfe16cc3a086f90cb2193c919831b2652022492583a505d201444f38543096a1a0c385933526422712919c62d0c2e4d0c3a6923317964c7c5e68af116f20edc996531f8e961d341ea931e97971d2c3a683d513ce24cc4b383b717954d0e3a5874d1a3b2f4c1c98ad8908f25e436586170c5a17fc59c85b326721d2c32c864f0a92347460c89f3184a4d0c2b385530ab630442cb808909ce03dc18d84b51646105c34387110a2e211c2f153438e96306432c864f1b7a15ac2b48c03182212c425b855701ee492a990c75b264226ca3ccc8a50f314cd62b393350afe160c4e28bef011203dc25b53358ace274c60280890b1203dc25b8bf29a3b34744e993429a3b25e439a86cb0c2e18b42ff8b390b664ce43a086590c9e1d3468e933d26694d0e99c89790c5a4cf439a9335a66a358a99ec189266704040444d1d8ada013c02a898313ce12d4341870b12ce26cc1df875b1176225443a92f30aa6)) (q (ReplayFast.packedGroup 6 0xfe4219539ba75213049cd88b0a7e71a5c38e845708ca17d29f8c1bf20454fbe20b81430a85030e15c80c30601439e87790e7090e3b3a9f6c4ed0e054fae14c8272a7d3060c1ba53e78e06150c08f93cca7cb205c20653e3a56615729f0c409101e01aa9efc45708b21cda9eec22327b743d4873850f1fc9175e31385d6a7a71c6c2aa8087010a02042768b392496117c9e953d9913222da9ebc2b706091bb642e86eca7ab026c06953d38a0e150c9e8c11502b14f3e08e93cd82fa05629e5c2a50c5d4e569ca8ba2a7930a841ba53c78f1a1f74131502da05a077c8d753c586020c0c15a8276a787145c4228858a7830adc1c351bfa1e640f40e491bea77f026c06d53bda6ba461a9ddd0230a1e470209fc13f06a14ee601580d2a76f042c0a887b90efd4bd604d92f4a76b026c06a53b38d3e4ec638b876aa75f152439f53ad88da22229d5c69f25c54ea6337874e91ef130447b53a78cde4e649d2d2850e9d4e8e07c80d8a74320d442d539f8d3a4b8a9cec1c10b5d4e6e3c285a8a733139c9cbc46d0ab94e2e76781c91d454de6151862ea6a711bc2ae5349823a05629a3c46d0ac14b0e33792c2a65b14fc29e84f502b14c0638b92f38d3a1daa419c833108a145a974c0f701b10f7619783dca5430aac42944b38ca212ca944c3f9086d49f63a2932c91cf00d4473488388d6220a92bc7472511492614e9248a42b013c9c551fd803e4d222ebc5b70bad366638892f28f071a2c3c14c658cc64a824ccc749242923de34291fc915716d49bc48a580aa3192451c74d11ed227e0249346913b16d445548858e96221244ac05326a5224e1508d9891171d144cc48898e8e4c0243fc17d06e921f6028927c84d70ad413548698e8a21a243dc28724ad21ae07e83268b9316cc2e445e38b6a178a123c039048d092601c8248848b00e4122440980761022205c03b081502b601a80ac815300d405440ab806a02aa057c035015d05460248150829f01240a741538092054a0a6c049029904be01b812e8173011c05c40bd808e02f205dc0470175030602380c0817f011c05f426580960992133c04b04cd098e0258262826700dc099440d80761032134c04b04d104c601b8130825b00dc096441f809a107a210c04d08411076026841c8847013421147578e8a1d5a2f2c5b50bc91df6445877c9033222c40c47e391161f8a3ecc88b0fb11e76445879c90c3222c43e47a991161ea2420c88b1081209644588248ef7227c3bd4823913e21ea40bc89f102d1f8644f87e08f7b227c3de47b1913e1ec2409c89f10451ff640987fc8fa3204c3e8484990d62122416c86b10591f3e43587ce90a72254974481d912a224a407c80f1039209e4078852902b203c41347f590c221fa3f2c8610fe91f7643087e48fb721843ed47c7914a20523cac8a50f8d1de645187788f27228c3ee46ed913a1bb2320c8890c8101ae3ca806a8f1b1e4c035478b8f1a01aa3bfc78b00d5005e3bf80168efb1df400b477b8ef6005a968c74525a10df63a4837c8e9f1d0c3a7475b8e8a1d6a2b0c7470ac115963a385648abb1d1c2ae455f8e8e157a2b1c7470ac5172e2d985ca8b9b16cc2e6537380aa4dca9bac05526e94dbe027936ea69701449a548f38e9623ca450c74b11414bd602792f4910f16e444348b38e9622ca973c74b25cd4b8e3a592e2a507014c9415279852649e293dc05324f54aee2db92baa4eb015493a52cf80a24b3a954c689255149ce3a69272a4cf0a4c933526b853249aa139c05304e509d6029827484ef014c13b427b80a609ea21bc055086d10ee02a843a886b015421a443380aa10ca21cc055087147fe02a91fe8edf1d2c3b7476d8e961db23b8c74b0ee11dae3a5876a8ee71d2c3b9427980a609e2129c04104a50e3e3a6838e847f16f411f44018b76100206bc04f01ad036e02780da8bfb16e42fe415b80a2056a0aec05102b90586028816082bf01440af40d9809e0362069c04f01a5035602780d4816700f4059415980a205622ecc5b70bb1176e2db85da8bf716e42fd45f98b7217e22fbc5b90bed17d62dc85f484a3010412842598082096212ac04104a9095e0208256882b010c20a43878e9a0e1a1c4c74d07110e2e3a6838a871b1d341c645dd8b6e17729bbc04f26ed4dae3a1936aa6cb1d0c9b24d138082344a3a0c6750e814ae602992b8a72b0e84543539385920b1471753918cd21c1496147798ef2005a9c7c3db22d14e3638b873894130b4c504538b81a602749c4c09f0cbd04ae035812b0f5e1e329c3d387061e0c445305387963e0c2456a5385886e16ec1ff8702a7071c0c093937ca703195c15e82bb0e064dfe27984f500654df632b8655014a4aaa9bdc02f004e11d29bcc6830bc94dde07c849926dd4dd624a937387fa10d29b8c6f10e6d4dbe04f80d4a6db013c02982fea6d71d1c3a48bc4a6d3188439b53678af615b451f53658e8e1d1460c53038e361a4c2dc861726054d5e9ab936380aa14fa9b0c5b30b6a306a9afc46b098212429aed1a707e243e290bcf0b05a644f22ebd2170bad4d6e38d85530e754d66345868316354d26015847326914d5e38d853f0a820ffc21a535189da141a99cc5770ada2fca97dc473019a02927d1c17f02fa1cea743c6f51ac71cdc39c818b06e9348e27e87029a2701c40118254994f3ea474384871f45) (q (ReplayFast.packedGroup 6 0x1e9c3de814ea5e3010c9784c8d806e00ec6464c2f806e00d461754998e9a51dc3a6949929372cf41c98a74a9331d34a4bc39d07222a6aa4ac0930165524e1ea80d107ad51e61ca9478a9230e84548548fa596141aa46c1130299522e07180e1215d522604880baa90f03bc0728ebca2db1134223916c9ed300dc01d80391ed1521617a83daa90711346d254818f1a1fd4307547fa6fe1502944c453251151f61188244a8f70ba407b831ca8f30e4c55e547787420e541cf8a66a8eb088c909c759242616baa09c38d28260e22a39c74d065e0e3432b8702a8e309dc17f546f82f6057aa36c0f501b151ae09794698f5e1eeaa33c1d31d812f461d88bd0a88b0e3c19b8160828b051460b83a12889514e15b9272a89b0a2c93b5445828a2b12a1ac38907161bd4329876ca85b1e743d9541580fa0c9297fc2b7071d2ac693b8ab0909b21342a74bdb831e0e325e8c14b0e2a5192558c8510a9d27ae38687568c7f0ee49074149823a056a0a2c145029227ac5e7819107564bfc2af863f0c7211bc37286eb09ce0df45ff8c0f261a163c45f875b184d27ae0a48ab1184e0ee43bb81bd0b3a166c3a689ea95630524111814517b6063c5f393ad181e163c5ff84c10b5e219c41a942d135b0f341b2c2b7071505260a48365272a0e545e8944d27dd0d960a48145288a2f6c36f84e703222eec5d4858f275222a4a1a4149828a06f49ca8149079221a445b92e10742514c5584145a72a4b5c431885d282a0d944d682230b5a217c3e89467179e0eac0c881e70b5e1ddc3b2844d02960e440a25467a5ae218c4d6885d282a0d9411185af0eee1d9442f87d110b21fe49ca83b117ce13045ff858f181e052c38a81e7031e50fc5b4946586d20cac1b149ad935a518e1ca946187422a624d6c85d135a505645e9414a41f22f4458920ea8bf1b6c3a7436586ca309ca2f839517a1517e61389ad837a05222d5ccfd0e050d9696b886310b21fe40de83650b56166434e89ad03222f3c5dd8223175216b49d387170a921b6c370876d0e760e949ca836728bb052c1b149ad90be4e5498687d107625174196839506fa303c31f8223029626b2a2ec3b11776516e11192108b57163c27685ab2729515ea2b8bb2a86b0644a2d45aba5ae218c42d882b28ba2ffc5e7822308de50d41c88b6917ce130423d85ab08061524a1d545d872a516e5d982230b5e515e2608ba886cb216442287f910b64c1c0de94570b321a749ca81490762303c273814b0e2a147428c84170a921c5c4e88b1f0e761cdc1b385ff06ca270c12d85fd1845515e42d8835037a163c38f92bd029250b65ff8b1f285a2f9aa1bc3d30ed9509e2a49400a82b4fbc9ca53ff8d321c8421885f48487090c38485caa7df0f2443452f98c7e0df25b5c3c1056226625a7c0e7015d26b6a138560829305242cd877717d211b44d68561031e0e7c5b58b49865e5054a1f49ad89da2174458839f27522dac382871b0aa60cbc0a0943b0e6e307c2e9835482934e544d68765076205245ed818f287e2d242c792f89693088c9ff86df27de22c43c285af073e2d242608b4e97b72f6c2b0858f286d052611183b110be4b5c3e88863073e16b42d7844d0292063c0f3814b02890526a1f9456828b079c0a281490a9e213c3d7813128b2412c0da8f42a8b306bc0d58f54a8af0e7c1d08a72a8ab0cbc9c09272935b4e541d889ad25f30e8497c8aa927322aeaa29c6df0aba11b455452f990b221743fc88b115621b6c3708707157629cc0a5832f02820d441b3836295634ea455449ad8e3e4af42c78223135a2c0c57b84c10b5e219495992e127a64ffa4d6c2230b1e4e541d883a1135a4ffc36f8ab107422aa49d492f928594fbe9d4839f169126b6276871f10b6217c42e92d7106a1f444588863135a16b405b854903d24fbc237868d09254f4e36f93a897ab1a5c2fe49ad8e9a2f544d693a90e0e2d3c197871709da4f4c9ad85530e06490439b85b72795514623692fea84f509c0f3544fa58a197a3f7c74f0fde1d5aa26d29f1751512e9c0838ca80f1a64a0354498e2e1dbaa23c093006551162ae855f08da06445d453ffa86e15729f3c7190bf927ae2a984ed0e3627ac9ad93d30e6e4ffc2ff93e71845510e13082d8a7cf4f2c2da927d0b6e14dc9f35441a55e270a984c71304c2270c9848360a87f0cbc1c4543d90ae1d5a950c68d254150ee0a08506a8730af41c54bdb8ac2157c23684e717b550de237846d17a950d631a8637077a0cb40c8837d101a4bfa16dc0b70d1a0b6a319c6330e9d50ce3d8812ea8631e3c3d3542f84c244f2a16c0b70d1a4d7a976c14b0e2a4bb2a15c46f016e1a34248542982fe057aa13c7d110bd509614b8278a84706042835421a50a1582a0fc07d09c550761978350a83705ec0ac54198f5e1e2aa0bc32f0e0550561c69413856e0f6a41fc83f09a54f4609e93d0a82319a4382874ea81f027406d540d8576502e15e92caa5df0f5c9775409830e02222fdc7190bf5501e21884b0a80b1c7434b876aa417482c2ae86350c721d3c3f78752a807480c2ae86390ea5145e39b85f50a92105c28b54018bfe1cda9ffc7190b7210c4276935b0aa64f9a9fbc5ff082e17d22fdc6130bf54aee42e855e8bf717d42fd86430d364aec9fb8272a7fb1a6c2fa53fb846e09429fcc6770cbd4fde11985d8a7eb) (ReplayFast.packedGroup 6 0x3e24832839d021a023ca5c812ea95f52548c385a522f95256351831ea4c7041427090cb810e0c9284cc289007201240b492768fa71c64381479f89f21c0a24ec1650216078409680c30175016e24e90cf00b642a43cf8105219a111c27f90c886430c14190479f8f3e432422590d300b642a422390cd0d9610f4271479f80b642a4a5980430f3e4334220844f2196434c151924a8f3f016c854843d0f3e1b2c271479fa4c6016c854843d008652cc02a80890536422c14a909904620a8485c83f9093a433c20a85030b7e52fa3bcc5cf08291486079949480b7016c70a8521093a52bc8674529811602f2290c49d219e019c031843d21a6498c227844b219a432407f85031eaa136c241849b093e434476080b3012a412c08681db291204b4061c7b10f4d016e3bc805b21160104a59843d018600b40108521053e02242948ec101f2433422394c1219114a621e802f0a52432c21f90c90bd7174c20a452989e23d5421e8ce119c61e7c294412382461c0a294c29f005a00bc21b85eb0c261c0c19982548a43030c084805b2116010424e90cf296610f48699263089e112c86690c90a423b0404682c90fa51486013802101f2127c06b808927ea49d434d826f0a5217da061c77900b6422c183849d219e10f429090d324c6113c22590cd2192030c03f829329923b0424f93f524ea14a444384e0a9934264869844b2192498c3bc8f552966019c031843d011a1e7c16993f5090602f43d3815d0f623f5c3efc10b0259030e93190d3089643241fc844f219a01547aa8041296610f46708ce3011203e476084150baa1e7c94493f50d32125432f82350e3200cc2fb80c304e51e7e24e90cf00ce1424291852b21a23f5c08594c88a43016c845829f093a433c6708ce30a42432c21f90c909f2174c3948703046e1e7c12a4521893a433c394849d219e10f46708ce329a21f7c29094d30e05148602a87010a42184c9c247df80b6422c14f87df04a5534e02d908b0f3f0d243cf54d180b6422c14f82510fbf016c845849d219e3384671823709ee1c0a3cfc3eb2171016e02d8f550ef3127428090ce880f019c0318069048a1f6c3da879f080b04bc00580a880b7101402d82c729661de430a8407219610fc86492f100a2013c7eb8ec1021602343e9461580ce018c00680110c29101e02d840529660154163877925e2432424e90cf00ce101c3d994d4880f018c034879d0fb202bc20382468ef3019c0348299054a426485c8231068604cca5e8244880b0b1c24e90cf00ce018c034843d21a6498c22590c907f2140c7aa84050f3602a4005800d025a10543d985bf0fb2091a202c49d219e112c86485031eaa52cc03387b1025a04240858fd700bb14ac0ae405b858e016c8699263089e112c86690c901f23b0404683f9087a534c2df841480b7535c8648447219a03e4760808d058e018ca68807f29ae432422390cd01f23b0402d8011087e432c163849d219e01a421e82470b7e101c02e85df0bde1f7c84c405d80fe18bc26b805c80b7023421f90cb058e1274867806300d210f4054879b0f3e1e5c3eb87e50f46016c123822f046242642f78275059e52c4241805d8aa610e202dc43f2196018c02e805b00d210f42df84050ef208bc11890990bde09d431782cf0d460c5aa6bc49d09fe433aa6ac13306861cd485c54d380c601a43e98011048e53463eb94cb8f3602a23e9c49d219e019c03185031eaa1856054942d02591276033806300d210f4228844d0886112486990cd219643241fc86151fae127407c80ff020a3b0470a90a9011a10543e985bf0ba6120c24d908b21a20b1c28681e101761e9c3de87d7029e004412354c18ba6094a504c23504a5127630a84492192110c8658055089a433422890d3296610f4978829921323f5c15290b906ba0a8c85483f9082a530424d849f093a4344760821b0606078450446158892432422190cb07f21134866845121a610f420a86151d82127c07c94c08c2b1f4c2418615011a024470a81b120951f4e22890d30892432422190cb07f210f420a85d3211616fc22690cd00d210d4a6085df0bde03fc08290991c2a42a411882d30fa5185630a87a70892432422190cb07f210f422690cd29964344a598063017606f40ed93492095185622890d30892432422190cb07f210f422690cd082a174c84585bf00860154a5980690f621f5ca6885ef0c2a4264044823101fe04141238e15058e42a2a68c449219210f422190cb07f2113486685051eaa114486984150b9e13f4021805500ce3384671928924ea4dd429d849d0cbe1c0c08f823d0066028482594cf821a04b2a66d4b1015b52ec05647d3858e09943e982468fbf018c03482d3011a099405687990fbd532e24d8537086552fea5f8f54a967156c867844d219a10f422890d300fa52caa5fc343297d53260f094c7913e53163dd94c38f5e04b2a60c4350c221372a5fc06700d20924a5e81328fa71e4c3e954bd8fb61ed2a55c08d295552ee3cc87a4a97350b405554b7825e51a40a754b580fa136aa59c4e30d8e4352a58c08d017952ae05d94ab0f4952be39790d4a95b044c0ca814f0f7a1f22a55c799015552a604980f301a948969bf947f0a7a055c91254a785360952a52c14106a20d54a51c29d04a552862b6943ca93f07f4080923ca93b071c0b394890226)))) (q (q (ReplayFast.packedGroup 6 0x32baab1c17d2ac31bc437e85b90b76150c2a0849b0869557e06384b6aabb15a4273855eaab716e42dd8523086d55666d98da90b4e33f2aabc45b0829555622d954eaaa716dc2dc807300e218baaa8cd050b8e354aaa7c0ff09c5553607f84daa7bf1bc49ef554b853a0952aa4ccfd1ac20fc46a655479b2236b42878cb6aa8b0a941ba5543810a020c317554188c61b2c08284e0aa7f15cc5dc53af80924ebc75154e18c86192c18053af98fa31ec026804b1e323b8c9d785ef0be61cdc39c852b29c154ee11d8338a75f012c771804d1e3231f463d93af04ee00b411d85332a76057202ec17f00b94ebe0268f19010e020c9d78f250a5610dc017815ca75f012c771829705324ebaa9ec4ed09e2057229dc81910a114ce299853b0e0554ee042808324a154e614b8276aa6f08cc1285535866a0aec1c353eb8bfa4fac2fa55338bba0a7c90e55318e4e1c0aa97c0f527a954b6028804f043954ae2738564aa531c3c94d5527853a0962a92c2090b391b6638684e724151b5e36c86430dad36662da8d98a50b05ec0ad4563a50a158aa91c69d0b2a4b22a90c3e322c9547e262846f0cfe198c3a788af114e22c441a92d70f0a12449ce8560aa3b00b4139551ba15e43341f290beaa3315d4111951782963f82a8ac17d02bd544e03e8158aa2310c4390853c92ff1c344bf550f88d61232a86c5ff0d51542e1d9929aaa130a6c18e5507851e03a405483170f321fc2a82c7210be91aae33386aaaa07184434786cea5c71a449715501853e0962a7fc6f309de1cdca7ec45f082953ee3fc814306c5146637086db0dbe1fe442283630a320d9c2a4873aa9f320b444b54f78cfa199426586a8a9eb08cc139540b8e022014a05838ca9e70f2490854f1831253be081822c98cb19f42b68c650ea553b6199813506a153ae379873ca8ab1d34a2a54e989b2138c07c84baa9cf1ca438147b580ce01a41b787b5025d539616b8262a9c70d0c12254e182fa1cb4a6fc15d29bb048408f87028f5720543d554d7a97e1dfaa6ac17f0a56056aa69c10b025d53369f3862e900b0cd415d838c8f6b20143da54c9887e0fdc09694af0811530601480b28fcf17841328423102a1f9aa5fc7b90f26053413181bd059e034a9aec0e7006a01240858790a617061c07a92f08d631af4358865e8ef3117c3bc44b9902a1f0a259c4b309712a7e0268049205d24de34b87728fcb1e343f2831692470edc1d483af16f5247649b8923077e2472506c5a723ed02b60568a0d0d464c049d984d921f21a8c8f985a723ee2a7c18f91869c17102440787a0953f532439a935c941b4c2c506830f26024ecc57e4a0d815a1a8c50684c5153e4ecc7054a9f941a120c98594050d4610e454f84e1020a03e48ba848b1de92a7e50684c50d4645f48ef848b1e3e2a7c18f4a0d8d46283426593b3297e0c7c8be54bfa6021362705c081010e0c9485b917d0b4611848c14afb820a138a506c0ad0d46283457d85a50b464ecca5f8e0b0102021c230832522f952fe18f91829c171c5c9808e0b22fa03fc2704e0b81fa537257dd0b701fa4ecc57d4a0d815a1a8c506822709a242dc71090ef01be3b3c54f930124c528363518e0b141950560419414a71b053400882629c174ecc18f4afb864a0a84151938c953f1a7c1748770941b02b43518e45216e088c2d285a322fa460c23094ab1dea03e498084e0815b4c2ca0294bf0e2e4c049d9876b0ede194c705808101ba040407d80f50872534c26284cb015a530454f8afb0aea2832a60cf29230e39cc1878311011a5332056d30b297e4c049d987170ede382c08080f5280a020421c94d30996131407d80dd037a07bca609081230e39cc1888f29012202b4a4454c18e2e1dbc98594bf26024ecc705810101ea5014040843929a6132c26280fb01ba1dac3298afd153f0c3c54f94c0a9a747cc78f917d23be0c3c2458afb0aea145450681f52071382e38b876b0cf21dbca5f94d30a92062411681bd03de07d40fc94d529ae382c78f54dd864a0a84a6dc2a30e71382e83d80912072087c0db81b50b6239ac7d6886702ca20747058571295b15aca564e0b81be02ec70587a50cca1e6435694d9862202a2a6bc4c509a2132c0db81b51c163a2c75b8dd91d4604340b2808f01561e6c3cb87b10f8a535a705d4d92956382aa6cd48901221e9c3d287b10f321e540558e031be2044c0b294d7825e0e440c954d5a3e642048218f29098a13442659489022602443d387a50f621e643ca80ab032639cc0d98fb7072204c2a69d3b3260252fc35194d52982534c18791f315eb13142658af4a9ab0c9415082a30e7d534ea5f93b326024c2ca60830f15f9534622c8438a983461c8c185a122f952fe98094b8a95f203c3db53ab82e2533a98bc1b51f112bf698b85690ae22bf298bcb070ad62bea985c6a3273e1c7c3b794bf27564c5c08181f509c2115498553aba95e0c4418793ab273e53048f98a570ad6296aa60d4af06220c3c9d5939f298153268f986a723f152fea5f94af06220c3c9d5939f07de43bca60c4c514ad52fe9cf94b98d46136299bc463266d52be9cf86a309b24eaca4a94aea96704749a554afa73e4eaca5792e30ca61c7c3b7918722fa42dc26284d1099616848c181b7153f39140da81ab1f122a7c0b2900903ea0f4c9a5811f07192a7e54f81b50356) (ReplayFast.packedGroup 6 0x54a633e9528ad2705acb49567388b659caadbc16f2b6d58d60729634abab0394aea55db81ca576aae6c44b2b99579622995e4ab7705acadd558f84fe563ab56c16d025952ae06f94aaa6170a9498554e38512538a0a2c56702895aae2bd93eead3f1c74b4f569b81fa5a6ab48c4a32d21006e09c801a84ab0a7412a547d84fe51f26ccc6851b31540e33a9502a963037ca5856a98536094aa45c0e52915521e078948691571c2c455489f82ca227a44ec70b1139221638f8884912b0a5444a54f5852653d29d7c047275d24de38e8936a7eb114c9fa537588aa4dd203ac64700e949e61199278a4eb114c93a52678082499ab53c6a101a20c12b52c71d27d5481e2da920725815a8e09180a303493bee0e381cb1df559a61999668a8571614a1552e78e2e4b9ab50c22b045202222c1c5830ac15a7e2c98936a63b0a8498e569d882a00ac059569b85360c9ab4cc29b04a114ee0b583f70a1e102c29d854ead2f20141c682b704e55a5622a849b08715a4e287811302a15a4610693a2ad1f00b40ae568d809205ac3c7568ba43a094a123c2850b8e08c412355a581ee035cad29388ad131c642fa5687801e02f2b42c2b905ee4e22b41c48903c202fab40c0f90946081c9da567f8d261b4cb3ec649096d59ee35084b4acf30a440bb878e902f00ec40b878f00121022b3bc0f727a91856329865d0975101e30a8406aceb0704ad05673808603fc0448025082959c63d894ceacdf03e406b566d81fe02ca917c2a3245d59ae05180a10cbd59a61988032accf148c2cc56658062094ab31c10509b55986251965f81f2136a23dc66f08da11eab2ec71f11414b9e3ba92e6a82f1d34a0b565b8d3e0f443b6565986620ccc9625657833e0674955565585c603dc90a565388d611eab28c6f30e75593e2dd85b90dfa1bc429e921b88aa10d25f8ca3d146e15f4520458b8b162fc42c28c068b17162c2c08bf486075744089921a85f70c0c32982faa46353cc3e888bf246159262c69648ac9b4aac1fc8703066a00ca2e6c8af10de1732b25c0f5276959269f794f30f9e22f2b23c6f506a1478679091eb090e4782b22c1950f8a1eb2a62c10b298957e622383f7090a57e23efc1650fbd590e29b815aac8319d42ec563f810601fc11654c3883a530c41041258866578c21b4123824a048ab1ec08d01be02aab1dc3f72c2158e62259276a95b00ec2239276a93b02440708167037e52b4a4e563788ae0222b1ac0912ba958ce047803501de059c0df80490efe1e2c3e2879903260e4cac5563183b25752b17c1f7045958b622a849f086552a625681fb295158ae0479618ac53023c07588ff2c31382e23c8e0b2c31523e413961e8037009c010801b005a523ab13c72b0e0517ae22f85eaac4b12e4210521ba4360532b11c1892b8d58862a794c3109d587e287854eac3b17b413b561b867604baa19d4330f4d586607584790155585e0f58158ac2b023c05556138e3e163cae0561188821072b07c2a5011158360c4960b81ea08b2ac8c189045953160b294c52b21582614b8374ac0f037c23c8489295558160f8822cac07023406f80baac031884affc6750da157f639294dc91e71dd447955fb88ae10caafcc515083923b608a805c91d723b447580888ee31a743b855f7865e147aafac01b00420222af9c019003e0222af8c3490e05577610195dcabdf1184af6c10309b557ae1fd8414abd31c6c38c8436abcf01341fb93e084ab0d2412a55e587f24a2421995e38d3217daaf0c16d299d577e04b80990cbd57762938148abb712240e780baabb30b5c05c55d7852654daaeac4870175574e0e982d3017157460e994888f2300dc3c855cf806e05c42268790ab9b0fdc2f0841eab9708149ea414982fe0522ae4c4ed0a8d571e01e80fb0111571624c84a50cbd570e23084e2ab831a743b955bf87a209ca9cfc58f273d0bb625484af0cbd0b8e17182ed0cbd56f61018148ab77143c0a755b981fe026405955b7821a0d0c09755b588b217bc9b955b3807205ac0248451289956c621c843b010200ac06b55af895a10caad6c02901a556ae13f8231049156a6152829d0bb1569e27685530a0d569604e82e301ad48be082922eab4700ec2249276ab43024405c4e4787da0f8c723559f9892169c626559d87da0fbc69a558381364aaa682c50f01c25272664ccc90b4e3312190c04f00da0c82644d5831a0a0d146444d599aaa16946ac559b81c231c2accc6a719d9565e0b88cf0815f11e407580aeab2b0d040b7812eab270594ac8c10b0299560640e885aaafb55f46c284471b492426ac089091a1d563e1a2947c992b05d40b68c94ab1b03cc04980d2ab17039cac4c08f0151529e2db85bd294d561e07880e318e156160fd8304ab070d0419f8c82ab030a2c1428d00aaff00ec01c8d06aafb113c2258d7aaaf355e43c5557b81ce03bc62444058f1e1e2c3cd87af080955e63d78132aaef00dc01d8c8a97f7193432a84b117f6325aaa5c34d2a9555d66d285a71b6155ceab98d49050234baab9c28f050a3452aadc4572ab555c6ab78cf119ea1684676556faade366c2d18da0aadf169c2d28dac991f32542d38c90990b1efc0a74bfb8b72326c6488c87190a1a9c64784850bc22feaab6c6cb279555ae06f9276aa9716dc2de954aaad3171c672556782ce053aab2c04d0092)) (q (ReplayFast.packedGroup 6 0x10da911c2230af2488abf3c71b0e795f960da8506a74b19bc37286db274a4e5abf1d29f241e1d5c42e86e52efd547e43288632566480cbbf86e50ead4c3e383951e8baf19d4310960126d2175c367930f0e715bbeb3596eeafc3040419357dfa85a1f7a952d2a52e455f7608e97db81360692b07c4632c1d5f6679481c720854bbe3a892eeafaf1a244bf57d58b2a4c02be9c5730e1a4baabe8c57d274d08f611e8338af9f0624044845708c212caa85c70f2a152f3627685530a811b7e36f874e952f2f341d08a96af9b164c97344df876615b42b084df10d15f2e25884b501a2166a16fc29504720b7c13957c98e2e1dca9c6c7bd0fc24e32be3c08d01715f160af81590e365372be1c45d0086013c07b931caf830cdc1c757bf87d24642bdec171021a04aa376c747275a139c37657bb8efa1f2c0c95709856e066cb8457b982820d52bdbc141283921b6273857d26a5172e2e5886d28215ed643385a8af67042c3c857b188da214a96ec74d25b95a0e0729682ac630244b1855d381c6574a36cc56d0db15cde33a97368bcf1c2c2f357398e3e5ce2121c66d04854c2e027930a84ab08dc12a54d78096535ab26c0552c9953e6a7c847f88da11fabd7c46109b55c9e38e97268edf1dac929876eaf5b08e413d57ab85ca5bd2bd4c0d12459594e2609652af4f21942d457a58cfe131435457a38cf61aa2bd0c74b0e3e1c0c2a3852502fe53740ac54b7821652da96fc66525bd5de63909778af3f1974bbe579d8ada305abcdc86d0e9d4be61fc8414900f201c95992f8ab0b07f4ac257998d2612d2bcbc6e7272d5e5626286acaf2719f435457918cca2aaaa87c4c12a1d5cde3479736a89f1a4ca27578f8ada1fba97cd2f90ac954462c895109683132c5a0578d8aee4b42bc5c14b15795e2651f814b18095df6350977caf0f49d42a1578588a21e3a405d30d117e202c42e84e70afe1d6c31c8564af071a5417f57818cba0bfabbfc56d272d5df606882feaef712f436a520d8aee4832bbcc4310a8d17e634785f8aeef10a42fa5775882e1232bb9c19702ae085abb8c17902b9541634d9504aedf0cb41be576d823e0582bb5c65105fd5da61fc967aae6b0e2c3299734aecf16d434387ecaecb01440278212aec711ac9fbc6a927ee1232bb0d4dd02c15d7e17d829927895d760be815caeb7118c26d5759853209e2babc65d06015c162379704aeab1db43b797538d3a1662ba8c6752439179e34185e68cc3198442945dd8bba0222ba7d66b03755d3607a80d4ae9708dc38157498e3e1c0a425c3630ffa212aa21c2ab0612510aba3c041007e0d52b57c1792d5d5d161db929aa40f1a0c9035743a1523ffc0e38ee6ae83034417d529b8d164a6a10dc21b042e026c06b52dd8d2a4b72b9fc4590a7d5bd614a831c89e7150429f86f90dfa13d427980552de95cf63a5869f25b9432e04090caae773c940e3903eae73164c3b757378c221b4ab9ac71f0b264b22b7ad6f50cbd5cce1979728ae63084c3b28214adf3042c0b296f8ae575cac53f572f87a25cb62ca95c0a7d75b449f5572b93f25c6c5285729879a4f02b93c6970be95c6e38f869f2e355c9640e8866ae470c3cb91571b8b265c6ab91c6810d59177602180410bb90fce11183b107e55c861e79712ae3f1c7c29e571d8d3e5c6e1e88772ae330c3c3408544ae2f14840dd57158d2a0f6ab89c19b287d5c4638d832f27025c3a3e3c7c710792c4e5cc83af16255c3e197838cae1b174433b545d8e2a5172b85c2b72e130f2c1c557078dea1cf2b82c68d10a517f602980550bf91f8e13187e30f7d5c0e0438274ae03280c1848a0eadff2b841848a72adfb2b141848b0eadf70ed416d56f9a8d60532b7bc10d025d4a562da9294929700bc018894aadeb0ae415a8032ade74c1c6cc52958e22226a2f2c2d9252a17922fbc6970e3a17da31ec74910b2217c44d930d0c7a0df2b78c02f03495bbe09181a4addb0e4c56356eb94520e4c50256e98c921b4ab73c08300fa0c72b72d0b3208e075c7e956e385420c72b70ce7903c23cb2b6fcec303c23f62b6ec3fb08e93bee77d90c31faa078475f4efb9df640440e78e92a5bf19fc96f56db839e3a42b6cd1571de24f340e39006a5ff0f3497f56d78e36150285cd15107de42e209fd3cd027e0562b6ac7190bed5b1e1e5945296432c84b638ad6ada72e941d78b22ada301542178032ad9f0a5c13a56cd85460c9a590c31106122c82b65c051009e086ab64c105064d5b1e1878a62ad8b14949a58546ad8700ac06a56c183360e2ab5fc3e321615af61f38f50ad770c14b5cc0f7064d54ce2ee953304a14b6e35092daaa530ecca9456b7856e0f2c1c753e38772161c3ab497f92fe139c2bf93e3116d5ad6440888c8ff70d8416c92810ff55ace88c82cb1cb55ac60be815aad5f04540ad45cb8cd21c142e5542188da5084a0856a3900a094a912c5912449512e3a6944aa4fb16d493e52078e8a481ab10c6592d45579e0b89620a9ff10fcaf3432180e20c823e9c5b90fa513e627c94fe8fcf11143f353818e9a4e029c2c0552709220e3328882a4af11b492b52498082492229dc4430a7559e622896788607074c18155f78e9a57dab18c0e52c6158ce0899632aba70244ae952318b1a48c2a9fc56d2a7d53ce2c694f2a6bb059c9ae551f8af2547ab52c6972d49) (q (ReplayFast.packedGroup 6 0x13c0298304a7bf154c39e4cbb87620e9c515494f8d92253a59fc5b90b7a0a5413b49cb807e16f42dd809b022e00ca4a7d8472d99245e2dc85bd07470a6413b407b80f6245c4a889f307460e644e58986922f01ec48b894f14ee0e4c49a8b3e922f0e741c88917126a2a72652cca519761784657407b80f61bfc90053cb810a021c1ba52a78e0a5f426b9cd731b15343e6878ce89b7716dc2dd84149b67114c20a4d979b2e11442278d9a9b2f520c6d84d758b6e16ecaab4d739b4a17846924d0f99a6178467c407b80f616dc2dd8d0f010e1052687c07b0b6e16ec20a8b1700f61bfc0428505247d30761048304962f0a742de85b704a5173633487050b9a5042523c44b08a235fa4c8c6fd30a10e5e2dc85bd2a7101ee32b86ff132201ec0d7838d072d01ee03d985a9323617403dc99100f619343228733148e11843674a478316291c4c8807b0c9a19142dc85bd0b761ccc36786d10542041413b95f52be623c4019887713d234c42f08d96948f01ec6df8733148e01ec32686570b7201fc14e82a1052e343c6a48d2f058a2a2c56983ef07c2098467c8d7314c6284c17f4a478dfa141c0c1943b06e927c64b589e904c224e24c8c5bd0b6e528c3bb899093bb0a84b64499193e216e42de82a104ee01ec32a85b70b7636fc6c38d111a62171c9b88c1d173e062c13085e113222c5c6cb8a4727be277421a955b25b5307eab48cf893e301ec2db8dbf1b0e34446a685c7183e0c445664397a8ee0e5a4e5c6570dfe61541c649358cae1bfcc27459f84120e3203dc9350e621cd42dc85bd054a09dc32686570b6e01ec17e830501ee167c91e955908c655b22cfc64d0cae0bf437886fd2d4e6024aa095592b0a14f44e5407b926a1cc439a85b90b7a0a9413b864d0cae01ec31589f10d960bfc2cf977d0422082c9ab89ca8b3f24d432b864d0b7216f4152827700f627c436582ff01f2284c31587310e6a35d4ab08db319fa168c6dd84a30b3d35d60be95f52799284e0fc923c93e301ec49a87310e6a1954aac985f030e4c44a4f92db30ca272a03dc9350e621cd42dc85bd054a09dc378864d0caa195c2db95532796611c03d93372ab248f4ac292db13e2272e4e58dba926b619c39a82a52c9e0dd46ba893530c62bb41d88a12926b35d4c33893530d2248a49ac6570dfe16f42dd893515da24e41d38af3254e0e3a6bac7311aea619e39a82a50cae0f54c3383dab0d3195c152873530cf593cc058374ac9f1bf42db85bb010a060c20a850693e31cc439a85b70c8a16e4c32955908c655849e5817d041e1b2cc1b89f12c9d619637886fd03fa07d42a058638e62195c93989231ae961866848c3908f2341a5a7c799169d617e32686450da61cc436a585d8dfa141ac2dc6fd2875616608186d4b0af30d466b82c7199d615648d89172cad614e14c8274872f2b645b6839717a5558e2dc85bb0a5610da992c1013095340668085c71a3d26460de9311132127762db89df13ba041415086f10dfe1bdc2dc8455264a4c74ab19384b0a31ccc283584facae0e32ab4d569199d5e6e0d981a726f91726bcd85c8b09b01ec03986f10dfa1bfc37b81b503564e0ac25c1f50459612637886fd0dfe1bdc0fa81ef2705611e2db85b9010201fc31758098b7216ecc04584583560e32c21c6a71a995676ace8cdb07d6335ac20c5b70b7a5aa2accccf92b32335a6b0cd6107da33f2c1fc14106a55ab600596acab070474ac1577788c2138230cc6192eed5d1e32586530da15156ba39454a6470404b7152af88c24c8a2f3d2f7255e179a88ed17d223a0b1c735567d8c8659f2c1ec5530e6d60ee2b78560b07323dc4238d98b06f18ac3168088b06b3c7c24591deb06747cc8f484871e5160c62b584c12f4d60be38f84ed2c6d5e9e9e997a6b05b4d044c153d3a5664b849e993968e3b1a5c38e85fcb0571a4c32484970d9d4b1e96d92c6b053115c23084b0b04f185cb44582588ae01742959823805e10cac10c29704e54c161559304ad8b1c3c1d98978ac6f014402a8546a69f1bd4b6252978b424332166c2cd01514a46285850f208521de02a96368ffb1a3419683a70e2a098494788770f0e1ff494b9290911311bc444934f251d5a1e035878f102a1e9cb43841e892711bc43693a10925202e06993d5287118ee0e08f0686fb15fc273880b100e0df445b863b0eb5607e22a8436a51f1c44947581d8e161d6a330c5b30cc1606e1d49168890303dc192447d890218d423e5819a9ea09cc14b834eb02f0cd415d838eb02b0b1c7f45813a5ae480c2b0855f0c721b943ad528f8d0a4a3a2c1c46f0b05604604a8032b01f2014a52580d8bce211c249580b83365c3a4e5d34513952dae18889f48ef716948da40598f621dec02c812e90133bfc80a81c7218d15963a48585032211bcbfd880910b62dac3758564b013116421a56638d9e598c36848a9915216bac03d16f0b8e443ab25c1ed2c952fd62bc8bf4915322a4a0858058d2612c2a01d2d72805600e21584b0a56319f49585801876621a2bffc68b076e1d62bfec2ab2409483e42e920eaff70ac4b82463d8c7a1592a35c10b02ca51aabfcc67d0eb15fde3c292d2a54b4a949d457f58b024e62bf9c59525e55bceb79885aafe310ac2a349e593ca1eb2bf7d6e726215f5e23797d6afdb188436b57eb8d221c5c2eb57e988ae) (ReplayFast.packedGroup 6 0x2a3a68fc345166b2cd45a8839b14d533961458790998703ecc344caf9b7e610c6d44cad989a31242d08c4e99170f0c03d487580f61bc437e85b924ea151c9a2887498db36842438d908b931c1433485c89397551c4e5850b0a1a32ba4e5cd8f0a2a32d20b1c4890916362a08bd4bb015101de22b956280230044645803f02c6045c4e58c6d00ee05e408a81af03724df4106815898db1bc437e805100aa150a622c113029d272e2a981178022322c08b96af00ef32b40088c8b035e06d46618ce5139601da08bc163022e07dc1078ce507c6359208bccad022e3114661411782c60044645803f022e245c0cc8209255631b46b28053293e347cb278d3b86be247a622c1630022322c01f86570dfe063c62281b303f607f41c68d6506f204dcc16937c9a0f013ca234c45837a339403bc1130022322c0dc8c45011e01dcac5879b0f2e1f5c3e2819307220fb4c278d531a3e552ca3e8d06948f1b3457d49cb8022322c0df81c71986245c6364991822a4aaa0b1c011191614046c08011191635fc2d18162922f013c4e542458b7216ecc0f4163836a3392094c7992b1101de16582c900ed004600889911aa60a3414480779a766104683401182c626446a9816f002232b40858129025e616c03b41299322354c2db85bd067661b203bc10b009235ec4c88d5302de00dc2dc85bb0f5a1ecc3dc9277087a55f42208d79086e14240a8835d122e347a008c1631af626446a9816f006e01446c28d870f66291c03b8c6d008e1e2c3ea81291a0e0d0cadb812f1986042400882452fa20b2c62257d18b7a16ec01e98108253264409486ff06a261d203bcd870f6601444c88d5302de16dc2de80771a0e0104ac18cc3021a04bc19d825680ef361c3d980771a76058c6bd8a471b0a01444c88d5302de00dc1a195b7025e330c00280112b061e2c01e87d5188a0b1c122407780a226446a9816f3082341c1a195b7025e330c08480772b05291e4c88d5302de037407880e501d603bc69d8c6d188a3394523809303e6347c17380d29b0f058cc2d8d86a4c70a5417392b89b0f058c6bd8d851322354c0b780370de249dc0268d791b0e115c22c873c9b0f00dc0b18d7b1b0a26446a9816f24ee011c636804d1af216e42dd84352ac612b46bf85a11b01361621e844d088261c46bf41639322354c0b78129006e1bfc6c28163198604346c3833b06a604bcc2087ad0f6634ec3d1926318da011c07192770b6e0fc41f28ce51aca040cbe8984b195a574c9338d1eafa306240bd97d0a4c7264409486ff1b0e0d4cc208d3b1aa616dc2de80f907e20f946728d6503f208b404182529b0f26446a9987719ca6024c3b8ce502c6330c4c88d531b0e31b404892629b0f0f9c6c398631ac9498ec3b8ce502c6330c08689911aa605bcc37812f0f5a1e8c070967503820b3c05d84831b0e1b3493158779322354c0b79877148e2cfc68f5879858e61cac3bcd3b13220fac6a958758b6e16f412b5873811e03a4054586f9322354c2db85bd30db0d0c12b8d0682c7058c0d58ce482c726446a985b90b7a0f9c1f88d871aca34ec36688951a3e058c167831e9b0b16dc2dc827d05220a346c28d3b0d96118c31749919b0e04a44c85867811a02a203bc07703fe0562c32c2e92b95617e3d795e0b0a30434c28585b9af603940758c6d0a423112be8c43d0de21bfc37b85b91afe110cab097d0b0ab071cbe3557f83e608b2abbc0eb0f154f1e02582850f15291e0808a4706ba0d6465698691ac9291ec208a47278e3614683823105060d9c37885b90b7655dc043873d30ca4c441b781bd0ffe1ee43c982670bc235e421b95630a12054c65655778202058ca51c2cf06394f1e1b386f1249b062439e4a478202058c16782a31b0e1b241924163aaee291c0b1817302d233946568051022a617ca514a47b0b6493452382833082012c683957f04624f1a926ca472aee0a0c02585b70b7a0d741ac8cad1aca04549e8986d037a082c1008ce518da330cb54817330ce5684abf9430948f0a0c2db85b9087a361c5238cad06ba61545238cad00ce018c21e8d852afa111408286cd1af213849268483093e360463681e1017e4e343d3586781c2039c6368c4504160ba404980dd01a555dec378ce53082619c1ae8cad1916341c118816f2aee0a0c025985b1b0e291c3bf879304ca253c6c285e11af261cc22a84571af6169c6bf58738b7216ec21b95630a6e35fc2d18d80948f16dc2dc843d148e61546c24a47887a291c2229871aac635e2c37d84130ce0d646b2835d195a0404c34c17b3095619e645816f0506341c118834304c61e4c3ff836e8257042c09558658676529c19f8d06b0b70a0cc2d8d0704620fac69d986530ce33943c996cd04c632b41ac817b264a3592c33c7ff30ce31b407298691af561b61ae8359195a3594c35c17b03ea0562c34d86519ca616c683805f01ba0a0c19f83df06de361c6b2835d0d9a32b48fd984ab0cf6194672986707be3592c33c1f905d25fbac32c3e701c203bc6b28d8718da35ecc31c2e90d9a0c7ac2fc1f32621616ec2083eb1a75615615186c90c5d61460b6812eb09f0e5c59f8d5330130fc469d57d1a70a35e2bcdc2cb28f95b36141835d04c55a9e0cc92aa95cb0ecc572564f8b7216f416782d704f6347aab6c0e101da319aa51c03f2f35527e32686572907))))) (q (q (q (ReplayFast.packedGroup 6 0x290c10680cb0ee6322c58a401781ce0e646198c5d01c230ac9318c3b2af604446298d65188e178406e80110de2193432b86ff0b6e16e4c208c390b8e005c6948c43071e070c54b8a43041a1dcc6bc8b9a802f0e640738c5d01c230ac9318c3b187208c4008957b0222314c2e38c2d021a359462385e107ee015c031803b0b6e16e4013808b1036310c0e180170efa290c40a87cb041a573421081950afa313a40dc0110222314c61c85c7185a1bfc2db82e904165a449e68c4f18820d4c0e28343142d0e6640d8d2b0731206e40d8c5d02221bc46a9873718df1b344ee481b81c234ac6b78c6f002231740888c790b7a16dcb548c610b8e00f406e85b908c2206c62d8b3f18c617844ec931d18d20d745cd481b88c200440708d2b1ade31bc1fb8c5d022231e42de85b72d5231842e3803d00c60374028817f01120a5463185e11b02206c2054d8180c601843fa860a9993017c0318cc89adf31740708d2b08aa553c3668c7a9acb127c6b2437d8e1e0cb41be4d658b7216ec90d4d2b812603740594d2984160ba4069411188c60442664ccc9029d34861fb841c8fc71f8c0a64cc98f7e209420e4c5daada148462e4cb58f321ebc6954c9581ce5784009d42d2c29004600884ff0025323e220927695ff111493b404387da3552009c0111906354c00980431b620a141cb8d28921316dc2de95732d522422021c01315fe0a140088d750086323c2d38d24991f0e5c6a94c758b6e16f41298d0295ff00446ba9575008521d607b986480272bfc0088d751b2e010c2dc956f1a42313400992890a6e141465a935d191d004e6a983671a4231d457f8c4d002235d46cb88751b1e010c0088d752ade366c07785b70b7610542828085192a323c3c5806b26ba32b43cc88150f2232d4664800b002656f4055850909825842690c043002235d457f8d9b01de354c6cb85b70b76141464a8c8f082a114c43a8cad0362332257fc043044e010c2d38d53002235d46cb8aff10ea05d46b2803700d6209c690854e9acb010c0088d750a0a323a695d6ad015531d601b8039006a31d46164875872e21d2690c509008605d40088d751b160134285850f1b4232c40be95bd198a32b42828c9095ff2bfc0084cad821a1e4264bc4b50b3131d661c954b18812646028899098d70704b1a4c5d81da039c61f4b1782ea059c65a49cb96920f5a43ac04d009634821ccc0ef2b35043e10884b080872c5c0088d7509fe043c6b281ab036e06d46dd8085010e114c6cb80f5009e010c378864d0cae16f42dd8399045a00cc0fc81f303f6032c97d95650ee6272c95c88751a5632b46d08dad196e36dc6b78c97050a0d7c01a80eb02e24eda087cb17021e004402186f10c9a195432b86ff1aea31c40d581b71b762bfc62e80a5071a01cc0408085309a31bc25a92ab045a07d40fb815718d631d43b98379268a12145d74d659906004258bc011021e317c2db85bb29fa35d42828b1699c30eb454b4b1799f233b42278c7f0a4230d40758d65162e05bc0b88cdb2f8633c258bcb17199e498c6698231009633e4145803900861e2c3d78ce1299e32fa670d26319a603dc02785bd0b76026cac18033193e0424a6b835f30ca33826b2cced0a4230d40758c7f19f2113c58b8ccf051600e402780430c9a1914acc86d330ae24346b2958317fa327a6b2c90d186a31fc65f95890f361e3c27f9596962f2c5c6b248518f3a21426bfc2a524d935ee97d92aa98db1bf437f81f303da049a1ccc04f0dfa1bfc1168aaf03e6049a0b1d31d0e71043e008810f073200446bd85b9090649d40b18c6d016a16dc2dd81b7082a613404080852c5d35ee6ba80109af30efc03d4bf982ca52da557caaf04591736623848b189d0e662dc848324ea33a424385cc821f00442db85bb021e0e646d98ce8873300442db85bb2aae0e62557c1972d4d0e6600885b70b7653f40da81b7073122565fc8aaf07362ec21ccc0b515fe195432684b5112a039402380430b6e16ec20a8073010e11740d5937d126a0e625a6c79d01512bfe2db85bb1b6522562db85bb1b66362a087c011021e17340da8c831aea36942228655082e193405a84b50cae16e444a8d6915fe2cfc6b98d25060a0b5c5804aff9ad2369405a864d0cae16dc32285b90da6350418082d515fe2c043008b02912b324432a864d016a12d437f85b90b7a35e444a8d731af63554c208d0906a60d0c5a64d7b8b7226ac0808043036e612491e4d799b4a011c05a8d412b0e0a3c6b284ff1b3605c45fe8791196204240fa93cc9acb13fc6a9c6f10e7930a60c0822c97fb0594bd94bf7820607640e98c4330d230c259ad23d265e08b2088c5b70b720442456c103247917366ba8cec82231b2c9bc410f966a004425e8655082e193405a84b5190616dc2dc85bd0b761054043810f02222fda087c5b70b76004425e8655082e193405a84b5166a1054043850518fe13fc6418cf919e230a407280470b7216f40878bfd022309dc687410f82e200dc220870528221734456828b2b9e01ac0098111021e205420f92952c21320e2db85bb29f92cd60088655082e193405a84bd096a039402380430cae1bfc2db85bd0b7606dc27f81ab036a02941c6841500e6021c22f80330733042437f85b70b7216f412994a50732347c68595cf04ee24221cccc2d19060b2c59a8ab30732) (ReplayFast.packedGroup 6 0x5b440c49772891f2a7c247895711860efcb6885c112e1123e0238045009a123c344883511761d4c38788c10112155ca3f44dd953e0ff42348045118e26bc26e851323fe09c449b8963006627bc1df897b0b83068419b96b68a27011c025804d08525c6c4f089ef0d0a603226ec8c707fa01149b984330be609bc1388937011251fcb68896313de06241df8217034225ea1ccc0471d3e2a7c35186a700f640d2122c6a300963fe40238e9f05ce0a54240407b88aa127c26e4079806a011cab54041a9c652f4adb403d81ca52b200cc017003200f40db8c9e807f561c63380e51a8100f600c81b9003206c400c801700be004420186fd0dfe16dc2de8127007a00fc63f8c5f021603940718ced19ae5aa40888b3f199e307c6698345025e52f4ad5403f836e006201ec03d0b7a16ec6834019802e004420186fd007e03a400c80412fca335a020c079008200640888c6f26e101e602081110032354a020c019007e03a406f80eb002e037400884030dfa33b46588c711a82498c69280791aaa0d74a118d9b19621bc432686fd0cae1bfc11681fb03f207b46d085410ee601046b44079a4c634946cd8cb10de2193437e86570dfe061c509822d1ad207ec0f6835f1b4215043b98041871e14345b983ad00f5006601f80e901be03ac00b80dd0caa01046768c711a82062400c80792ab6091415092c70459091637886ff00f21bdc2dc8457270a142401f80eb008200640748d4101be31c49318d25196235541ae80eb002e33b40c480df18e2017c06e86f1045a06f40fc81ed02a635a4b968cc50f7601ec089808f0f2a0eb40c94079803200fc06f80eb008231c400b8ced031203a46a0864d0caa12c40fd93108033010401f80eb01d2350406f8c7124c6349400b8ced031232c406e86f10c9a1bf42dc801908ca115c6d28d7300f2284c1168d6903f60d7c3998da10a8e1dac9a28b9280f300fc07580e91a82037c63892631a4a32c400884030b6e16e46aa835d17362e042e3984130c100669318d25009e062465880110b6e16e42dd843500324c740448d5505360a8c1ae8d091b4a35cc2e38b9a8033362c65886f10c9a1bf432b801901ae0354ac2971d1b42151c03d85150aee2682020c0792bde0044020803f01d2037c6338d651a7a0fdc65480630906128c6a28515083a20843d787df0a02321a020c03f01be037403c83991aca044463c846100aa091462d85c118d22cfc631835d0082062437886fd0dfe1bdc55781b52705010600885b70082144c4af45c18a12062402f80dd054249b41168c59037a4caca5b4399967e0e642e045cd8022100c2e38d012aa20d7465145c182221bc439c86cd2b850e660c4822d054211842e086cd0731170632686550cae138419295852f510e661cc8c7a8a27171c6304399809e0886478931c80f3118401f80e901be005c06e8c5f19ae01e425184e10d9a33f203ccd65002e04449318d0f19f233a464f801108061bc437e85b70b7233d42a3851518126104ab4403f8442311c00b8c35073200fcaad81fb18560394624824508aa558201fc399037a088462380551862005c61a80dd0de21bf42dc85bb0a2614242a0803f08ae30b421a889f09061efc3d485c11856038c61f85cd309207bc03c8c330122528c06045cd835608722e0c055002e30d4378864d0cae1bfc2de85bb03f207b463680cd01a2310c1c787730066248403d4513989e1bc437f86f70b7209149c28c4908ae1684626403f8b72088462385bb0de21bf42a08457086a005c61a839900aa00fc32b81a7026e35ea1ccc017186a06d437e8011080608846238399189e556c28343998442311c00b8c3501ba1bc437e8567073256442a043998022100c37886fd0dfe1bdc2dc938508ae141a110cc3100221bc437e841707ee0884616810b0732159c28a85470a2617042e68c2b03c2122c66445cd8a2a00441fb8017186a017c03180dd2a5e4ed42418cc9083a078c40a8c430f860bd40a88c3b06ba48f462045c18a26145400883f71866075c664856b1471144e28a856700220fdc20b8017186a1bc432681bd1992173461581f90ee615dc03d44b98022100cc2e43998442005c61a8c4f073230ac0fd84b90022100c37e81890a0d12e600b8c3501ba08b21ccc22118620e6400b8c3501ca31240718c3f185a017c0d58c3317ee52dc19d8345294e30e21ccc0e51892038c61f811118a6005c61a8c2d021600441fb805f00c6144c0d58c3317ee02443ef94c90f5a1ecc3e28819032a102c2e092568443005c0da8c34802f018c00880e701c231741cc957b185604449318c531876359462383f70bc2005c61889171866044c0df82211036108425c956690373594623850f0a023132110c39901ce005c61880632af603846158c5d24c630ec0888c531aca311c2f08917186606fc110801107ee013c06e86ff0b7230b440d850f189a118498e984118820d4c61c834306ba2cb248bc0111aca311c1fb89172d0230b462781cb0a2a206eb12889e802f039c1cc8c5d2af6044462980e11856498c61d8d65188e1784110804f2b06005a110c0110b6e16e402089d70b8e30e200bc017007e26441cc80e718ba03846159263187655ec0888c531aca311c2f080110b6e16e4c208c390b8e206c10582211485206e61986f10c9a195c37f85b70b72310c1c781c3152e)) (q (ReplayFast.packedGroup 6 0x11bc2738833091923c647892aea45f23c4b2b493591e224d2913c8f1306d489647896a090ef23c443b521b91e25faa2ebc8f10bad482e47897cea3ff23c4a27517391e24faa279c8f109e540be4789710a04f23c4b2c501191e259a27f5c8f12c9936ee478940c9b6f23c4a054db391e248926d8c8f1289536b6478937e9b5323c49c04da191e24df26cdc8f12679224e47888929b2f23c49624d9191e24b2a6c3c8f12555361647892549b0323c4925403391e200ca044c8f1011135ee5cb8c15180a1a0c9184d798d225c52051c0a308e935ce4788935282d35be3a597489ad3066c1e797349acb09e4a1282990e7d3556478940d0e02502c1c3818f074a50f26a2c5b30e120cac44c4d418dfa1bcc37c97609a7b4e2c0ef81cd1fc934ae0b4814c80b300dc02c4d298cde4a9263fc04d18fd312662494f4996b039c65a4d25865e5152249c57d09253486380934e9a1f15b4a8f4d078ada5f8a680c7472ff500f6023803c99770ecc65d4a1381ea284a67ac58125d933a60b294d299930434aca490181f2240265bc43f1a4132c614c961c931b11cc4c6495788ae255a347c0e12ce9186634786189953037cbe3407b809201ea651c1bd2db1323e3a3970499171954b104c85807653fa190c05306411f9e14287e6925f15b4905481791e21194151933c801f11e440b879b0156000c007892e98ff03bc6474c7b83c205940858515181232124fdd6eb072a0e844fd4c7998f2435487c81e51d9d31e663c91c5039a3ca263cc1d1039e3c2a638c71b27d931b62cd8c6980aa014438d85532545318e036801f0165318632186490969317e0e681df1fb9317638d854298b7143c8f04c59a05e121c81a4c53839a072474f4c4f80de01b41164c4da2e6438c1f8919a91ef4eb49d088f6989323c434a923b0e32175c9334c47823a544c9ea4c43812203840e287ad0f461f14a44856b032931062939428987703d491e4c3982fa0564619c15f0a7253724cec99d1cca110c72f499d88821134730461b8c362672618c2c930e530b62bb856b148130ae478960e983f06fc0a74c098f52209405d800f08392ff61fb843f08152fde14b818306960dd25cdc447007603bc0b9878a972707dc0ac4b81806a037c3bf4901893e0352423c4ed0e3624022f1c5e3108e123259fc8f10de61cdcb2882a528112c5606886a107964f5a557c7270245291e2308a46953f00dc01a8dda948719fc40e883509865d8a4f7c71b307927864f090d507ca431a4f0c3f12f7d276e0b381731d25275e0be97c4937f08049e749af807251324d0c33306a926560bd811d2c2d26460b5814e931b0ae406780a492f723c4044931d29b5058e4788105245e058a4b8d0bf1d7e121c85e49638cea18842ec495f91e201449aa49578a5601740178436925f00ec23c844727c1248675e82d7212924661a28f88922f1c5c964490d839a077c7e9490b9c8a0b2c887490584c24a3a47cd105059638d2471c68f304d23267ae8fa90b4e3eba463c8bb103a5e4a461c7190c2e358a355c67d0d5523060248bfc90431c6430b873690374acc9cb475b8e0a4ea237bc46d12fd188e2d993428be70b2488545f1a44e4eb22f3c1db03a63f822eececb03ae3a3a289c3452111137682594671fad1206145844b26b90ff62ba951685ef023406f81172f8d0b76029804f0cba194418242458cea188c2ee407b85ba2a7c03d867507fa091481a804b1ff20b7403d867524ce3fac2898dff08f223e44c682c70b8e401c35f9040848b012c7fc82dd00f619d49338feb0a2637fc54f84550d8a1af497c90072082409c16385c7120901ee0238e9f153e01ec17b9041048a179a17bc4dd0a2637fc17b82dd008e3a7c0258ff90532173c2e890271fd611e447c82c70902401a2f3c4dd0a2637fc16e890d132a11e481385d505963faa26ec5131bfe012c7fc8a9f24ce179c7f59041048a276c4ca85c709ba4be481345e7853211642f7862e8a27011c2908e9e89bb1154229903508f2409a247c37903250bde0258ff905ee48ec7f580471d3e0b9c80382c505ee011c74f804b1ff20bd416e86431216123cbe48918891f012c02685e685ef012c7fc80471d3e0b9c80382dd153e17bc82082f70cea499c2908feb1bfe0b1c48285c707fb409c1ccc45325f10bde54f804b1ff217bc82080471d3e0bd449b901f05ce401c17b86a700f740d407c807a85ef258c1d989ee85bb011c74f804b1ff22a7c65c8cb705ba020407b80f9206a0e6417882f505ee0314064901f0cbe56d49b990410da624dc122939513de0f244714399808e3a7c16e80f9206a03cc6ff80f7200e01fc0258ff9153e09e4a7a85f10bde3fac82086d3058e091448642dd808e3a7c0258ff9153e32e465b839907fa0bb411c82dd04e5091612286a7200d0b7654f804b1ff2123c2f790411972011c74f839907fa10c42f98cb705da0aa42579215093e40d414a8297200e1b4c80886a7125e26fc4b1871505ba27bcae081f907da3f8216ec04700960f1c34582dd24fe1d6a247ca9f00963fe41cc8cb9008e3a7c1fe8cb72f5a0bb21fec0d7005600a404e809f24d25c0c21a4399808e3a7c0258ff9153e011465c8cb705e20b9c17a82f72d0a0bb4803901f0cbe035423495b507fa41041cc84dd0da612f422a9375086617cc1378271126e123c464808928fe) (q (ReplayFast.packedGroup 6 0xb2c72045f38be638aa506ca0d23e52d7e16585c70abd2d5e38d8bcc968b515c5a1c4cb098a2e9a520d06520f61a9c8414a3d96e62dc4c1c8b6e947328e42bd85750ade301a51cca39148215a451e4a398ae615b451c4b3b83c63f32570c71b15c12cde16582f6965f3c7c6548e6a960f16942d191ee95c35cfc39b4a798c96190ca414a6f94a60f1c53c4a01940229ba56fc03b007200d47134acd85aa4caa1b0c70f06c12b2e086810b1f8128c65f8857b0aee15cc5184ac1a68a2fb255bc02f00620ce2519c5770ada15ec5194a958b8e112ca404a8390b64eb2179c2f326ee197a537ca8b0776298a500c3c3077e29422afcac11596079c5668a01074a18c442e856d0abe2a54956818f073e29bc197980e94bb0cc41294a01959628041cf8a6e94032804197927305765292483d46f2045139606d80d9005201fc13941e78e2e241c5658395073e2a545378d7309ca079c5604a01952a157e1ca8aca83cf079c53743b5835642da0f3c9070e2e35cc0f3818f1b6d079e48387171ae6079c2768ab683cf0cbcb948a5d2e4228041da85810446157c42f87d103ce052c5414aa5a4ea5c7a4b5c403002124fe03e837491330ec4195874709ce052c44c87f728c924be6fb81c71b91068619b81a1071121e643c8272881f103c2ac850690f30a5c14c873889bf11b426f40158bc2183443c881f0f26107c00a826691170214a0f4849a07211e470146ab89ae0c6c064851d98c21b521fec51d0d560ff468e47838e0a4e9a355c51d07fa0e841ca8a9c8c470e4c56445638cca132cbd143fd8d56158c28e84f709fa13b427886f30e0213941fe89f317d636ec36d8c19275a216c40e8859174a4d943118b6d301604fc526859b2a31188e195862318421e0c3a08c25184e1ddc265867b0cca4b121fec51d07fa1fbe1d08ac887fb14741fe87538742246a1fec3fd033636da1fec3fd0a3a0e8450343fd8d5615a428e84fd09da06f4111859b1a821d4c36d83fd21f22e143bb93a70e821c145cf4753837a01b4037896b045a0ff236dc1ab1b6d1aae28e84ed182213b41d08abe8d53086410e822902b9158e28e84ed0d52158c603871517311aa660887151749158e276851d0ac62f7c38a8b848ac71b6c28e84ed09ca4e942b18569031e271c6db8bbf07262afa28ec4ed0a3a1aa442487530e1a2d0c3558b528ea7212428e86a909fa13b4380888b16a62d142b9866f125e2d7438294110fde229c1d292030ea61a2c56f93c1072a2cda497c66f0ae61d045af867d2fa6132c45d88bd103a1e1435683ef0b5d222e27284ed09fa147435488490ada24bc382893f18ca222c5ab874116a924fe49f8d551665222e272851d0ada24bc38284fd0d52212438086f718ca4a7c3458757074a222c4a28d5528ed222e3a08ae127822cec9898b2e90930e7c28e47838e82184c42446a98a3a13b427286a90db61c3c3868b7f2752229c96b977f17191aae2b693a48d53147435486ab09fa0e543c1888b114e480c3ab98012e8a0e945ba945315d1222ea0883a115821d04562478389da15cc2bd953f13721e0c51c46ab89fa13942b6892f0e0a0e84355929f15521d0455246ab874260045418741150d1aa628e84f70de61a8c354856d18ca1ddc39b85ff09ca500c44683950d562a3447d8d548d53147427b86f30d5213b438097d325d64a7458383ad2a7d1aa633e86630d4622ec40e87770e6e17fc35484cb0d562a8a28ec4ed182614745f08bdd26b22174445818f133636dc670cbab07262aaa609c5730ada301228ec4e50de613b427b851d18264e5c42e88bd0c62338496697d3172133861d98ba29827301460b870d0cca132c97588bb103a5e4c2ff88498eee1cda3c1cdbb3015147627284ed26ca4d6442e977f180a338445b84fd0e82304c424851d158e13b4602870d13a613945cb8d4507262d845e28dbb30165c3c51f818f044635ea28ec4ed180a1c3427288e31222105c12d851d26e62c443c18ac6a6e724444e984ed0e0209c45cb8d91158e5e240cc83932d6e2f129acc4ed117a338445e98011721338638687570ea64bdc1d286790e024dcc9ac93c119c14dce1d286f30e0217f499a8dbb070d2c1e5838a392d562e32583c19b2d6e5d145834059841e4f42004c08f032500160048007000a000c02c94caa6e30d3c1988272a6ab042caca534f81be56229a1c03501d249da99ec0eb2c294cbe1c688050dfe0cdc8ff532b83b20bda57bc31106122bda95dc5b70e051f8e318856d257502e6140938d0f4e02e4005800d0fc549f60fe931093d70a6c1a743638e1e1c6c2a9935b09da27bc1b385ff06c6050c93e474f88aa127cb2f46318ada22f4bfc88b126564cf44f592d10eae1d6436d86310e9e4cbc5d149eb8ada22f44f5533d8ada22f443445178e32145a995c56d117a21a42b688bd0eb222f4458856d0c624caca2f8756a65715b445e932b17414cbe5c8930317154cae341981c8ac711b42b193a8a63b08ac10a4117ac06023408b52fb89ae557a97cd5df01654bb623184e2a5971d1cbd852c78c421b3a962d50d0e6d4ae638b873aa55f380c738850f1cc54aae14e8374a54b5e04b3d5295a86202ea599c39f072a2cca936c11303aa064a934c35d2df1498e0be81f52f894956074828111fe61ca925d58f068a1f643d98ce890671c4420d86850afa) (ReplayFast.packedGroup 6 0xf740bb90c32eba4f241a58c7087bb03ac3bf878f0f461e6cb0184c101550b4e169820b27a10b4e61781af022a05e40ac81bd05a6168476490b11c36413c2448c312976580a169c059185e521c25e9571035e0b4c0bc811502b206f40ae90f11c3a33dc85990511d961134090804718621e6c3cb878f0f4605dcb1a90e321862fdc29942d3985e04541ee93cd037a330c2d08e1d214242cc1698eca99873b248588e1b213e0b4e1698cb185920bda1eec3dd0b4230ce86183eb21650f7685883eb2181016601b803500b20f740fa8c3327a200ec01a8037198613fc6f24c33985e330c6f54c2f83ea4f421eec059006a00ec1ee8c2f0a0606e470d4c2f8372385a1eec059006e3d6c01d803709fe3d5a02cc03b006e1684617986b00b22a7c9228f571eba30cc042807d2d3a00dc10793cd186601f454f803b1eae00e47a68c81002201442ea8411298200ccaef8083041e167412886a107ba0d42619c20f02b1016601a81b900b23872617c03b002200d401b8115196205ec0fa8cc3185e37b4619822c9963045401d8011007200dc54f8c811eba3d341078cb09867083c03e8c329963047c08a8027005a02cc03f825118720d424b8c04b008e3aea2f6c04d00964272090c5a70b4209f44b8802d1a2a50f42f6836705060a44146812124e2046c8514121805a32c408d8121214932c6016909519ae336465894dc8243047c090802d0e46345c66a8cd329b9345e08d827719b21f4a2f6c11f024204742f68d17212e431ca2090a30e46512a68bc20f04fa21fc68b87651395345e0be8cfd19fe5f122f6c20f005a09f408d82770b7234dc1438d170dde17b461c92709a2f00b413b85b91a3600b493d8277041e545429b8d170be934de10790a719b230e268bc02d04ee16e40908d170e62346e66e94dc9a2f16e48498cff218e57c49244d15823e048408e802d1a2a09f413b81f52482504c1eb4d1582f64c940fa811f024209f40288d152a2a284c43f871b1ae6494c1eb83d31ade195c17f4d1582f64c940fa8d15215a345c1408d1b226634646194d1783ea05ec99290bd1a2a34dc69a872329b93456141828d1a2a44ac68b8c3292e361ac4b850bda17a448c14782812269448e85e9123050a456285ec28305220a3489650ada26e0a048ad49718b42169c9428509287a083c29b93cd288e05644b8927105ca48d4b9383da92e3096c03085a7074a113425e90ad218e42f491b94150bbe429c143908929ea0b3c17a8ebf12e2108c40987a7017a52c40488e1303624122856c0610b4e1134144828d215a046ca0a8233212542b6856908729ea48ec16782f50bbe3af4243842310261e9c05e94b1012238440d89046a82b1b241729414a88f083c9e6944702b1512e1418cdd19b61c0aa23d4412146512c1408283218e511c853544ba882428c8529097051a4254a23c6c923f551061428291212d428e8518283218950f687c9441287a4284142873121ed5106a2390c30e6243dc145828f28814a169428161041e5d74861943d288f0a241469441a11e42cc119811aa87b430c14190a0a50b07d49424e0b888e02347055439852258e26a0d4af17f914c62988d40a863011c24384412d0d4ff643b846527f950b64458158a83f0b9c14a8272a81b06840f8940ba87200caa04c3371a414fae3908542a7c3104401953d79f82412c0e38eaaa68b4d140ec81c303aa3a3a9a2c4dd038206fc74a40b985a602e22f3c5dd0bce06fc0e28e9e8bbb4d142f385dca68b3a947dd81e120a1426e7a790a1213a4d1484d53c383f251b2768c2cb1da131ee220848518f54f06bef80a8a76f05bc3c853a18e2e5f549c685930d2e10e29a2c43f09164d129c9c07f06e94e363b581fd0ed94e2e738847923a94e0e77a848722e92b3688e8acca70360cc24484851e31398e6ec84871cc52b368be8e6b1e3e46ec566907a92174e4c48547498e920ac434096b52e454dfe4718a968a8b131433f866326a60f842a2537d91225e929bac4110bb54dce22d84e2a6e3139c9e1886ca6cb034435083d12789486e3ba921aa6bb501498a820907a54b0e38392c286fb06441be5359830e040c6154755a8821d522a8c4ed0aa2141a902c747099611b4356888f25665e5c90248f1809e23c29a2c0df18f54cae22d8afaa62708d412852cd8caa193425a441f890e58c43d5841ea58b026c0508300a55b4ab422584ff22b94ab69ae81af1ef5101601b8404a53b174cb3285eaa45303d40fd95af095a5b0a841c0ff08b6136a3d0c8150f4139362e992669c570474b584e2788664fd427785069c07143c08595e69af75c942d74d55a9ea0a649b845e78382179a5c2cea7208e071c7de4b738d422dca537c029170928065008a6e9a8b08ec13b4ab7a70a2adc21b4c6582de05cc7964c21a0860d7c8a74c079c9a11e48ce4ac9959215b42b98ab495932b242b48abe971f1c3c385870d171d29be5378a9c977f2efc2b48bc6971b2e3410980c70b2d2fc62d38fac97db03dc0444bdf81d203b40718e1903f637425d3cba71bd203a47c04ba781d603c46ef4b9f8cca132ca7c94f6971b54b410e821701ea02225c2c02706712dfe029829901112dce06893c496df48a4bfc4237846e095a156c2ad2edd2c06340867f0cf62c025b1d5a70732211a5a9c56d0ae62d4a5adcb630ad22d6a2f9c5f3058a)))) (q (q (ReplayFast.packedGroup 6 0x5640ae8293247653d4115950508520222006d7b7060e050419d90bd07b20fac7c791350fbe1eb43d1800d231e18641e983d7059e05047c787df0f5a1e8c90086f523521d948d28623020603d48cf96831df9188e926822c8c3307bc0fc90692ba63bf21b7c35d06dd151e04793c0801b1f7c3d6879306be0b44b7c826303aa003483481a91c9e0b2407493c087b35edc1f583e107b1030e06181308a6705ec07a957e87b335746af918f202605ec0fa83d702be056438f94dc82f31e6c3d8813082ef3d7c4608fe280b301640bb87ab02f20f646d185a70e6636ba1ecc5a30b4a1ccc6ce417980b205e46ad85a51aad05e61f6805980b205dc3d5874b0df633bc67b81790a66151c1ec80eb186e06c40dc8733198232041a88cdd19920d043d687b90aee1424295889f194115de5a98b5a8a8f1ccc2808cdd02de3202299c17719ee1d2c0de857b0ade188c51543d999ee33bc32c864f136a0f64650852b24661cbc25b84ff24be339c0078521186d0f664da8cef07b2111c45243d991821404640434f913e51a43ef40598cb2193c258857707b21bbc37c874b1582151c0bf96370a6605dc3d5805919de36341a78619170e2e644d28bb70e66355a5dbc2910e5e369a5ccc6fb01ba03b40448d4305361ccc5fb4b8782da140464949a5809a1d2c3a6878d0fea1ddc5fa872f0e661a8c6d38d570c1a0f9c2f08d6b1a4e0b941ea4619806e00d464981b918950d3e21f84ff1af901661ec86ef0df2196432784b10e9615dc560854702fe58dc284853302ee1eac3a685a519d6121430c834f136a26943998cdd02de320402c81af19c633041bc8bb70ada2eba4dac72f0e6633ec1488cdc934b12142d289a4869f1bec3a680dd01d603c40448c3719b20a8414d81b919a20d3c68f8c80934b1104026877f103e58ec452c4ff19cd18663a589a50ada26d22bbc3d902ee1eac67b8da31b26013422087331ab605cc3978db9052203bc28084ff1932360c656800f199606c462845338ab20f6632c864f096205dc37c86ef0a7a48cc67b8da30b4e36ba0bbc6f90dde196432785770c322e1c0bb807301020214043843d2fca114c97884b1266617d4919804d1b5e36e40d581b7036a332c6288c99021a03ac0b8879105160a14686923b1a5905de30c8533170e22943a586f90cb2193c32387770da6185c316817714722b0425892fb2512508c6c041778a661d2c3bb864f0c322e1c45286470da618b430b87310aee1be432c8daf1a8e356c22680f1051a05dc1ec817b030201ec65c8c990a0e00dc944806b0962523c99943d99a8e356c14680f10e961964327874d17320224ae380f518a212dc63b8035011a10e4023877f26661e8c24395d5017a06f416782d507b235c25ccc74b0cb6193c3a6804f004201b49b6822d07aa06ac35448a58e961bbc32c864f02021ddc364873d030e3614449891100a2013c02a84b7266648cc4528daf1b7232e42f0850f13792e1e2ac8b870a661bbc327872f0e6636e46ad8b99178e014402980550bfa32e46968d930bc20d744b04bc79b362fd25ccc533170e2f1c5cc8d70978f1d2c3a6877717ea0c641ea4b998e660f7c6ad4b878a6618643a586590c9e2b04258982900aa06246598bf48a6715dc30c874b0cb2193c6de85a114722b046da84b1096e60a40c4850109fe015407a81ed03e632746c48c8d0112333465e827d0092059429981b718ad18666178b87173218643a586fb0c9e191c3bb86d30e6231ca30ccbc70df21bbcb1b874b0df6196c3278101264a1ddc9889227196607cc04385550c321cf491f923b060a0c725cccb87185e2f1c37c86ef2c6e2e6465985552456114cbf24cb382021bec449808905362fde1a7949897334f445cc86f90dde58dc3a5864f0c8e1ddc369862d24492e663a5864f0c8e32cc3698776970f06d45fb8b990e9a2e1a5fbcbc70df21bbcb1b822b17ee022465985550e6d32ce37c86ef08ca116429e4bf799661bec14e835529312e1e4fd8bf7170e36f2659c6fb18e70d44a4c4bf7946636f25fac74b0c9e191c3bb872f0da52e6632c864f096e2f1c5cc81f3185d2f1e37c86ef02f606242a04b998cb2193cb0584b694571d2c3a68bc70ade28aa5c3c74b15df15bc5fa457797ee15dc0f98c7317ee15dc0f68cc703e607e46b5865925b60de46d18aef19661d2c37c874d16f62efc1af835b2ef2349ca128d5695df1d342b68b8716ea0f1c5774b87877e0f0c574457797ee368c32c864f0e9a12dc66181eb03ea331c6b58577173215b45c383bf175d2e663a5874d06f22eda2bbcbf7198607d46b58da30e961d342b58577178e0e9c5cc4cc38cb2193c25b8c739b4648cc617c6ef17992fde6d1874b0df21bbc32c864f147230bc2a08cb30312582c25b8c73146607845fb4c2f82f6056408e8cc72c16368c3a586590c9e12dc6398a3303b62fde6168a368f5736ac67f85a51b7914ce223962885a70454bb840598a0201620bcccf70b4233ca02cc1b900b1048624396350f5632da02ccc2f022a05e402c85a11c3605640de820b1d92581c28290da80b330bc70e84bd2ae206bc828808f01d633dc169811502f2016408d815d02b208cc11d81bd0416423c2998ecb0596438c05494bb2c69016602c8c2f21e212f4ab881af20a2023c090844d19ee04540bc90a100964f440de820b1d96) (q (ReplayFast.packedGroup 6 0x39a2639c1b7000930be0d58004969b40cc6398dfc84670b246fe400580ae001466a40999a8a48ec1aa40978e9605743af94dc800b0014399800c800b015c0a0833b01322d3404b924719261a9c1478fad23de11440024097813205040dd86a3001a1ddc5a6809900ae05041f7926f012e1a9c1478fdd1c323d6407488c0812f0cec6178f5f198605dc04b804f0136496c1a4923b04663644920400582da04cc3d9803701da230493b8dfd059200125a6c0570d46003404c8aa5248e03b40a0833b19de1a9c1478fad1cd647bc0b682c9169933be00686a30132324c552c1410eee2a940dd4ceb803625aca6e4aa582fa2edc4df811d09da584c0ac943b04065a7c552409980ae026466ac3ef248d026602b800d02821a8c67586a7051e02641f78fdd24de33547ac40998eee1d2c04c4ceb80ae00340a086a30eee1d2c677809980a205f467584ed0e3e50ec20180111ade5374af881590b265c7c22983f9073240442ec80b10132024c3218d85096e17dc93a4cef985e0fbc937831302ed33ae0be815d0666006c2018011080d335618a88c09973081cbed4cb180a632e2617c0ed01e243b2457c76507ad1a960998ce902e240fa330c13319d205c481e46018622157a2f6c1c12c0512861b88088880f1ddc393874b1a45025e70f80e9012d079e07180e91b8905460858150812f42447f18e1f050e0b1c20388c080af050435184d900ae040c3b5937309c61c041fe8073010e11541aa86db26d60904b93869d0de6003418386a3247a16549b2972d03f212ec9c3864908d2487404b85cb0c0250443528a97115e0e6c33082b114bd025e18881e680af1a8c26c800d02820cec04b81bb00ae118427f84e301ba03e425087330bda30bc6588cc3051e3f945e390e0996300dc0b68c9302660a3c3d993af24ee112c72e902b19d63c422f6c9bf07de31e486a8ecf1c420b5465844a18936577439983ef1ec2435c661828f11823f9202bc0970d4613640a0833b00ae12842f689f528764dcc06e80f907de2a7c7b08cef19b927d637992f307f917b602b8141012e06ec351888b09b2003419d85ed07fa50ec9b980dd01f20fbc7b090fb051e4ebc87a8e2102e21144202c2c90809128602b8141012e1a8c26c833b094612841f78a9f1ec2330c4fa8cee99873f8c7668e1f01c633aa64cc2c930cd12860a081bb023a080ca1640578282025c0dd86a309b2120c445800d067612843bb85ed193233441f78a9f19aa33741478cef00c6015c6614cef851e33bc7648e8f08a22302677c28f008e330c2288e1b1fbe33ae1648ce7811a4f0266ed0f721e63f8c766850d03c22fe266aca9f1bb63d7c9228f2d1eb639e4074808d051e5b84024816b08a24a52668c0f901360814ae59373079a006c0d24cbd839e071c8204cb9a02200cc119835499331a8c26c84a119321dda2f6c9bf2c262eda250c141012e06ec35184d9001a0c1c19d84a30942126c65e8cb900e6021c21e845b0a0e006c37983fd0bea16543b28cc100524b1413a83ef153e17b492d8cd51987334c09987b324ee4d0c0718dc499731a8c0068141012e06ec65e84d90936128425184830676138c03680dd19720a3c3bb874b0b2a1d943ae8cc31982022c1f78a9f19a233561f0945899a3334c0998cd10f662bfc7624cd382e205947ef4cd182661eb43d987af0f462bfc05d8047205a11443c54ccd82ce05d479b4ccb838e07347994cc788a211147d04cc199820692661c02f0246006c2db8414998354d46c88d72997b222c26c89bf2b7a584c3bb4cb981ba01fc18387772e4e16543b2858f278a38aca1283ef24b643cc872844302ed15460e381cd2041025e35184d90906222c0a0833b0362553c3d5843d08aa118437984f107fa1a7404b97f325e61db40ac85670946324c14793af0aa2491465c89f581c63b3a2a8d3af01da15440b688c1195a3f322a8cf4b1e7a3ecc7d28d051d15025e35184d902821eac1fe869d2a9e1154b93870106aa06c40398db709e255542a880ff11160c1c0ae923b01661484adc809709760bfc2ca876506220c3c4fa8a5304460eac26e4cb9806e23047dd97bd1fbd32ce188830f11dd3286af9966c99331a74be44c9387de43ea617c3ef1ec100360a0833b0d46003435383eb185e06ac0db92010e021dac7c690671c9605e60868179186130be1f5800d0d4e30bc1f790be99031d2c4524c2f87d630bc1f790c6985f480437a86a3185e53b41f587770e7a188cae180f919021d9477d8311061e0fbc70982f71d7d32362b497a699030c1c1f090b895ff013457f4c77a1762f1c7ea4c7382e22d362288133080a1ecc0018b4c98a31a9c1838e6b18622902625c73d186a2fd461bd5fd0c4530be0a087ab17ef1c049004bf59bea385c5e3c44b11812ede08e815c8ed7040c3b54b998f3253625c3c6f30e712d6e038825296a70bd4a7a476b89c64dcc3b5415babfa056a515c1c91cfd26d6a769201134b1bd431148a5abfa0572006c00d07d60fbc86247abaa9e55543b5c4610a0d188e39e855b0c33154c0ae40a18ed608240d283d30136028417f43d9af4212ec0b084d91fc6410475095db206d003600683eb02823e3c029920106ae1bd493c923b07b206dc2fa90131c9e0b2407493c10116023404790111dfa41a4216964a88533804c398fca87b305ec02994ed06ae) (ReplayFast.packedGroup 6 0x56cc8464acd9e3632a47324a2b88a2380a504cccb145639da26fc45b09bd263675e8fd303c242ca3b7c90d038e3ffa053cf711ec63dec6ef8e7b014e08c413f93268c4f039c0708dc88bfb3de4b5e8f7a86274d145c242339f12402472293c1011a3bd2053cf7105ae39ea050d15b216e0f9c8b44005814208cc00287350e560a9418985ff02821a8c2fe938719661dbc28395a70e020ff436d83551a6e09042e586010c4e4894053476f8d460c4c11985fd196602840d581b7000a1cac15283070282320c22f84fd26164a74a0b92250ed6242c1e98acd0996349a2fec0a10466001439a872b054a0c4c18381410bfa141c00d86f90e021bf427783fd06aa596c34f876d166a284c0368a088bfb02840d581b70466001439a872b06e60a94189830702821a8c641845f09fa4c2c94e94170ed60d544d086fb0bfa31a491289d70a860fe4500898d202117f6198815d0bfa596c9d98b350b3201b44c68d971a8517f622f876f0c2653f41cc85fd17192e7e188830f14b51dbe94486a30ede2cd42cd810309662e323b7d28904564dcc00e8b8d2f3e345a053c5990edd0286351823301424e1c6598c51014e1c041b98005054a17fc183814106aa09042e586010c4e174412680891b2233ec058869d037613645cf40a1814e314411984f109de1bf438086f9000a1cac1528313060e050434f876d13a20d5461780a1037614846318a0898a30ff40534b8d8b2e2b0468d44df81fe3282053c233000a1cd43958373062650ec64180a70e96348c19984df273e2804b8f85430b260562500c45f07f20e64309843489bf0014119872b0e6a50ec6418141014e1d2c6918331282e117c1b982a506260c1c3518a011a6e136471396a50c5e10445c680892022137c6284b9f8136041a5c6c30f12660e5449244df9966137a500c72b0e6a50ec64181410e96348ca0b965b0d3e4ecc2cc8a010376324cb774a01990605043d58c930a4234341fc83fb0969029e00282330e561cd4a1d8c83282e0a941898b8d18d2029c26f83d5060e4a744858a0107de435226fc23306e6001415287352876117c0448403028217fc35180b1253a4e1c1aa85c92022104430040a7971a31a41898233000a1cac39a943b1906505c2018141054a17fc183929d06aa029c0dd890b031e137c2e4855f0c2610446a28d56814f08cc1b98005054a1cd4a1d845f18d2022420185ff014e02c480884110622157c2e48aab158e2e7c56c4b8d862608cc002872b0e6a50ec641941702820dcc15286a31a8e2e3268dd1e91f6e410c8fb91f30882380a5c6c3d508be0c1c94e8cb306aa2684044833102ba21e45c681b11216280488c8f9d2046492c89e4b8d87aa2e3468d4d478e561cd4a1d8373054a320ca0b84030bfe0c1c0a0929d06aa351c0dd890b031e137c2e4855f0c2610446a2933f1aaf40440cc809b07ae0bea26fcaab15122b1c26f8ad89a8f050494e89a102ba0d5437d8c931906505c22f83070f5606c42908d470c5e351420882fb1a1a494c35085970429351e22f86130d360e64af584b50b2e2b041f790f899f71bf437c95df2e9d3146083809b037508ce11984f719f5282634f8c2f05fe31445044d43aed2404269bc69d2faa50da693c30f14a9347e7ac8f35038e3a0a68bd741292659ea686d2f92bbe01b48084cfb9a1a33ec189935b29da4804119855b02ba00140a08357053e1bd423297b7035632cc9128d1b07a6345a68dc3d50b3628e48219081238a07544fd4d178eda5d4c3b74cfb86264d6ca7692010466156c0ae81410dea33ecb2d8d0d036e2cd407a80dd1a29339e72582c919cd34561888d1499cf3e347258ef919ce403a68ac3eb1f2240547288ce71dfd34167988f53038e39f267dc31326b633ec350859715820fac8d34cfb86261a8c002823302820d5c232829f060e5edc90086f50662156c682862f0ba64d6c686876b036e33ec59a83d701ea5d7a67dc22b244a21dc027936d278a19740fe967b158233ea686c31319ed341614f861304a533ee8eb91e91e5247cc73983f71c1517f637a869b0bfa10b481397ca99ef0fbc1f590c686270014398831299e759ac8084c938b9e19da639c5632b024eb2628c5d1049a2e9c0194c2fa4ce184c91d4bdf82da334a5d3c2b927120bfa5a6c6a30eed23fe0dd818d034a080cb8e4661816240420bcc72f02f10c4e002872f046700140bcc14100af0d5c9008701053e4a74a1d4005860e050419d8057185e00145208c7302f21a9c7d6810d02621ecc3ce8c5082f30cec73a81791f7100363d9879d18610016617800500ae00340a0833b0d460c4c3538c7319de1ccc11986610fbe1ecc3ce88ff1cca30c483b48ff8fbe1ecc085816500920a3c22895e711824d0c28680dd1cce2f7c91e466180920a3c1838ba71e8a37a47d38c31006a11440b588fe84670a3c79a8dfd046603a45a644298cee4be2189c005001a30bc0a0833b0d46324c0788c730e6633bc67b86610f661e746798429062623024b5d43b12d61c0a214c4290592380267bc0f11bde3d2479d8fb1006a30c4024816b089a1e64189878a99df1ddc3a5871706e21ccc0c38cef19d650ec0ac815d045607dc661884699e711342648e6f267a41fa677c1872a79335622091e2998701542298088992730bc02b8141067641e47d5810d02621ecc3ce8c731862))) (q (ReplayFast.packedGroup 6 0x6f470d8d1b1a4639bc7c04d239a463e1c7bc8f7d1e5e113c0b4800e9a4706f40c4833b0d4636f43d98db90f3a2cbc0fd81f92b825c7457a8b4501ae0ea4045961922b9346e70580eb03f245541ef9160999700f40a086a3020237441934c819c5e44ba633ce6b30ce3c7a5f6c0af0152023478845fd87da3de22d5c04f17d900f601e8735007a1ccc2d584ff000a050419d85fd22fa3e2485b816d02661ecc40c879d1c8a00068c4916f089e11e400096188bfb3e240d885211482043409887ad0f4645f46288a41216e3bd426281c1291100f62d5803d0e5e17f2625ce3522a6111c23c840c8bfb001479d44c9abe602ca01ed7b70b5613fc0028141007a364c2fe8c4b02da06eca7684c91c8a46248be915b1f5645ba264cd930bfa312c2a9855b176e132404d8cb9034a081468d8d232a4234dc2d291548993364c08384c898973e047c38ddf1ef23ec47be4b9b806e113c46093c71fdd132635187770aa615642ad84c904fa42f44dac0530111132619d816d02661ecc3ce87af136a2cbcb1e8079099245ec225916a965f319c6408e64936b38d471e8dc91c72011c5cd45fd9b2642bc855925f214e3d449388ccb1c2100f62d584ff000a05040d88521007a3cd40a0800509fe16ac0d88521007a480419886ff0dea1bec1ab97b70d461ddc4da85530ab2156cb9885fd00fe5a2c321864b2e622cbc1e9831313f52cbeb9883010eca191e2f389fa8bfb1484628833b0d4602cc01595f304fa0a4c12781250cee4be434e92530bfa0c4c01b8dbd02da28b46b987b2807b42bc85590a71ea249c48238ebd02de332401e87b28b572cbc39a86a3165e1ccc7a5886b028206ec19396b90b56191c6f8872d02821ccc64e84ff09ee370c1a485db1f723e7c5af8f6e8c8f1ccc06e84ff02820cec01b816d02661ecc3d78c4b0c8e1cb427f84f702823782323c6470df648741aa92671b8236ac6998e2f889e4f1a6f0cdc30f5a1e8c3518733063e0b3c8fd83490bb6154c5db8de11b6a37f66fe8ca89bc33c447958b5f1db5312e06e872d0e66315c27f84f70282312c6e1c35530821c0a625c349275e397473a8e6b1c5e0a2ca5645ab8d462cbc3998f4b10d63884396873319fe13fc27b85ab0692176c87d90e116be424a597c6a31e9621ac0a081bb064e0374b5c831f059e13fc19d97b7240253b41ab86fb0dea0cc412985bf18961cbc5978f6107da3e42597cdc302da04cc3d687a3165e0fb47284dc3a18e38848778ecf02de357e6da81329a0b596c34f96ee98970b3c6258fdf275e34140b681330f5a1ebc3d18de1165f370c5978d5f19f537867288e6b1cba39d41488b9a9a0b497c87d90c71c4243848778291199705bc0074c4b8d461ddc2a9862318963e946508ccb1bc20fb46824de19bc20fb47c64de19bae39f47408fab1d11375e26284cb2955332e1f68de09897188c1678c4b02da04cc3d687a31996370c6eb8dfd1e3a3be47868e9b1c030a445e34dfd837a52c40e381cf0906166481a4dd782da04cc3d687a319520fb477c4dc382da04cc6da816d02661ecc40c84cf099610341f68ef69997332c1f68e4a999705b409987ad0f46332c0de81a50116366c6eb8dc31c02372a6cdc1c72bb607346ff87651bf5332e0b681330f5a1e8c16784c51c8e02fc1728d9a9897497c6658c4b202a36d48768fdd1bfa42fa80ac7df026631947ea4db58f5a1ecc3d1879d1b6a52c2625ce1f1c260a446254fdf9ec23e447dc8f9f1f5a37c47d8c1731f570a44225800e9f4b3d6492f8f531e5a376c7af8f571bcb05a46f24fa18dea1ce27aed34527ae07340e48e8c9e9705046e84f4986be53126e9d07315fe41aa64ac4cb1929177611185dc9b9f370c6e98e031b9d3cee85b8f3587da456a764c7770e2e5cb271dcddf1c7e37dc7018e3a9cef415c8318fbd2b66417a055c79d0156132c8bd9109200656cc8bb4e6fa2aa400c93491269ccb3bb47798d471d21386e6ef8e451bee38c439992691c6928ae8bd900322ee28ac8b84e0b81be03ac7764e01889e37f614888c09b47037c0238ded1b461ecc6dc806500d245ec4d791089bdb1f7c09981712009030e7038dc91bbe38f471d810d0122030caea4de58522003a6e8c29b05420d5a6e3cdbd1b463b7474892691dc9368e3d9803501be36e46d14dbd8fbe04cc0b78ffc9b731eb43d987a30f3a580c6dac4c32c7936be1b8873c9b4f36746ef4da3a00605946b94d9d9b92390c71e8df701ca351a6cdcdc71b9649a46e14d939b26039c0778e3c9b27384407590ae9b1b365c91646278c4e3af406f8e109b1336246c98d8c945b132c2628a2c9a87350c7634d9381d603946e24d8d9c32037c7634d8981ce03bc0708dd09b0745546c0c3e722c135f682a8ecf03a63f926b9d17b15fe45c26afc1bd2965356e77a8e452012038404681c70176120c26c4d57a15e42d47e98d47889e23026a1cc5f2199345e0e381cb1de11ed668b80dd1a863f4c93890a72152042c460835b0f69350e111816d02661eb43dc87a31a36564c6918d371dca38d48a883af195134de14883e7255a38da691d15907ce459a68dcffd07ce3ffa68bd5f309c25cb40d24ce58216113c6724cfb9e3e071c81c4ccb806e3afc7638e8f1d9a05bc0248ce90522113ca0c4ca182e6059c79845e78bce2e12628d48b290e3bb2617d2391fba) (q (ReplayFast.packedGroup 6 0x5045ea81bb017a0a8400089ef0e6e1c5c38c809925122e34b3d86a10966197460e859a976f141c566c6f30e6d21ae1ec80bd17aa00040a086a30df61bd437f8701066250ec0dd873706e60c7c435805113ae2edc1018199108e36cc500486b8d460a8437d86f50dfe0ccc197886b064e324c0368acd14020fe43508cf2959b1c0437a8543171a409cb3d4a9f88be0e64a66486bacb634140d285cf005653f21eccbd505421a8c43540bd97aa0a8435189dd2d721a8c0a083d9153e2f5465e87770e961c9c000896b09e20dcc276815d09fa1cc415080bd159a0c7c0a081bb09e213bc3bb97330d3e34dc6178305141232c4669c19913f530be3b283d1185e169c68f89fa959b36249378ddb1eb239e47ad8f5f1e5a3d5c046816b0a5311e4b0c800f0f3618149f240bd8d460c7c351814107b22a7c6c48bd5197a06ec3bb874b0e4e00044b584f106e613b40ae84fd09de1bf439882a106760b3cb99852902da04cc3d687a3159a0c9c0409385024a389c138811b1962120c764808b017a335c2d38e9b19a63c0a66bcf051d3a334e0e489fa959b0cec0b681330f5a1e8c69b869f059e1d2c351972701320c143b283d109660694b77808b0cee16fc5668cd31e1a3a6c78d853b1e25334e6fe80bd1cbe122c7334acd82da04cc3d9879d006e2b342d38a2d00d2334c6e796191e1d334e3d687a31b6a366a294cd37059e362427684f109de0cec9378cd302661eb43d987a30f3a335c1938081024a389c66e8cb1090614a47634cdd824a389c6588483011602f46e296191d85335e669869f06765c9c04c8971060a335c3b28cdc9a6f192c15a968a99bb33741428e0f1d76426c7e84cbd82820f641aa4b37808e3a3a54fd69b06a90f665ea86a305425ae4351831f028200045ea86a30e620d24380943b26560a844358aa507b22a7c1678cbd1bd23a0c68f8b371ed532f60a080010d462f54150886b0b4e37ac7428f37038e375a617cfaf1e6e072c4fd4a9f9b122a7c9378f4d1bb639e47ad8f5f1e5a0b2c046828b2d1a532a1ecc6a307b20c7a301c6a3168a132c262839517ad0f663518bd505421ddc39880010e0250ec435932b1b122a941a4872702820cec16783d907325c9c2a180991a6e05b409987ad0f46180c6178dc31e3a40dcc2a8e68985f169c6e08de104fe452a301c16d02661eb43d180371ab62b346de8603133a37f478e4acd8f66169c63f8f151b6a39821ecc6a30eee0b3c5ea82a10e620004380943b10d64cac6c48aa5028206ec1a48331065e0ccc37f8727067616fc20885d9064e192c0369011011606641ec8cbd023602642ef8c2f02da04cc3d687b70f46209c6e380691bca2b342a7850927ea120c05e8f1d05163b526f2c5a71bc20a2c8df89fa9bc338a46da8ed69b8f05b409987ad0f46371c6de8acd08a20f8c8dc4acda36a3c6c0e68acc9b8f05b409987b310c2169c267860b118240f2617cd8924de334c09987b310c2371c6f08c2f21d137866f0828b1c3e36d47664de19c1a36d475c4dc78c1605da65ec69f060a57943b28bcc87b3192434f82cf1b120cec35197270a86318404c85991a6e05b409987ad0f46356c0348cbd1b860f648f68e0323b9370e145828521f932f651685a71b8232f47914dc185160a1487f4d5b82da04cc3d687a30f6600dc6ad8dbd133a37f478e8aff1e2536f64608cd7008e3a6a6adc7d90b4e31fc89f95ab223534de937925d12e2334c66b4d3381d6037c78f4d238d3a5cb4b774cd7806e55e25eac00117aa4804665c6f50e752f5600081410d461ddc38b873d24020d5c380943b08be174c726937907322f52597c74b07a25f1257dc74b2f8a164c0ae49a19342048c1208c749483335c7a890b52be249646ab49db9ea2425485a82851aad24be04d8205034908ce0b7816d02ca3f52098d4412145000635181310e66000423084e301f2037457d814109ee1dac44587ab000a154c39681bb176e08ca3dacf2f038e39ea2fec92f1c2108ce6a88d4d046657c448541318d46000423084e30676050400284f70ed62bec07c813111161eac2a994ed02ba17f46de8f888bfb1a8c3d687a31ab642da098d7b708c2138c07c80dd00fe13642418afb028213dc3b5888b0f5613fc19d87770e5e154c39281bb29da2edc09887b50bfa3d423dac03508c236f43da87ad0f661e8c2f38ebd13b63a447798ee51dd20124a1c45e7ac0652c40de8313859e0f4a098ce1107da38d201ec3130eca179a000cb2f0e6a332c5978733007a06ac0db84ff000a050419d8f891c8a290408681310f661e7440c800122f9346e1bc8b44965f00f40d581b709fe00140a08ccb165e004a625cf2f1e82074c73d4013a2fa456c8b78f891c8a419466480eb08f2004a597cccb007a480419886f529da5edc0db84ff000a050439785530ab2188c691872f0676346c5cd835704a65a2c2df8b2e97373e048bd916b22aa38048014b2f86761cbc68d8b2f1f0e377c7bc8f7d1e5e113c6f24b2f8d460cec3978d1b0eee0d5c0c48dbd0f6620646258d3301ea08ac69b8b9b29ea0b3c6da8b2f05223bca5cdc16f1b7a1ebc3258643217a0bfc5cd83d307be459a69bce4305223672699c189045a21dc04481bd009e014c70d90bd1b8d346e0c480dd045a02240de8d1b00a6386a691c6a30e5e1ddc1ab8189067601fc13e8293045a) (ReplayFast.packedGroup 6 0x37246fb81d31c0d101eac480a9011a3a9a061c99d1c75029e38b874b003606dc05e8001000a050402b87310bce029c6438f831f02377c73d8f2f1f0e113401a808d008e05ac2948f7d09fa57c47b1828b07b9029e0a08005017a006c0db86a3000206ac02b87310bce0dc419d8ded0f5a1ecc3d1879d014e120c0618241069231d4203840d2c06522470340c38f3a39dca448dc91da25622053c33b000a02f40008ded0f661e7400d87170e9606ac0db80a709fa030c206ceed1b923a9cb158ee8818713f419d8005017a00046f687b310321e743d687a30282006c0db85e70356030cb90936b081a580cb1e808d195236e433f846b25be19940548d3f2ffa223a206c6a31c7e38f461e8d9d1c86381c71c844d168a58d42d086052b42522420682b11105029e0a08005017a006c0db85e7035600044b580a7069237247488ea71da2151a2f3c0611c16369a061c01b247a01b436d89fa814f0dc41b9801b028206ac0db80bd0002001419d943b28e625ac1a489fb0456330c6d180c280af050438b803d80ae1cf200dc03d00361a8c05384d90906222c05e8001000a050419d85e707fa1eac8c18d511f12353477a8e4502e204cc3d687a32c0606f4be245e789060cec9cf9183216e3e2477a817102661eb43d185e9039e07042f391868bd3038405694890bcf56f483243fba16e3bd40e39008807b006c35180a709b2120c05e8001000a050419d83fb0079117e0e394c487f7006c35180a702821eacaa786f3266d00f685b8f891dea402472286a5038e1eb43d1960280371a8c053888b000205042f38507003613b40ae80010282179c28383fd09de006c35180a709b2120c05e800506760fec1b38731007a189c22f81bb0bd217f40e7876f0eca328a2fece911a2e07243b28ee68bd317a47c185a307c63e143b28f7a8bd30cec01b8ded02da1eb43d987af0f4617a4658819f19a517a62f48eef1dd23bcc76e8449278d17a602396031c7e38e47188e43050a568a01ec1410a0e0ff40d8954f007a5cc40398db713f50fee000814107f6179e35180a7000255542f38aa50d4613f46ba800102821ddc3a587170c5e1c0a2f3c6a3014e4dcc06e806d1aea555427e84d9090602f4000800502820cec3bb874b0e2e1c0ca0b83330662409c22f85e9037618bcaf887310c8e069404589fb0bfa179c6f687b48bcf1eb43d987a30f3a02a476885e70edd191e3bb871709b21a749b9807f08b63b242ca95bf2bca53a2317d37300fe0d5c94e97068bd31c5c2c78bcc88bf38447a88ebd1fa637b4046849d0f5a490c3d190a9121a580a053c001000a02f415f80010282029c28383fd09da13bc380801b000a02f419d845f0e620dc41b9815d06aa17a40dd862f196253d493c92c5059e1d943308a2d1ea22c1c6f6462f98a2276c317916d0c8e377c7be8f71199a3e1c142800e8c8f37b40b687b30b4e3bbc8c091291c7e0a1403c45e982ba0cec0d8803d2e6217a4b4b89fa8bd331444ed85e90c5f45dc7c0917b224e11440b882851b7917a65168599090617a42d38f828bd337b43d685a70f463bbc82f95d12009117e0008141014e0fee5fb8506814f001405e8001014e0afe8c190b70b4e45f2053c0bd07f6041c201801109fa00040a086a30eee1c5c3a58703282e0ccc19881bb014e0afc398845f05320e8c2f78d5516fe23fc0c6862f0bd24b12317c7652b7e2bea15fc7172e0e36bc1b98cc32e4e0262053c403002213f435187770e961c5c381833107f602f400080050282191c17d80a70e62117c1ab85eb053e174c1fc821bad4a18ba053c0bd0d46001400084fd07f6191c17d81410376100c00887770e961c5c38183310666505c0838c5106765c1c6d78373154a57c46618a410a8628340de8ec904360664b6e8761057e197c33b85bf0826029c0448a2b1313132c2628988941b041c3a5840300221a8c0d295f3082619dc6918599141a28b43b78eec8c8f05043bb87650ec6191c3988357053e174c54f46478282100c008874b0e2e1c0c6289707154a191c5204b079c2236d475e4a0dab82283257dcd2102c1191e516864722ed28b62d385a522fd28365168661a2ee42bc323c5a322f10fee0d88403002213f400081410d461ddc3a587170e06505c0bc837106e61cc433083fb2e4e283404c864687f71a8c00087770e2e05e41b98403002213f43a58703066606c41fd821315f608621fdc403002213f435187770e961c5c3818001017a0014628817906e20dcc330873103620504be283fb1481198602a866087f700f420180110e961c0c2a183fb0b3228b48bb905d1dda400ca90850d29390fee3a5840300221a7425a8c6107f63432506c37306e20ccc3b283d3042a0144bae88470cc3330c1fc86608c8f100c00886a30eee1c5c27e8001017a00140bc8373282e06c417d8765165e0f44323417982f21cf24eec05507f20e648088033049a0d52435cd3d1e1643540e3902287b32c1c50640bd97aa0a8435197e117aa0a8435196b917aa1a8c4ee86a3063e2e3443583d9017a2f54000814106761a8c1678bb718ae141c37986fd07fa4af4bdc970d1a0a06ea62bc4fd1906589a5dbccff18ae32740b68c7d1abe36aa5c6c0bd000205045db86a3171a0c7a5f8cbf11f6530be2d391c0971b0f640a08bd5037602f45c6811d02fa27bc0ae4b8d87b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c13e93fa80cb0fb425e927124be0afc0bb80f100c90afe7a886a71ebd05de25e81770d4e355a10dcffd220a45640248ce481873de43538f8e8157429c35390c4814f0fac857406589a2355a00dc0050d46006c03280a70a02030c397872501561ccc27f8a47201e3e348cf91932222120472540c38e5e1564392855b01561ccc2a9874b01fa02f42fb84ff0bb6086c0d68a4720ce403c8cf9193222206fc2e380c3063e26b4b978ab728ee22548cc8c1b0836302a061c0c3142d086e07e80bd2a9e403c7c6919f2326370c2258227118102ae3a584f702f1029e1f6806480d729bc0d2406580361c9439985530e5e1d2c2a480050a0213dc27f8a4702f2176c7ac90bf21da423486c83430b8e2d1c5aa8b65191a2d7202bcb810f4652c201ec74b0e065cf411e865e8037156c39287330ab2154c397874b000a140427b84ff02f2006c10d806b04fa029c2d5803d00ae1f7c032828b1da602ac71140659dfa02ac727403d80ca0a24148803d1c5a3b647f681330157071c6dc406b81de3da41f680ab088e01ac7988df90466003a035c44701de059c007804911821e340358def1bba1fd440785c70c16102c5fe85df07ea10dc6f3421b800a1d2c27b84ff02f2140435181b101fa02f410d827d12124a34afa8338843703f405e80ef1ed20fb4055844704363cc47f88fbf0466012c656421b8092059c460878d1f1e3d9415f8f7281573e2c8cb8d47201901a6026804b1fe9006e25e925f003601a410d90c505164222034c4d1097a497c0bb8fa504662fd4460836a803706c407e801b017a02ac7968f4d1e7e3d3c1188f5302d2044c1ae833f00d20dbc04994bf0ffd02ae11980aa857f1f6c2e382be881b072c0e481c71b9a1d946ea433981121c0c4d6802306710dae0078fd8857f56ac1ce824684370a24148909082f3529c14d974b04a104c60248b3681870e7c52240bd80a60a5404440ab81560d0428940ab806e04cc3d784d1118205dc9e38fd0814f029c7c7828b1ec9029e14482911ed901a60348f2d1ea63d7c7a68f4f12e205a422789af10060dba034c0e501de39e202bd01305163f9a01ec28905220dac7f6845f1db1006e13e89b5026100163518141000a000405e801b007a015c0348533057d015e01e801b0d4614cc3bb874b007a006c00086a30e2e33ac02b84d901f21d3c97684a3108e5d7439e4057807a006c05e8001000a1a8c02b9177215e148455291550b4645e43b28d8080af00f400d80bd000200140a0833b0d46015c552821b014e10347c140a7814e05c409987b30f3a17a42d385471c21029e858905f192a38fa02bc001007a1d2c38b8ceb0036013c079809300ae0dcc1b8808902ba13b4053405780021c5c0bc403d8676001405e80010d46050400d803d00d2015c0d581b71f1245f472290651bda03ac3d9879d0bf901a626c80f926e6128c4fa850680af00f405e8001000a0afa01ec01b000205043518777007a136407c93730946141c38086f32b82015c509920080af00040a086a300361ddc01e80f926e6141c26c84a30de657046689716807b006c05e8001000a0504351871700d206ac02b8f811e8200f461d8a132e423b2468d8f7a80af1a8c0a08069003603d40db87170e96013c05e8001000a0cec6f687b300ae0dcc1b887311876284c04481fb1d921dcc21e8bcd2e3a24dc32680d72b62022c061846709fa57c405591772006380c8b840ab81d602aa02bc00100ad00f60a0803c8bd3417c2d3904680d302f4002800100361d2c38b85211b260504351860504360dc439889a100d2081c10289370132276c51695210b4645da034c04f0136361c0a0833b0bd237b43d980370e2e1d2c0d28cc1065e4884b9994170eca31c4ae594f509de02044ed812502da28b46b99177200645c40348e028437050404d87170e96013cbdb920129da0d5c39e87010662404465c81a5053e50ec05383f908225c7410d460582825c5c00d45fd899658522f4cf831f0210362d38f50814f05044b5840f2021006e0a086a30036029c206817b0bd21dac26c86f309e20ff45c992f28bd3029c00d81ab036e02f4000800502820cec2f4918322fa3e2477a90651c8a05c40998db91b6a06f40ec82cf271d17a620680a7003606ac0db80bd000200140a0833b0e96460c8be8f891a9a3bd48328e4502e204cc6da8db9059e06f40ec916924c65edc1e94407880e416c0ef8fbc881b029c00d81410d461034445876b09b2040c37983fd2fe608b2206c0a7003606ac05e8005081a14a677a906503a64022206c0a7003606dc05e8001000a050419d917d1f123bd47228db91bd9029e00d800102821a8c3bb80a700a205ec677920129da0d5c37a870102b21cf4a1d822b053e4bc2203c1d903a63ffa053c01b035606dc05e8001000a050419d86a3014e222c26c81030906138c116843d08aa06f42ca8e3b080e1e9cb018e7b1dde3a447018eea880f1ec43de8ded1f063d047978f7f1f0a05ac089850b029d029e00d81ab017a00140a080a71896001405e801b036e06ac053840d0282000402b87310bce0cec6f687b30f3a101c2948eed1d4e151e265933c8a531e7438b874b035606dcb1e852909fa17a40e981df0a8e1d9482d45e9a00211e4801454783c2074c83045298e6206f4a39896b069239dc0ec81db03a63ffc45785f2881b) (ReplayFast.packedGroup 6 0xce61b5833928ee0de4323426d801e05dc0f887650b2a1cbc002826d00860e24c0b81a107164fec11b864b057a01c49f0921c84db003c0bb81f10eca16543978559007a0014136862f135a010a317c27b302e010a01ec00f012e05dc3b287610b2a164c0c485590d4608ac270875d03f607c42a48005017a0c7c1938305135a01c414d826b0c96195c32e82b91b2200f409b860306b218bc5968b27165620cc594460b898a132c5be43ff8d460c7c153922519661a9449d426d854e26249124179898a25620bbc00f0456025c351872f0aa61564392971d0c1605e4ae0952303f205dc38e85f7244a53d413695c3000a5c9c38e85b90d3a1d2c35184b70c924a646cb839925f204dc32a947709962eac1c88b4a82ef570c0bb41798e4a15642a9872f0e9600140bc86972e4e4b2421983ff051105e600785590c161c942a9872f012e06dc351822b09c25c74002817903f20f3c28084ff00861956a3b93870bcf179c5cd41798ee6194cb6087730c861a8c11584e10e961524002850109ee13fc90e80c302f200fa30cc369075e4542305c7252e3a525204bc097001e154ca3740978e5e003c0fb81f50e961c94be4864d186d00fe317803e80871a8c0bc400f8e66003a00bc0331b221002007c00f002e149c021817f2d1e1d2c04b85b7114905e62dd83911689025e002825680ef5c943564043801e005c29382d3001e005c3ae8c410a4e05fc3a580050d4616540ae94dd09b2010a01fd47700ed005e007817f0e5e005c09b8618802f154c007817f02ba50a400784f1021200b400280170d461e4404b95d70bee1d7c3b1874b0416255c30585592bfa09440bc86552ae601fc25d84e12afa566401f8bfb276e356204bc17f080600442a980968f1f546c3c78d828f23003c0bf874b0aa65f2432688a48f1f0fc41f4918a8c5f18bc1a0833f1ed51a967c0915506864422330c6630cce5e4200bc00f02fe1d2c2a98725002e5f2432694de80ef2d445b38b6110662d6200bc72f0cc215642a9800f02fe1a8c3b1809702ba195403b8137023a53a4abe84b10d4a34246768cc5192236946c5828b002e01343b7c16d19591a960af83cf0c05010e64485bb008633b2330c7250aa6003c0bf874b08060044a6f4647952e2ef45da8833178918be88883451f19182e026804b008e3b7a205c0290815181614d96bb063d144e14b8d4489bb144c26e45fd8392071c78145e98bd2070c0df8ffe8bd3416c0e48fbc8b7713145a0454788060044af593f88a2703b46c944dd9b2603c40748e1889a300dc01c80351bb9120601596f088cf0e04381445f8bee54ec920440d802230fc6a48b5f1a050d661ac918b20360d7489c4359881a403c1ac8ff6881b0d6c1af9130814f3d74053440b805a06921b5cf45298a3f1219ccf95298a406a18ac435051316ec4a5423384660a22185c30f16d50afe11d803285131e44460810d1f75086e74d8c5f203505de34e8131896e02fe2598471086d01a6024806881571a7c9e240a789ba4d1475281df1f7501967de81c5200d015e0df81c9039641c200dce9b0d4e3a82007c0050e5e1ccc00d84ff014e015c351806502ee003c0984057851e0a1c14680ab2229003e399872f0d46003c05f84470896086cae180f907e2393c80980571df9086e1f8919e817f02fc1f8900c817f1a8c14495c301f20fc47248ef700af071c188830f05ed003e351821b001e02fcae184d901f2120c15f83f11d26011c02b816d0a02328215fc3f11bf102fe1f890130d4e403a007c03b0d4601240b388c1001e570c26c80f9090602fc02b83f10a0239f205fc16700921e3c3d3840d07e20c3c05f8dca801f23040b382bf001e0fc42808f8c857f0fc472586a71c9d086e351821b057e403481481730d4e4094ae184d901f2120c74b804700ad0afe351804902ce0a24ae184d901f2120c02b83f11ded0a261f891930d4e465a10dc3f11c9104c6351806509fe029c0bb801b0e661cbc938821b0262497c86b844b09b21d3c24d8fe31c3e3b3424190f7011a12742808f5e82631cbc399806509fe029c3518177003649c410d8289057e3f547f186a71fba570c26c80f9090604c474780570a02319215fd27111820afc0b485011ea50afe46080490d46003c15f95c309b203e424180570a0239e215fc5011eb10a261f58e1284371a8c70b8fd921be42ec02481690d4e4364ae184d901f2120c761808d00ae435c24d90dd2dbe02ec5cc87a480af023401a878f00ae1e6c18580a882ef037407680f101d2570c70c40a78a0213fc032801b0e66156439780050d4605dc0538f7922a63ff48ac82330fbe112c02487b3118226bc0559104814f1a8c2ac801b00ca05dc27f87330e5e001405383ed1ea242ac7e98bc7216905de06e84e31b25029e05580a680cb06e403240c3846e095c2de8702815709f4a9b90bc814f0a24148910c80cb006c39985590e5e1a8c27f8065014e02ac061954f1f19030e35183f12a9e3e02055c6a307da02ac076954f2326403c8cf844b051e2302055d54f22a9029e27f801b0e661cbc93880a7214e3d4c862831518ed029e032801b0ab21a8caa780a680cb13fc00d87250e661cbc00280650156030c077823302ee1a9c80991970092042c223879104fa0a1c85e9537222905de077874b1ffa454c10d8d350092042c22384f70f22)) (q (ReplayFast.packedGroup 6 0x1a543554a1f80a6312250dc167183d285e33197a4941b07fcbee42f1813a0bc2021c205008505460b28150941705b466649f5853e4a724f0c1ff188d058e23081628bc71a142f149db8e4245ca4d7c74d1fd526867738e9103aa3a9a4ced0a51ff6071c771490dae86243474881c91d792636c0a8dfa931328cc57749718c9e196425d496b847208d415342198426149c10c445fa2d240241ad915a81432784050443588be10d24a5c591096524be35097572cf50bc617892608c87194432e936d196509b61369157231a0fa486142fd8c86192c17e40f181e203bc076917881e342cc07890ea921346741f690ea91ff0c3c1888a58915f0b141648e0c90930e041eb42bf80aa578c21682be8f5738146fa81d71c39119e23390551fca075c87c478f81f24f52233c467037e0714821476982065dda3b3cbb507222d42326c52123fa02ca323c1cf03963a8a313d381306a60ca05cc0e501e23bd2009c0130171180e39a88828bb73f9487c81e11d9d03ae07480eb22f902b6424902a8003000400780ac8b5708149df4481890226320f3c1e70c4d120668b96db200d119e7e681cb2101019603296e4802740e48a3835d2341000600981af00010ffe1cc95eb09690496016827680d71d9c233404385ea4efa00ec0e101ce3762000c125003a1a8c00780130e2e010c00097550ed21d2c03592ed0cee611cb77406b8d46003c009871700020494baa874b0bb5007602180010e2e004c00781252eaa1a8c31496c90e961cd42ad968108c257741ff801d020601aa1ffc6a30bb50fee8b49009225e3d247c44001801e010c35187172b8601fc0008d62824b010c351859509b101ae4fd8cf707f5010e351874b0026010c24085ab0bb61cd438b800f00d621d44979549024501ae3a580130e2e010c09284810d46176c27b859900020ffc091806b29cd176e1c084f729ce554c91745ab8356004a240c5db024b1c5c007965b0d460c7c00980430412066c2ca81f10e6a180c3c74043808606c4009411b99f643ba021c00f0c9a010c2d580130b3213dc08d83ff10ea32ba08dc7170e96048c38183810e2e156c59c87690b3224bc6458481034a12d401481252fd2046c323935c8c9b010c2edc717001e5d52021c0130362004c10385ab0e2e003c104876d0c9a1654b2d95dd0e961ce427b84ff0bb61c0c12a819b000236243518043063e242c78f8e6b011a1eaa2d5c013001e1c5c00085ab00fe358a3b5d0c71fca0d7485240aba62a02aa3b1c8e104c2234a356c23904e516ee2dd91888bcf179c7bc833f1ec5079e07681e68b7744bc2f09174817345f48a391a120723c7c07181690171133e2678fc51d5e077c83644cf899e1d8c74d44cf83b2074c80d40bd9d9a414c0e98fe28027140400981bb0a4202f42ac86a30a02004c0dd954f0ab61c5c000800f2852203c3ff88ff290e133c2658b33145d133e267871713a220143568879061e40247c4912f298a097446040bd8ab21a8c28080130376553c2ad87170002003cbea965b1212003c47f85bb017a0f3c02140bd801e23fca1a80bc802713fc28081b70d4613dc3b5855b0e2e000400788af2b225834988807f01ba50a46b187351a2a004a457c6a30a0213dc3b581b70ab21c5c27f800f2faa08ac0fb81fb03fa4e84b2d9435129640e48e791df1cd63eb4457843f1a66230413e832492970004021490981fa4a34038897a91ff43bc1f7917c915f46ec1f0917c914b0ba4974488399ee3cea2edd2bb0bb60d2414e93fa906720cc82a8fe503aa4352419c83320ea07247e6483383864fc2407c0fd18c625ea3ffcd7d0ffe3adc0e38fcc9007601c8c447ff838206fc75147f5970a1fd40e081bf1d211fd675e81d31fa51ed607b897a8f5740e47d693c11cd5191e08386471b0a1ce23c8c70527351d8e0ea8f028ebf1dbc7c446ad8996282a19cc80506711a9685481d5208d19566a282fe812b0254059464796fe0bd4083462fa47635141a945f78bee0d42305c3510666188a300d5350342502a2fbca5d06ad179e1a28341220916ae0c4960489f707dc988406580ca072c0df906088530a8c2d543ffaab64b321f2c2d105aa3aea14ac2951a890dae22b843884db09b41f283f121a109b68b283e72165025e15196b8807f32ec50d83ad143d003e399800e803b57d4af981a4801f007404b800f03120014397822d2622037408180f501f6140427f826d007d0ce64d6827284db132c1368a6907422d2a136c39f04d70e7455542378d3e0bfa0bbcd97096902f61c88b42807f179c1f58ce6807b0c441878a4e803b025c0078189043e1d2c00286a3045605dc2b381fb0eca1d842ca85930e5e00742dc93f30e3a17dcb9384e1244a02f414993f504de176c214803d036a4fd42ed86a30bce4e1c4548600807b16ec57a860b061e186200ec00f031205dc2c9872f0b2a1d843ae876503f607c411580970e961a8c2ac84e1007a09b411b8359003a00fc1c49709250500fe91d80530a92001419c830104d60ae46c88289006604dc01f4339a476152413d85bd04761c0c27d803e846f164c2ca8559087207ec0f881bd0a92001411b89ad05f64f14180826b0672014c32e82b90a0604dc00b42378ab207c40de800506d60e24c0b838b2506192c1ff93fb046e01c4a99841128190ffe00281b507fd0dae2a48005036a) (q (ReplayFast.packedGroup 6 0x5a464f417382ce05cc655483f890e20fa185c30b2e01369e5ae9798985f30bc8dd47798cea1de4aab86d69b4b1bd4a6f461b8c9608e430d46a5895a005a2f4c5e90d4a3f4a597cb2f1b4a3afc0e98fd49b4b07040df8e929b47128c9d145519e12154486946ad85321ab26c7c43f0892363a66ad51d02b10a7e227844d19a9095e14f975104ad36762a980009b371a44349859c9b2b10c49f546019b520e3a0d1c601034600ca6c9d5a71402211a6c5c28515fd36264f786170e3613b4ad385532f0d361e01b803b1f3d167e2cf83869b0747148e085a123750486090917c85ab0b548b4912f05ae3bd26c0c71b2ca2150a6bec4db08b6141a090d1751dea45bc09090648c37186c139496d8c9625b236ac6932cfa1b5230dc61b04f535d65318a8b04c22b4a6b9c4430892472218ac5350a5e0c526b1c71b27bd357e2f7985297bf15043808db09417282c5ef4d5ba10a425413f90869aaf54b4300838b085618525a2c0331b5a5fc2520cb45075a2902656c5a121612f7e5ef8cad02d63cb26a4cd571a9247b422591ca9aaf11346ab4d5984f609e4014807f01ad355e223844f23a535566aa91810502452a6aac285051e44a26a4c44908a247325e5c3b30e1e2f2ca854d47853e09423f6c3ad0fd934f614b927a9a6b07dc2a1431588b20c5201ec03d2dfd34ae22a84e09a47569c93a88469a430f3c479493f80fe24fa68fc17b29bd2e561d78b949a37165476487709a2f0aac676c7130d0e33b268ac3b707662b6a686c3d5238917c62b484cb0be13416188866700ef01dc2d74635a52618d49be483f888220fa681c675258d33fe57b8aa899f70c2455d4cf7aa8a1cda439c3b7253649fc4394cf38b6a1a1c9654cef806210da574c3b707662ba2676c261075e0cac1b487fa99d70ebc8b24ce7875e1a1ca214bd5863e45a2249c57d0e8e1a1424947458b6a1d1215ac2b517a9339699a9328884f1a64213861d2d11187e379850684df09bc30f96d499a7128439d4ae582fa537a3f6c3b715c9124e20d85b509ce4d4c24987ed10b602d4154930719a60c1266ec32d261104e609c812699af1a64b6a47ed88de1fb44364a438cca290a2f1c41b0bc5334e12d928e97eb10445fa4cd18426128c10b4c51856e0c7243fc87f042930ce6288c32847708ec43c4ccd85760cd411f4cc5a31a407c1ae913a8ca3192432886ce99833e841a84cbd9b2e005a658d82b2f31302e624931897f72fec60590d0995f30fc82581e31f750c0e06f8302995b282c5ef8f5a99470a0c146912e802b0a1400a4ca1827a05041ba40a5857a029264ec88b29dd32569e5888b2726138a649c29d04a1321e37f984106a92f1e50a800514960e545134a15978e0e541cf8a14988f321c623901d03a63c12623c1d503b23a721ecc3d9192530066008c7703aa3a7a1ecc3d9188d324e1ec90f48c4b0e4cac442458c4a0912648c2352d51323604780911bb100360069080990f3ac483781df1f8d1ae69bb86c50d725952006c00d230d30060ec8c76801b39cc7db91a7001a332205fc0bf180259fa05fc693096e59fc30b80be990701340238f1697f7302c5fd4c779e0e41c40e9901e98eb46f481d81d520f931c634995ff2aad319607480e31b99317e0b581711e65315e480802b2c5931461f783ed22ad18ee62881c30c75314683881cd1d65302e60580571f9207447e040af859202ba625c1050d964bb2624c64b0ca61b4a623d0f90b4243ba097c171025d30fe0eb81dd1fad30f608696452ded30de1f783e322d130b63668776983f0434b22985098370fbc8c34c0b838606fc80f435b86b634aa0e4d1c50392410a604cf07203e071c8684b2dabd62cb2600c4590965171e8e891f50b8e447a5fdd05103aa3f825dfd53f177d2d56377873c965b0e6459648c7918e5fe2520ca4116a92fdebc58a8897eb192ca994be9888a47625c7cb8f0ead2f66164808d2a0d29763388a5c97ab09c417f4bcd852e1ab23aaca6115121d5456847e389ce1f8a5bdc50d2bcd0eae1d58b7a978f28a41c88a1889430dcc2504bb7a44e1cda5cdc08529692a5635a8b9a94630a2c54a458b8b1628c21efcbb707c20f7c8534bb7a1720fac8544b9b8d822e6607f92f897274a7cc004b8da56a1b625c2c2232c912e069d6885d0c612a4e1d08a9296ff2ed42608baa96fb3b2c0ef8fe096d703e4bd74b438d6a2d0a5aec6490ca21b525aacbe9098230025a3c28f050e0a048814b438d82197a5a0d1e923f217848a74b3787325cdc93a4b2f9f7e3aa40e39048965b1a4c25d40ed81da039c7204b2b88ca118436b4b298022112c21f8d94964f013c02a84b2960f365c25b431986320c6c0444afba38a4354577c5a523752a961e79738953f1a4cb7484b08e8b1d1438593d925ed29be2d687850c612976334855e85c74dbc1714a47ac7a52ec6544a459a8a0c123dac04f0f690a5634f82b7052a0c12520c4cb098a2f62170c2e105d6197a51bc1db1d810b5690b82d105aa3b8a20fc441083d26864d08a3703aa07647514a379d6e077c7e649a19e16408c0e99074880f101c4d04a3394663b147ed81d3209928ce5158ead038e3f0a515c1c1037e3a6250dc89f18121efa323c1131435176e2ed86472fb1190e6168a33146d13ee1838642877f05ec27d437d877e0df22c5c57b0b15103e277840e8d57) (ReplayFast.packedGroup 6 0x123c3cd9619269e45bc485959513ea1ebc8c48cd51901123e0da8f891aa2017c684915b02de59c20f5c1b51f12017c3d387b11bd1042677a848309124e0c8c396430a6e608a02fc5331dea06d47c4817b00a245a408481bd03d607dc8329187021a0244115837903261f243e587b10f5233248ad805f09061224245917d22ea4d6422a8d2b1b0a22ccba382fb0716248202fc0912912030402f82d72dee44bc19d9608821314cc77a916902f635449a48159045a53bca379065021203748be848f230e14e4615448f83b2024424494890f4a1e542474ae995d22c4a6f4cd51199234248ad4dd7a0ca04347228de90f625bdc664833b22b628544028dd69bd31e6c3e486249bcf039c0708e451bcb148477a4de1836241926efc1a71f11377624d93f49bb740242868d6e9baf0cec1a28c93221d2d4e1458285221e2d4c8974dd5889a1104223918322ea45bc256852327e9373e22d965e9b9b037407780d5094645f26e5d34920c934ce0b3816d20124f447c44cfd937e30da633cd5101fe116c67e86752d392fb66998c671a662fb262cd0bb1c2611e485f44f789ee01aa4c4cc591d3d190e4c486429b93087c08d85a72e75202610f83ed1011371e7398e210b4639c26e2c70f2f1d370e130830905561fea2f2c7130bc9370607e950887470e8ca9c873c9b7f1a7c3b64dbd86f249b2312c62500110536089835f02990f76046803507b9179634382610bc936e601884329b6b3b8c1ae8ea29b5b071c0f090a09b5730ac9a54da5966a0404c2c4da180a24d8a6c7d3cd2e0d221e2768cf0849f093c4b145fb8e36184c2fd85230e6d184630888872bae59025eec311155600141cf8a6895432f741d08aa092471c6c61a492192462482440c67f11012bb645c93ee92431fb457643e587ca24826b7c16b0216531a6b0c96d05fd3576b7c8fb697f711943289828896f1a4c25b4645a38a43540e5902282631a4c098405797f6191402b4d5388360a0a384c39f074229b21cbc5b30e120e5a579cd97300600ca576caed074e2bca6a6cc390e75349e7d18cce99ff1c6c6d68c70973f2e7cb7e4af795ee349c67f46418b6a1a1c32045e38e22178a17cd3a305f20bca358c0f92769004600886b09a6300446d24d1f8022347a572c01115c934be00896268d73004435c4d1980225d825ccc01117312d0e0088b429a230044a984a9580222a52170c01105c1342e00894de82b700440ad4ba780222e9a179c01105e53426008926299fb004497c49d78022275a61cc01118712abe0088aae99e300446b74ccf80225f1265fc0112ddd32c600891fe995f004496e4ca5802259aa64dc0112e7932260089684990f0044ad24c718022505a637c0112bed315600895c48247004409142ed80220bb261fc0112be130d600893ec98570044a6e4c018022539a3cfc0110f3d2ca600892148233004408c4b178022493a28fc0110a3d197e008865e8e0700443814b0d8e36334a583c0110e9a4d6c4eb8b5695c319c43378aac946f09848524601865e1802210c3f7084128c60a28a4a929f192c32986ce926b1a7458348af82c2057c013807d01a92266208825290e75bcc436406b80221d2c03547c79b322c3237fd7452a162baa0d1d53503451bf633a86d28de3052c9678fe085c74ba400880f705c51a6e1d89210822f004419795312839015e5fd8117195e015c7e04657853218ba322c1d1195d18ee322863b03ba07440f28ea48c77191431d905103b23b2a322c6450cae28dc8254657838a073c75546458c76434212bc25704a1186e34588728b9b32c425945bd831e30022dccc710dad0b7e16f861a822f071461f40df81be045a148c085052105ce0b481728b6f155457042b58d360ad2137c69b04dd151694f93a525d50f7602383dc897315ac2a2440d8cca4812204c0e528610e5e38a889886df00e451843538e9a4cba15fc6f5057d0a4604393fc850715f49b8417385060dba09ac4431c050056222801482231f1c2044019820a118411040118022195c37f801903560e3400c81b5036e044437f8351193d044639987350b7a1032008c0190022100c37e97e4803304d41cb811109721cbc322805305220154594801100760114028801902e61e2c3d7850100aa014c02886ff0b6e16e4c208353191224ec4a289470b9a32946ae93551935191608885010c890a463788291050a3462378cd5d050634ba322c397026a24d4c2086ff06a6327a25ccd61072f0e5c08887330e6a552c0dc840c872f04d46438396881b00442db8dbf18aa2d7c6884397826a04440c593c8826b044409a87332b3904d66c78cfc822304d40888d530de2253c39d4135ab3a044625c81af097219140dc954b02221cc42db840c822312e432281b92a96195c37f838d03061bc439b8111072e353469888af185604d464f48af8096004401d805100aa2c5c67883ef197e30d44579254881b333c637840c985730ac07c8da08c8b36ac25c954b002216dcaac87310c8a333caba8b5f1a11333e00885b7199d342668585a71a1136ae0dc84b8881b0fbc2064d8f87de353267cc599079e165a322d59f186916f600884030c8a16f414e968a99e3363c0084c9fa8ee525ca4d4b17962e327a667cccf186a2d7c67c4c9f99e205ac64f4cdb8d424a92655c07300da138a352c4ab019a1a920b9c17319b6)))) (q (q (ReplayFast.packedGroup 6 0x9ca0f7cef50906126ca4480b922f906ce0189817086e048698a892080f311646af85ef19dd019e084918703e241940de805f2012044c033918313221eec03c917d03f63bd43df87a9012202e405d84c1054901e6084918703fa45a40fd8ef5024206cc0298078836706cc0f5c05d244906ce0de805f201204248c381f120ca044c033918313221efc41281fb1dea0244024805d087a118c22d845522de45d401d83f708421df42ef85bb045e09da090c1bd00be4024084918703e241940898067230626443df88250f521eec3d781fb1dea0244024805d024210f4231845b08aa45bc8ba803b07ee10843be85df0b7608bc13a82cf195206cc72241218212461c2c895ec80cf017c8048109230e07c40fe916903f63bd402e81bd03120c0c033810303d5019e0de8109230e07c40fd830300ba019c02a922480cf04248c381fb22fa02e402f900903e23bd40de91750242019c2208a1b0ee1042602f900900ba06f40849183031207bc77a804f01ea23c443b808922fa45d422e851522de57e440a87c3113e4c5a0f7c1092306017c804805d03de14548ba805508ae48920f7c0b503de04248c181bd04ca0c0e230845d08ae0482132c05d244a07bc02f900920ca044c02e81bd00aa45d424583030f7e227c1328f891942456a181c7a9104a580cb1a8cb71c8a45f40a9916e83df377c0f68ef5060645f424480b903de45a408491830312017c804805d037a05940858c7b22ea015422b88772c463914b0187a70f621ef41ad915b2c3624fa181c1ef22d207b477a81092306062402f900900ba040c23081eb936a022489782fb05ae34ea084c1eb20ca069c114810883d7017c804850d037a044c4c887bb0f321ebc3ca81b31c8a023c0f5819303f23bd41c9934e821307bc8b481ed1dea017c804850d0a92159c02e8f89021616848be8103021202244da8da100f344bc17d82d71251017603c906500ba0d9c0d58882854b1e643d7879503663914b1e8ef503f207aa0d9c1b327563e22131d5e11f1101e6131805d037a017c0b7900900f23bd40fc916906b61eec3d7879503d639140d98cc91f1107ae8b4805f2012023c6de407980ba017c804816902de0d9c13e807f010e06f40db8e4503d6461c0fe916908be0d6c18187bb0f7e120c3cc807909b658f425f917c83d7017c80481b51f1202440b48cc906821eb45fc8c3d0f4607aa077c04d04fa03bc93b426580be40240b481bd06b6053c8b4851503fa461a131c05d06ce220a077c443087e091c8c14067a2ea4e0c24281fb230d01768ad848f216e0174131826522ea45f41528067053a443c03f808701063614897827d03624194077816d03723e22077c0ef0072012c3bf87a318d63792132d15b091e42dc131917d01de0a9402e8067053a443c01c807f010e020c6c2912f009609f4132878b0faa06c483283fb0a0a1d7a1fdd10f100656ac0dc891884cb059c0ba816d2012460c4768f8884c70174043954d22b601740a9848f216e01fc04381bd09c6120c14e82a51006019c03f918904fa1a8c04a8de70a42419477a94890f4e208c3074153a10655543498c6680cf4624227844b088a45f48b79175210655541fc85b880bb456c24790b7053a443c01c807f010e020c6c2912f00960a948c48e4502a601740339187041e0824108900920ca3bd4131844f08a2112c222917d230645bc8ba85231bb9098e073827d00fe021c3bf96330f4645f42f6848309b5019e8ad848f216e0a948c485a32306019c225824789fe45ba033c27d22b60a9403f808701063614897804b053a443c01c848f216e3914073815300ba1e2c3cc853920ca08040d7900911823e2202ed0b700ce059c0ba816d2012460c7c4820f137e082c08a918720ca0b4c02e8ef50a1245d42dd853909161e842114153891e42dc722829d221e00e403f8087010636148978231054a462413e81bd22d2099477a826302a6402410681ff230e41942d191830a160fec0b68f890a0645bc29c879b0fae091a285c44f089611148be916f22ea127c1fc852b2bf50fee1328ef501ce44bc025877f0f2616941d7826722fa1d3c2dd4153837a09f403f808701063614152829d221e44bc1188039091e42dc722916904ca3bd4073918902ce0d7c1fd91832b661efc0a9814d0a1a4194103918687f7059c0a18e4501ce0a948c4807f010e020c6c2912f053a09f41fd910f0072012c281916f08961e2c3ea82479216091a131d169091e42dc72280e7053a443c01c807f010e020c6c2912f0462012c152918904fa06f4285900902ce0d7c13187930fba1dfc3e084510896564c8c1916f0ee3140c7c4450b8a16391229cce451216562a285c1bd04fa01fc04380831b0a0a9414e910f225e08c401c848f216e45a41328ef5041a461c8c485a30b4a460c8be97af2b861d3c24180d10ee217e48ba85bb0fce15cc58e426581ce44bc0259189011a0b5caec87a70fc25394132835f0bbe16ec8048957230605d4bc2448f80be402414e910f00fe021c0418d85225e06d47c4924b036e242a0f5c57d2c0505be02f90090226042c6ef906482133e2421e846108b611548c1916f22ea05c41fb848b0a16530a02fc17b00be07d46e5817b0a66017c0fa9869010253bc8be8109036a3e246a8963f1a12456c0b78ef501f6391404680dd006e04340f594b1059e) (ReplayFast.packedGroup 6 0x41940ea91691426456c0eb918700760d7489782f51b4653d48be80eb221e375484c405d80060ed2004c003216e017c804805d2306024c287917500f2461c0d590650142018400487a48143024c2848079230e00ec2cc4061895a07ba004c003216e06dc72281ab20ca01847c4816f00ba460c3d78795025e0e44004409380c23e2400190b700ba460c02f8d6f201101e60308f8900ba460c00190b700be376a030c003036a42da02ec003216e062401d94ef000642dc0db8e45035641940da8f8900ba456c66487b30f3a1eb43e2816f01d6189202ec003216e06dc0d5805f201200ec0da8f8902ca48f406e8dd6800701748c1800320ca06bc7c4807922fa018472280e7007613fc8b7844708f232d42d2883d230e02ac2cc859b09060004269407980ba460c03c90090006419401d94b280f302840019065035e3e240308e45007634cc1118093230e02e428485150ae245d4a5580788173042c0a78bf90f760e745a7409380ba460c11184610006419461b80a100c2391401d8d512cc23bd4a55809309060e0428f8598814301748c1800320ca06bc7c4846100c239140738035007634cc111821f01423bd4027809b01f25a04480918722ea02e4804810b0a2a559c3df80ef0112062c44140b98076000c832805d2966460a050c0611c8a000c832805d230600ec11180a1201257740a4811d29aa461c28491750916580c3d38813196e091a050c0611c8a023402e9183000641940d78f89097a039c1118d4f1a9613fc3ef834f278245bc3d6867308ee1e8c05d8ca90ae24a84bda40938626291a030cde10007379c02e91830a0201748c1803b1a66088c7c48037021a57843d687b30f8a000c8c38c430b4a3bd48be804f01f21184b2f849f22ea1484722808f032a15a4077834f011205fc8044003843e3e2408695e10f5a1e8c3dc87c50f661e7401b805d2306024c8be80ab00c2000c04780911c8a3bd4079804f1baa1dbc61b888304fa062c5a9808908ca4622030c05d230600ec69982230326028477a8599095a45d463f80b900c2310480440b986da0e9c8ad916916a61cd48c440ab80ba460c11185090a4e0422050c05d2306088c01d8c6b017645d424196668127159c02e91830446352c25e84610b5259844338ef5012202ec3478193032a120c680954d059a391202ec0ab0172087c2d3917d00ba054c0dd405d8156419405c8f89021a0174049916f0892579c28480a0815702ac2d3917d00ba02e47c4822301c233f4084c34f2011038601d85091c561664804849b0a1e45d205cc0b9035e419205cc1410372391401d8223043e220c0c180b92012044c070837700121f2c3ce958b2556242a070c03b142902e608a93cc8127039c0498e448157087c44140938076038477a80931b99028602e8223007657843d687a30b32120c25194891de901e662b8ef480bb168c8c3403b807642dc02e918300f23bd42d180a080bb00ec85b80791dea01748be85a50143461c1088c3680bb00ec03c8ef500ba23c40c2818b22b602847c480791dea08448c3874f00f23bd407c80ab201201740de8d5122ea145444f8bf90f820cec1a187dd221e575c12c8251262644bc6518029045e0d7413396cd0b760b3c2e88c5501ad02ae03c8ef5007642dc10691870416017405085a30b4a05f48c188f122f901e601d90b700f241940558201201208248c3819b01c206bc0d88f891c8a023424e93c107260e842b58bc4815700ec61b90b680f302ac0a08078815701e401d805d27d2220a03cc0b9012200ec85b81bd1f120434055900900f21eb462187c5230e064c107981a81573e24086803b216e024407081bd01561e9c3e480bb03260424c2f87ba821302e4158868d031e02d401d814304260e9408690b702da00dc04880e1008e06f432380610e2a0cb41c898510f6604241f687fa82131424241825d04be49dc3be843d08320fd42199174818305f4b0440b9807642dc79a803b216e1a3c05c8141030601741ba40b98f4e02ae3d880798076098c85b406783064aaa030c167291900ee02f90090212461c0f881fb03fa419477a9169012200ec3d287951b7900ee0de805f201204248c381fb03e241940fe916900ce00ec89780612306062477a82d705f6024402e95a11952030406e80b91c8a120c43b917d22ea1184270841b2c462444496406186be3bd416b850902d6143c0a691750f821efc3ee87a92b42018405c826922fa177cb4a403b80ce142402f90090212461c0f881fd22d207ec02e8079015600ec0189817056a08e498c8b73087645d428791830ed229048be403b80a601749128079059e019c02f90090212461c0f8906503f63bd40fe804900ba06f421e81212306143c8ba845508b2114c8be918922de02e401d95a10f4e59e4b46915b051634f48878d3706010486084918703fa07ec02e80790156019c284846108ae24bc2cb407980a604248c381fd22d207ec77a81f120ca017403c9183024209d42ef81eb08c2117422b81b2824304248c381f103fa605c084918703fa45a402e812104f106ce8ba917d22de0fdc20f40798212461c0f8906500be402408981fd22d201740de80790f7e0d6c8ad8273284a605c090407980ce142402f90090a1e45d403c91890212461c0fe916903f601740d9845522fa02e4ad994f5221d06ce0fe81f10366)) (q (ReplayFast.packedGroup 6 0x21742a6854b106a4c1c458848d1b32504426284c7050a2314a40417983661c7402a830312ca256c4ac896112ba05e420d84e7097246b2181c1b30e3a014c0288359067e26c41cf8302867f0d741b6833f098a27021b6c4c5139d0d7626289e2867f131419f41a5ae1e2542010c021003e06921adc35b055a27b43bb871d0eca279c4e9835d06da23a40d985931366271447b899a86db01bc036804f00a206f4116814c86bb132c4cd435b855a159c02a877511c627cc4f392f7116e4acc1a4cc69138a266c9d689d2860700144a042cd80aa014c4db89e90d324f9a156c2cd0e3a013c02a84b300a6014415689ab06062364627834912e6269c2b7895925b2249c1308ee11b5a3fe21a4c051009e015425988d90bba008400f837703490c0e027805509660ab44d982cd305e0c0c1a1c39512e50c0e010804f079e066c35442b58ad2269a156c2cd00aa014415682b50ae20c0c29f89b886074b9c00789ce856b0b3415682b5139e13146ce805523b6013c02889890a7e478428789b8856b1dd416642ad8ad60b3402a804f06860ab48f0800f25ce0154028830313810ab6166834300aa01442a4853f055a1dd44e042ad80aa013c02885490a7e0b3438e89bd131213148ed82b5026a0ab46538731036a24221a1c04f00aa01444c48509068613140008c5b23b50d0e38e877513c60cfe47b899686071c7cae442cd859a0c0c19f8343171a013c02a80510afa2624273826510b6217441588b12822267c33784c12ca660c429d91da86870c0c19f82cd0686271c6d085493062267a1a1c303067e0b3463492b715410cfe166833f18d2271219fd7d713e50c4e47189e6860731a4166804f00aa12cc02889d5158226e44c589892552130445e91db0f0a143c90642cd809e015425989b3074223f215ac053009e1784770848722890ab602a804f23ce3c9c24391f0854b167495f859a851701540278051146509d602780510eea1ffa049c6a300da01c4167830f012502aea8a93cd01560f5a134c20f1871099e33f979484cb15ac9a94263863e2c84001425fa75a1d1c23682ab2ecd081629081f9040a06ea12eccfb161109268c085a32309091e11781b284731694656422f8b2a4b9a0d9c22f038206cc118cbcf07262b52117c39503660704a3041eb8732569a0e0c1eb072a070210dc40d1705083680887028403199410041eb83d60702100c4cb08da1d220f7c39314c107ae1c88393000a29d20e0c1b30382525c0028b3c838306cc002839f0742299a0d9c5950d3a245a0c2c57b28e905ce0c3837482df19fc23584c30921059e5998b4a82a7140409e8cf70e7505461b594d10e6d053e262867f1a0905366a185fd043505260c89451101a0ab2097d073024340840e98f08821330bc86a40f381f608b2077d0a91dce070482d40eb87620e9c51340b9a83651bc055c71f185501e66d5852d285101860de8c4e80734e1c001401d98c602ac6ec80791dfe014c77180511d4601bc745805d1db600e495580511d46014c7718e8b00ba3b6c011807104a63a2c0288ea3067633a43d9886100a63b8c02e8edb02ca007476780551e3201c49d785bf0ba63cac14285e1088a4d0c304800300bf1a8cbf0403980a23a8c0298ee31bb2017476d801d1d9e01b4011807100720cec02f82c904a6000c3a083268073014475180531dc6017476d80391a25017e02a8f191e2210fc0288ea302ca376467487ad0f661edc40f879d104e2fb402f961f1e49017e02a8f1907ee10fc0288ea300f23bfc0298ee32bde120c20e95cd00c23caa02ec2cb249500e678880511d46059408580551e3216fc6a0812c803b008c038805f01720144751816700aa3c640298ee300de01c401c827f003a3c4407581b91d1601743d984df18fe3c7a075c01d1e22014c77180511d463764165924b0a0a3a2a00ec0531dc609fc01c80511d46059c02a8f19275e10fc6318dd9003a0b2c3c5924b0f323a2cac581af1d6d02ae03c8eff00e2328202fc06f00da01c4039805f0992007202fc33b00a23a8c0a08e8b19d21ecc40c87af006e059c03c8eff00aa3c640298ee300464ebc6c58f2b01563b6c1a480eb0f160a0400180ef1e22017c0118b5a81df174cb5440eb80aa3c6463e843f08863c4479287290f3d02ae19d80511d4605047458ce90f661f6401b816700aa3c640298ee300de01c49d7827f04625e6c1248c7f24ee37642df8f1f087e59cc788407980a601447518db5015603ac07780791d1503be0a080eb00a601446da893a81d7008c038833b067e02e2070c3eb000502ae0288ea300aa3c642878f250156140474540ab81560cec0118071068602e61288eda8157014c0288db512763a8c771817310021ebc67481411d1502860fe8c4e81270c940014079a8d60542030c50f0e6a3c9202fc5bf17f901761a28ce880770e741cf8a0480131944c02400380ba00ec00190b700c2017c004852901ea30a2030c003216e017c004805d0a52402483281d522d2284c8ad81d7230e00ec7c480611c8a52a4ac6917505ea4d5489787ad06ba1ee4b49960d230501867c48003216e017c004805d0a52402483281d522d2284c8ad93550f5a1ecc3dc806102a2142400190b700be4024004805d20ca075c8c3852901ea00ecb06822d23060214b49922922e9018600190b700be002402e85292012) (q (ReplayFast.packedGroup 6 0x9602a80530d8e17e200ec01d003e01b4039877509c50086038806d064a00944f18965129224c438983af06d20cac3438dc3121d007600f806d00e6011426d80a10042007c117804f273e1d2c00e84bd00da01cc38b930111e6159c93280b30a921cdc2ff86cb0022000c15480e5138a236c4dd89b915424f4ca10886527390396027801d01c64e7c059822f0a9a039408d88e9133605e63c493ac82371d1c1d2871d04ea046c4ec898f275a11b433793a710be217432086e1261a266415a411b80aa013c02887052822172c2e493a7114e22c414392d70f0a3214aae8a2b0b5d0396037806d00e201cc46e89d31392262c3c0875a816701bc036807100e602cc2d4886525664b8407293ad067e274a072c99b2822263a059c9c513725e9c55040a18042028427f87408143008438b936881274f4c96a40458ea627ca010ccab003f05e401080450126013c00e806d00aa014c00f8071064e02cc0018cb30622336c17d88fd0c4e0394050811b05ed039602a804f1cc639aa022c9ed0742243a012ccb3000500860bc8021050600944798055009e011434997990a3a0b74072411183562682072c06d00e20c72022c9b7076e249c16e8a79195e0eb44b94025804223cc16b8283004205e4012804f00aa26dcbcc82dd127227544cf866f0cba11a459385670d261d0c4718d03059a0ab44ef86870e0a31a44e3871109ce4e6442d885910a6226c1588329070e261a012c02102f2009402281411f390116012833b004205e48dd805523661104027801d01ca014c89e805120460b5c14186a300de01b4022807100e600dc0b28ce90f6621046c5927709a6471c140827f1a0e000c2e586b31a062722012c02102f246ec02a91b3009e00740728053227a014481182d705061a8c022802300e20094a8181111f3a00dc0b281ad107e09fc1289118835b341c4e692c3128504460108179237601548d98441009e0074028902305061a8c08883130a0a46aa088c0e509a620ec41e87a30f325744b1e9075035a396a012c02500e6344c88c8111082a46aa088c053227a09fc02a91b30882013c00e80e500a2408c1fb83031f3a0c4c08884d2862711e40dc8e5a8607110407288c085af0a0c0108179009e01544d9979905ba0b5c4d9804f00aa5e6416e893312ce014c89e805504c20c4a16bc933075e259a141c303004205e402a804f003a0d0c14182dd14f232bc479931b13e50a0e02a81790042013c00e834305060b5c4998303804205e418188f3009e015431384830b2d0c0eb2e8283009e007402a834305ae0d2416e8a79195e0c0c1ad83ad12e90d6e90c8671267d0d2649c83b3123d0d0e8dd848723650ad649583cd12ed0ab62d985b513b106961558cf2804305e40108055009e159c31384b3056a268c97189b70ada269a010c021055a06944d9432193ce24cc1308966834b05e40d282ad13e61a44681899b00de01b403980710992008c1298179034a0ab44f984c1122a0154027862700de01b4038911d063a49f41e8811b11d10ab601081a502f201bc036807100e60ab419089b7069223aa190c2ad004205e4190834306b60e4c465435b80de01b41a4434386860f341d088f486870a0c02a88e3009e0074037806d0686233c1a4c22d02350d0e05b87628643236402a88e3135605e4037806d00a6013c028839512e62744493895904c208b44ce42ad80aa238c0108179055a0f3c1e8834305060e5454b895504c22492156c021034a26dc15683cb12360e4c4c342ad82f20a0c02a88e313e10a0e027801d00aa014c8a18487228d046e027805521ce0074028811b038e121c818402182f20694141804f00aa17343108021133e27544ef8c690e0a4e9c4e34021809e01540bc85cd0c42069414186930a3a2c9c2c797d5004209d646b88db11ba1e0c46f402180de49f40bc806d00e209d401089d106390a0e02780550d261474593806f00a227cc2c797d524fa271447482750446008427b93da834b0e940bc805500a6013c47181a50966189c19089ab116e2d049708621135250444d941a580aa238c1d2817900de01b4027807100e606942e697990c4211a432e8c6905060ab445b92b325c20d2494f833fa8222722156d2f70eae1c344de42839336264c4c5898f15424bdc382866909ce22dc3a2920725660ca41bd952b17b625ba0d2c75106d905e602a82ad0ace0d6c0bc877711c60a0c1d28c6d041206941b68055009e5e644a584690cba0d744e6898b067e4b0cb87894286bb0d74907855c86bb1b942738757253e2a820d2c05511c6159c02789e918d2165c1ae97990cba0e7c0d24321a5ee4b444d54283855a0d6c0bc8777050601bc036822d03e20154471856706420db663485968643015402797990cba0e2c190835d86060cfe97b839512ea4a7c4b7428398da01543bb88e32eca066c1418321872a2a5a141c18f0ace0a0c181c395130d0a0e1ca92f710ae25d20bcc2ad0ec21d941ad877502f20a0c037806d045a0154027805118d200142cc84b50cba0b74190833f0606029a19fc8d111ae233c38384cb1a510c0e0378023009e014403881af09f609441ba890d0bce2342141c14511c905e63ba82ad0eca1c741ad856700de01c42c981b302f20dd4181800513c6273c14189c0860700144d8428388361c44342846f008a2224436828310b6) (ReplayFast.packedGroup 6 0x2ef40568bcf09961c5cb8e8d191452052c1118fe1193a40d2056c775015901460568775046e01445da8b7f0e3e5c6c51484b90d3e2f3c26492d308ee2a5a028c2372e3628a40a7871f0d3e1dcc25c80ad098e014454b84c98cf6132c332822300ee0c4454d44c7846e0c5405644b9846e12e45de971b145215bc5e244b98aea15c451482471769053e0568237029e0c563ba8bce829f159c11b8bc5062a2ef4b8d858f14522ed4111814f15350c5611b8665015a1d943ae85670d3e17c49d6822310b628a41238bb51486124c54b4237815a1dd411b426989964b4c9e98864846f0e8454c8179800a327a056c7172cb609a49cf8315015a28845118a25275a21744589411145102b6134939f015a52445de40ad862a09a40bc8b750296088c9cf87172cb61a7c3a58d191fca2cd407d80810192040c1ff80ac82f305e4134939f0d3e1c5c3b683a52762159cb2d84b9098e13242ad8559063212fc36b87392e8e128cb04823689931c5c3a58d1910421cdc95c862b2a8a2adc0c393dc898f09a49cf87170d3e132439b92b90c560dcc26344c984d24e7c38b869f0ab61564263c319097e1b5c39c84c389ae0d7225fc30309ae0324355926b1ac112861fb808506c10c5634f93b104d24e7c38b876d074a159cb2d82d909422a5c18a85ff097e28845118c73144d12fe18a85ff09422a5c38b874b1a320b6425f8bbb0446132c6bd8562897f0b6425f8b751786052c11184cb1fca327481c44bf85b231cc25cc71716ee4eb40a588590a324e9c5e7431585b21c5c18a44a185b21c5c30983158e6e0004a308bce84d30c5454b869f0e2e1db4b2d93b10e2e1d2c2cc85fb09da4d6c2a9826927d60e64ad381538282054a18ac69f27621c5c3b6965b0e96177c2cc84ed26b627bc2a9892304d2150c18a92750696569a24ec5ff0c2e60e454b4491882e4dfa247ca5307422bc2243c6a3062210da0bcc569099605e2242c3d311e5116638086f505ba1554b8384591a6a149223fc48108f30fac77d44779486219a206c6e50ab90ace265856f25a62154a2841198232048c0dd42af8cca132cb9188970f0a223c959830f0d0211b420693970ac24b4c15782b309d213acbdd41298cca19f44bf856d099618c45b79213118e2174416817508a2153c113856108fe04a44274465973653ba22fc59b0b3a14dcbcc444982f653ba223c32f035a602a220c96d076a5d1a160c2c1240d10de18f800281db03b485980e91c3910ce226845123b9108e329864b01f22ca20adc17f02b508361878002803b00741064421803a2bca20fc01d19fd068e00e81a2883b007449a4019803a006220cc01d16190fee00e860087ef007466943f5803a1a921dac01d26b105de00e8176875b00745a2437b803a2f7a1b6c01d1979091600e824486c300745db435d803a128218cc01d0631005e00e801686b700742eb4353803a1b6a1a4c01d06a50cfe00e8b3e864b007440b4321803a25ea0b1c01d02c50c4e00e8d7e8607007491342dd803a489216cc01d24350b5e00e920a859b007465842b5803a40ba156c01d204d0a2e00e9010844300741104283803a349213fc01d1b7509d600e8db6847300746d9422f803a36c20d6c01d1b51061600e8892817b00746cb40b3803a3642019c01d0065022600e808880e70e842e5855e80e328b48bb406f945a45e2036c06d237a169c8db406d8b461dea029c053207d01565f8924480a73f942d3903880a3007495f93ff08620bd4138872f0a7a13d46c6404f87520e9c5734045a16608e4857402583be3f22011c1cb1d8100867fd91430a1e453200fd1f7252247a200ec01f009e008400e8967076602cc4a68045003e01bc4f392c111721fe4b628321035a260cb8594ef017a23a2010c395003e013c0598071003a008c012839f128e24f449d802107664e444a2825112c5008600f804f016600743a8806d00a601cc2708777162a0082027c06d00aa01cc471822f030900961cf806f003e53bc059801d008a1d44027805111a21ffc05e8777004a251a05ec01d008a1d4400f8053009e01443ff828b04461ddc36380bd0bc23f4475d81d3208908be34c84e0835b0e4c1ca8914830b015402993e681cb1a2c16c83eb06c102ce059933b268202ce022970f056e01c40368c51003a1d4400f8055009e02cc30a856701ca245449983092ffe000c45d89670eee00949408ce713cd0396022970f056e03941d088ee81cb03941d0890281cb007402a80452e1e013c30a85672ffe4a7c1d088fa816701b400f807309b5028660d90f880c34acca95404580c2066c022818f003a028405989748143159c050898310ae60044aa40a1875a0e5431887e310ba27142c880a080c301840228567031e00743a8805311ba0a9447092f710ae23a2030c04500c206f400e8751003e014c1528567097a061411186830b5e2734687899280c30ee400e4045831e007402280610772014400e801f097a01540d6853f01ca1c342c687572fee22f20d6c01d0af6014402785db003e00743a88c2d02371ccc61940e5803a007c25e89b90b0e604c43192d280c30184022c1ab003a011407283b311a5039602288dd008a063c00e87e318d2236a022c19b305a5b2c0c7801d008a02ce1ca89d28143160c0504045874a1f8c634804481430e544d94045872a271200ec01d0089))))) (q (q (q (ReplayFast.packedGroup 6 0x12f45288a85015a0c6c18c89110a760d7409d85ba8c4b18942eb8a868c4b2a0453f856914f62a249d3870505b2157a2ebc5d7073e2a2230ac20718390be617c8e37058a389217cc2cb0592441a038c777007101be5918ba5120a3092022c04500de168c03841a5a75a216c3398a97034a13a2086c10d13ca04b2161c3e12d7d090e12182c285e70bcc17c45d3a38a43e41f4800287eb0fd410943df87be174a309c93f24790eae0759394807f32ec01f83b907550d4637a872d06a1182668883508c0747048e285a321a905fe0bf8d0a8c032aec5019395170a2b5a027c04f091e0ebc5b84301874a1d34327865b12420c6418045fd8aea516a2c0c2230b0117e643593bf1065030e2fc80c2857f0afc2fa430b8616000a14acc61085a0a522fdcbdd155117e6a939501170d17c618f8b9f0005083618f820c8bdb602c1ed45eb8e22354a2c0c32d0762139c2c08191100e1f3434d41c98bd6072487c45eb83c607447f245e7842a487c64345e587fa50ea231c463020602222ebc00514c916f69538ba889d3014424743df86ce0fb41ef40258b7a13a40128eb28ba70f7c1f190b8839b07340e18ea68b9b09fc939459f889a5a322cac0c104d901be03790b28397072c6f9452ba0e641b4353905a875b03341d644f9962215ac58244758716068432982bd13b6057221fcbc50ad62ed2161cb9d0742157a120c71f25ce1dd42c981530a5504fe25e88c90b4a16847ad40af8d5e1aec32f407387fa141a02ac165006d014e07f82c30dae180c19780ff05861b5c029872b2401014e19780ff058625b41c6819d24e6066c09f84750dae185cbf683a50bfe0cec3a6870309f205041aa824107fa06c4b9493b10ace01540298ce90f661e7405796f900e628445028a49061210fa057c223000643bc87080af1c4111d607f82c3065e25b41c69273033635e2161c14105850c7619785d301ee51ec628927285870cbc23a97290ba60c7423a8691065e5ca42ca83510b3e49cc9d8806b01fe340c27c85670e2e0d54a7a8911137e21d41e78dc104820c1c3a6808109da13dc9c287370bfe0b0a21fc2ab0bc90b0e1d2843f0b9a01cc51d8a1d1422281452492af058617922e6c05300aa372408590f527b6579a2cfc38311e51656197835501fe16541c64475865e0d5423a838d056e37040dd4475865e0d5407f847524e6194c2cacd03192111d6197835506a203fc3a6838310ea26fc2eb85950bce2c5c2cf95251b3612d42e685ed08e217ac23a45ed8e9a0cbc58b92a28bcf03fc2ca83d88baf175c2cac32f06a21d342ca45d787060cbc07f83d90b3e166a071c0e3193116e63a6937701f232bc1de42499aaa09242d1828522550b363a682cd057a00ca28cc775257103fe07f812b86e604eca0e40ff81fe0dc4bdb40ff865e1d34491812b01fe0414366808906c2116c23ac1410c3d03fe2eb92e702560cbc3a697b701fe11d41a683fd1a5e344428397470a32116c93985b90ef235e4b314475a5ce0cbca0981af06a903fe19797b92f6e0d3407f80890606116c26a874108ea5d1cc0540ff820603fc0cd81ba88eb1d341298031005208d423a8b428baf175c04484d50a3d175e26b851f8b2e33e4479412b865e1d34230812b02820d441aa818b00320a7404488f109ae1cd43999747143e49cc6bc82ff07b64ec428f8cf882571184197819b028204ac07f822b0375174e15089ea82570d741a84049820a542201bc049006e04aa2e8cf9d068a44622e5c3030dad019e1a680668b93164442345bb8e7a1c6431745b585722e9c644830083b7076c0f181e503ba3a322d9c18725551656396858587fa1c0a2c1cf590b463e9a2bec10b16f515e609a91da8ae337d47ec8fe316be3f3a036c06d219e4a5c8684565872a2ffa2b1d70f2791071e80b8f01038e43221a1c3431e1515864908d0c8abb258c05682352d3100e618f80388aab16dc1ae42e18d860b8221fcd7323aa10fc8f243bd81b21a4c594425d91fe09720a4c3bd0291045e3a681168a9b0ddc67240b98e9602e2219c4430865108e32d8422862b1d3418a44318df634c2148c08105210a669ff92bf053210c42a9869909760bd41398721265a01f4ad642a385460c0c1934295879a0a522a5c5911aad14f63a68cce8a7715642ad80888a73067c019452d832e066401944f588260914ba8432599961bd41928738823f05640af84f5023e33c2295c58f0e961dd42718d88894b0b9c97442f3894a0bcc2118c548a531bbc37c85408a4f1b3497e452581ee5b8a291c171006e1134abb451d823a07fc9e645198062226228bc0b30e05142e150845b020a257a281cf991e8e075479c44fb94123d52275c2e72ced13a663b81db89d2076c0eb8e9489d33aac0f08fc089c730e49ad44df88f64a1cbfa44d398e20f5a1e0c3c108de16140c885650dce1b7437186e90c79099e05b830f0cfe13141338579111a1fa4417928b2df5068e0d081a2898f099c263888c89930b94b6a44c78e8e11bc44044b98eee098a23bc21d042e03d406b431589e20cdc381412988da04a211bc2bd033e0e2a0d6c37f0359053e0a780511755053e0a78bcf25ce159c34883150e2e164cbf98bbd16f22f145da84e70e2a2eac9d6849d11ee216454b88450a2d053e18a8bcf0e2e0f4c45040ad8c421bf2028c74b046e053c5bc84b900a2) (ReplayFast.packedGroup 6 0x280c2b48223028a1bc21fdc26907420014562409181220432134c03d073e0e8453989f714da09a4534403d854e0e7c1d097092e42066c1e78247007a0c7c527854514e629b41c58a6b075e198c1548d39098d0eae39d893f166909a62b7826887470e7c1d08a6d14d229dc4fb846d0772161c31f929f0eae217420643739582308431742918e3218741488736854f0a9c1ca83a1153a00dc2b68373152211ec5c98a8c86e70a9c1ca83a1153a15b41b989fb0aa613b4546929f256e4bdc5479511152d0dce1dc8d0703310a9e1d08395054e0dcc546805109090dce0bc9462854f05e41d0839515320e540cc8373072a0e8c15387170eea1cdc442849d17710e8e3ba97d5175d0dcebe68395054e5244274856927a64e9c418870506e6091c5d887170eea4da21b9c56908da130434688f709221232153c395054e1524c18877525ce5f5416c88850ace2ec43c18bac854f15243ba92e72faa0b642b38baf0f222f02132c3d32c2508e695992e10dbe099210cd43f07120cdc0ac838b06ca54d415e865313b609ec37a864b06e608649e495450da21b4c3998239038908660ac86f5054e269431586c908521cec1928218854f0f7c115845906060a9a1b9c389066e1bd4a1f95351926351c31143559a3e0574b7383de86472bac1cf8ada852b1d9432582950e020e1a14ac3230e2e066c32487650e960c543819535033e06bc019867708221004ad38599093612b414a94e086471d9438b9535062a0c7c0d5819f035e00cc33b84110a0e1ccc1ef430b858e193a05dc08d01be02ec1ce943280830b1c020430180520942156c6dd0c650a7e042807d0aae106212fc5090296241a126c1b51e79048e25c80390be20c7c001825d024600f2125c46d307508d6939893f01b248f411a886b061508d69e797c12799076634b93150e625b520e6c29f0c8210cc8f640ef81de073482380ef039a076475e41e192da0c8c4a741df8ce6097a0e3c3cb0e9a275a09cc333027106665d583a11519065e314824b0bb105de3f78c18829b605c1b2838b0712194c15e833713b504ce840904303a63ca2097d16507d64632091c7070db10486564839d0aed041e2bb8391177d01be608806f1805008e0f0802281d70adca0740dd84160562058c5cb06064f2439f40a78e760ed439b40a38bda49ca01bc3951525007639887330e4e006c01b877704123b243b085930e9608240a080052e26066400e870109de02cc1aa80a3046a093433b865e803b1d2c283801d27ea1044b938047072a2eec5e18bc90b7a2eca023cc1717ce303c5ff88f7184500de00d82030e4e1ccc3ba80370b2e011c2a181410a0e065c0cc89dc808f1dd401b84ed0b2d00de00d82092e26006c2c88775040e08241b887270e661cc401b8123008e029c1fe8d1106620d2c13995e51169029e261869318c205dc65280a6808f1c9c09184c30d261dd41b987330e62302c2eb804702ee029e01883fd0039011e18c84530bc900de00d84c30d261dd4103820903e20dc41b987330cb602c449083010c2a109c0a0809880370dcc393873300361ddc2ce859b1b36130c02393cf01ba00dc07583d7007e322c4fd84b5029a10941ae81b1020e1b0c0538cbe81d70ff463840dd895a4a8a023c01b0eee16742cd84c30e4e1ccc4e583fb007e011c61d84ad254630e4058cd6b014f338c2d38d6c808f16742618d9b0b36011c61c865908bd011e1b984c3006e0fec05389fa806f08b49888081015a0ffc2f2401b86e60cec39987310eea1d9408f80b101e608b49888c3b115a03740da81ab287e03ac20384cf188e113400d83ab18be04bc14780471d2a00dc73f4047808e048401b81d31e8504866fd84051e65006e26784070d4e04840998eb503aa006a099c1df03b23f2a090c407099e1a9c090852a81d706aca1f89fa81631d9405885cd01621d843b287750e4e1ccc39889fb01d600141d540eb8e020dcc08f874b06e203ac05381412e2d03ae19d840b197e048c0d78cb90c96282c1aa84fb0aa2094c2df85d5038e001422581330f662184303860f0bbe0a3c1d18605121902c639887330e4e0dcc08f874b1a2230fc156834b14160ccc63887610eca1dd41b8833b287600149ca80eb0cd2192c33b85bf08264dd41ae801d016206ecbed8bc7089e136424d84de889f041c227831f0bbe2912227c4fb0aa20534099844f0f66218430344df8eca584c9ca80eb0806318425e852705f22f1c55d8ac515aa137c55446698bb232fc1cc81bb0a862e642908c96855b192415685d90b324a8c1cc943a898713542614651a2ba0fbc86441cba8f22ef20e2c93f2796136a0dfc7ab037e07140e541bf9bfe06fc704464f81d24d32323c33700651906227845117d118f60fe923c8c5f3574821428d851a0a1c889462590fa4efc02b43278d860c9a2ebc6b70d8632922ddd775254515162a286250a122a242768a8114f611b42eb8a870b7629f42b584c130624f4c2a4883110ca488c4fc972b0b261a34bba971e8b7715143128775273d15165408545150e2a2c2b68a8908f629fc2dd8a7d26062a1497b929f14f516ee54492b714f51516545856d0a8a2a2223dca8b151215cc540847b150e15162a28a7a88f715cc3868a89171a1b64273940314fa1c1438388290d26157c5328741049e1884201841314f61bdc23d868b0d06)) (q (ReplayFast.packedGroup 6 0xd74091844104bd04a6094854480c701a40318fff20423fcc7f4898d203217842a2855f1aea2b4456185c50b863712031c4d100c63d0c7ba8f7b1ece378c7c98f9b0bc20b1c0478445157215140a3864e80c706f4085834f02ca1f7c3d687b30f8a1e74031915f222e394cc3c906a80c721840de85150326018c1489167224a178430641939ba62bfc0c9808f1cb10a4663280e903f6395a12fd6c1193d048e023825f020611841ae81890e66060c6c2801900b61da468d97410245097e0238733076a27ba0c1d4f1008d0516b2e939f0ed1011e0a28553036a1cd43998189008e4c4436b805b2c7e58341ba8005272a060c16a8b09141e0ec412f41838e5a53d411d923e828b1ccc02d81450e2e36fa0a2c733059e0624023931100061cd402d814528a603ccb06803f1cb63c2c0028bd9238d05160c480472622016c0a2960d05f505160c49608808f1ccc023873513dd011e39687330e6a2ce4023822b0289011e02d8733008e1cb40c181a309de31c4b84812283071ccc39a86d70202156411040478e66016c98a8001048e23cc023414586ba327a023c03d008d04660a587151096146a04cc10307f5016e399805b142606242a481190c7a61a41168183028a0aa40da873506ba021c230845d08ae0b5c1ea829101320b3c6c382c3007a162468e42c3a29e3ca48218fb723f22d048f991e9050a059420442a980b6046431e98690aa905162a4805b023218f40c4822d030661a450982470aaa50141ae800106d6118497386270289079eb768bc483070e9410f96c730160f3c9918441097217c40b3c56d14dd0466080810300b61cb439a86d7023200f4002823082330d4c638405b8e66016c0c493c90005016e49f81890c7a61a41168553036a327c1e785b32c1204847db9043229e4484162924a80ab059c1c88198803b046400e805507be016c1f080030e6242d492c82852bae425200ec2a900aa060c1ef81bb07c20074001411980aa0f7c02d811903060aa41f08fd31ea20b0c0dd81e711810aa61ef805500b60aa4161c3e100061cc439990b508a20b0a154c05b0306046402a83df07c2000c7e98f5121661ccc2be82c283cf1374b4081e68307046402d805507be060c033803d07c20aa470890872c120b2c2a283b3074e0ec456c8a9b2e4205c2154c3e11c223f4c843909505960d7c2a24283807a08662a2839316f105c61538a4c8233046408e805b00aa0f847088003007a0f7c0be872702e205640ae81bd03fe080c1418ebd266a086415482f7075e0ea45bc42a98596347484392792f91086675e82fb07ca123c1c982f682e30f7c08c8c9f02fa066c29e411980b601541f08cd91c22000c01e83df208e0de43938119210e0b2c54d943f07162b941b2814d14ea0aa45308ad119da151208cc0670375016e1f1805580aa0fbc02a800300b60f7c111811922c205c410c8ec909b1086602a800307be016c08c91610d8e459c3518223007a05c41128e3701ce327ca9a819b192606ec17c91070a0a244c1b7865082e300f416f41198006169c399916280b7016c02a800307be1ccc8b185a32a42050400e81ba80b70fbc02ac3df19c6016c70a90a9006a0b24074803d21aa1c9c398873321a6433c14789130232086402a8fd715ca1424558817102823d5202ac33b01d20b2401a805b02d60154327878d21161f6c43d405580b60cec1a680551ea9086686a873121a60a3c39990cf0e4e03a4164805b19be338c01e8913193e29d456395351926422c1a2833d068e3d540c184011fae2b944918d8f03365c2410c9386880300d40b588e71562144437643fb820203d436a43a38cba5daa153c2a71496001416fc03b14310aee33384c6854f5bac50282a7073a2862153c2411476281451f81412e6648845178a1129ea077c4888a4884d328d41d089fc8393072432241458aca2eca094c3af0766298a072c6892a1d028e0478c1e807b00f40728144807b039401e80a3054e0e7c1d0970914ee29cc5368a691a2a04a2131c1530375039601e80a30eee0a9c1d080e516920ad4b84854504c617c418f8ac93002000c94f85fa81cb0a9c01e80a3065e1d341d0818f033600144918600814709a401e82a70742028c2a283a5075e0ecca298a6281470a9c13480a32d8e0a9c01e8b49031e0cbc3a683a10a8a03940bb8aad140e092c42f89230fa217f455f40e5854e0cbc3a683a10e1e52844ff82232c92248c55a40a3854e09a4197803d0742028c15482bb057a1514c0c841f12222b2416f8b8f117622e494087f907462a8c52a8aa71542098407286d8874722dc97088b90ff222ec94083a1253e2b0c52d93a904c2039637080e485bf05dc5698aad14c62b8455f8cf3150509a615381452e1200f41cf83a114ee29b468a8d0714d105161d1803d84d2063c1538717007a1a44973877511e60f3c0a2856705b20e7c1d08a6d0abe50845344269854e1c5c01e86910eea23cc1e78145257a0e7c1d0826907f60b7c11d838c87f724442a289f7149e29c41118a3684d30a9c38b803d0d224b9c3ba88f3079e05141d292bd0ace0b641cf83a12c7e0ce44888269071a0ca47438da50bfe1afc2a28a4f14e2000c1f5930884d3087c1d0864b0abe5fbcbbd88a8828b014c0d58da50c965c3a01ec03d054e1c5c1d08269065e31c41fd8545000a221c13a83531576) (q (ReplayFast.packedGroup 6 0x1c5c6df804b005a0104000876d0d3a4c543a581510e76013c572804da77646ca025c0410e2e1db434e86531b7e012c262806d1609012e016804100021c5c3b6869d0ca651242b38dbf262a012c026806d873e49cc56e404da802198c50b8891111e4a4c11c87c680972c6c5828b1108de50042f140418e2e1db434e8dbf11e64c5458c8b03161e17aca138872805b1c5c6df802d0096123c02094490b261db434e88f30ea201340368171176a17e426280b728da3c7c0a280a680db23cc38b8dbf0eda1a74a248593005a0104025804d0cf2159c331806d04d2288c23784c5047220c46ce85ba809b0134513404b809601b602094490b261c5c3b6869d1b7e01362fc946d0221012ea2485930ea20e540b84049807a05c2020d4490b261d2c271402da892164c38b876d0d3a194c6df88f30aa60c7c11a8ccb070d009e02481ab008200a47ce802721aa00b419d818f007a28348118223147e05c43f18bf8809306ac0208029004e43541f691911aee27ec4358c3918f101060a0802c804f00b40a081bd004e06ac86a83ed23220a84016833b1f3a06c472d8041010201248118ce90f5a1e8c0258f0b040e180c00c8afa8097528c6544049a1aa080c8e285a5237611843014041804e06ac86a83ed23220a8402090230406257c8e2810515dd01060d590d50362396c0738f9d02da06f41f69191005a0cec013810b19d21eb43d987a30f3a0104785808d017632a4b1e80a9059e1304b598049237500b602581a70059012e01390d507da464415093e90059010610380f70442180a016cc9f00533e740139535005200b48c883ed068243540d48027007a5a64b598a74805b009c0149535007a0a8412885d114ea5acc07e809480530c1ca0e945317aa4c8c0294027805a000c0148e5b01d200d40138c3721aa011c8e081871aee48f445680f523764ebc78580e30f361e5c3cc87a30082012c2418343009a148c2cf8f9d20460454b21404d9aee0a3c14091c7227a17bca688513162d012e9d7800301d200d4a58830d0a46167c61c824c808346ec0138c3721aa011c8e085a1238900b600180291cb60b240138c3721aa011c8e08187037a08ac01691c5008207cc0f6902320ea14340b58c3126623112020cf0b01be0bdc244848b05aa46ec8d984551b0900b60de8e5b006a011c8e08187000607c40fd81f720ea4ebc7858c8d20460bdc0b5830d05aa193c21e8d84805330dc0db90d4804f03848c84007809600a4003807b00824f34a8a80c113ae13940168027083e1d2c17a803f1ae1010601480070096139401480070096129403d82f5008209b2025c02900f6082c02582e7009a0fbca90404d8052012c173807b041607cc86883e12165012e003807b041607cc0ff80291ab224dc025825f302e6084139404b800e01ec10581f3009a46c4c12874f00d900a6003807b0052012c0f9946c809700a4025807b214202ac10582df227502ae02590a1000e00a497480db2256009c025807b279a034a014c04b00f600a4105913b03e60f8c8504029800e01ec0148041858e5d32014c04b005244ec696800721420f9c1f49133229e44ac15082e301ee0c9a014c04b00f60ba4895804121420374025804121420ba4055912a800f012c1488007005241640e180d1038e44ec174912b04f602ae0258d2d00f60fc4055913284f7012c01480412141071e1bc803d1301070e025802900f6070c16590a08387012c01481c722760a4482c8007038609ec12f83a9048e233213dc1c311aa091c12f41c780f6082c00383d2805301ec0e382f50051071e0e38247038e031c068807b04f60a5ca12842712bd09ee0e380d100f607cc003825f231a0fb486841c7800e01340e391b104f6584c01f427b809a01eca8a946f0586466a0e3c07b038e5454a378161005a09cea0f826c838f12a424f9407038e00b4a0f9539008209b20e3c4a9093e501c03d941b279a0564041827905ce09b2003c29100f6001c06880cf056e071c17a9817071e0cdcbb68033085650220e3c007056e1a8406780d1052201ec025804d2282127c0e39817071e0cdc210976c838f001c02582e922560104850807b009603760e380d387e244ca020c53300f5001e03d82d7005214cc0034029841601040698029004e11cc13d829902c1010603f807d04e600b406e400780f60b5c105958d0e9a0a44025804d228238cc24f82f900fe01f407b912b13ae012c82c807b000e44cc0ac802d022a3ddc17d804122010beea0e825085f3012c8a290a100f6082c026914101a6009ca6a85a722910b5e03d804b05960b5c89d90a105bf0fa41f3912b0a4a44ca16bc29105ae01eca1f859485af03dcb7a42cb81ea07cc06982c7804e506a161c3e721c50aa601380d2852301ec4ca829110ea26fc6194291852201ec50682a9095e026c08e81ff2a6a108496742a980f607fc4ca804b009a450428e84eb18990a4603d81ff132a012c026849f0f1e450417382f50a3a09b212fc91d04be254c1e1896884bf24741e383bb1309043e087979883ab13fc1fa419383265c2458541939822064c5ac832f17221c3c34582cf0dfe22ec940819b100a2af4c0c8ce7122230320c9c39d1579060e26584c517ad051e367845b2cc5048e34984d517f60f62081d08103aa410a02dcc072329011e02d80470206118400c81830e66) (ReplayFast.packedGroup 6 0x836ba38028840f59040144203860600a20ffc8e3005107eeb31802883e70b6401441f1995e00a20f6d2e70051078eb00802883c34da401441d98e8200a20e9c8f30051071e488802880eb01d401441c38c4200a20d9c617005106b618d8028834f1dd4014416d8d9600a20acc6c9005105463638028829b1b1401441458d8600a209fc6c1005104e635e8028823f1aec014411d8d6e00a208ac6b500510446357802882171a5401441058d2600a207ec691005103de33a802881df18b401440e98c5600a2073c6a323f5037e366802881bb135c01440d789aa00a2069c6d30051017636b802880930ffc9dc8414801f00f40074045b016014c11581e0801f298400780451a422c8a022cb11008a2c2c02488b725664eb457c40498ae66004575404581ae1c6c223400f800200f403840018002003c18f4033866a191a000c001001f0f3401940018002034c02480290006003c002800100661d9406e805d0eca0194240878f0089037638b83150e9a4f440b08159279a188c4238b63124606b4ad3888b1b26173c19a82ed083900061e781bd0001036e0b093d11a4500ce0199729066e036ca9a85392a6a00cc06d802b2e520cdc4e892d900520a540d78c9b017a5b7406e4033806600a401e8a61073a001457140db806626b4a1f803d14c2035e1ce8ae281a700f49c340018e2e00042e68c70800301240699709048e13640d080330e2e1d340148af5033635a4191838b07120004b8386ad06aa0d62069d709004224fc0d1802b048e00cc38b874d00522bd406b819b1ad219841c58afd15ca2f34b9881d9043e2c042d7807710ca4e1c57b93d3173d02e691e801c80670b3c18f8029061e00ca036c27f0e0500ce06f81bd00da02e401480d301be036c019806d0eca003c02e40e38e122d8202ec1bd2c7e1c5c0d581b5036e0ce41bd880504a2038c8038f852256390402e910a81c715bc2ba870918090366803906103a63bc2036c0d300661d9406f81bd059e00a4036806509021e3c007804480db037c0de82cf27a201b4ac689e1037501b606f81bd27a2034c01987650e2e1d34014800f1a32333c18a9351110e275ca048623066a2804445841c8067037c0de80e301b2243407792cf27a24d249e7819f023a0b3c38b953500da00cc31195a70822550a06cc0e301be06f416787170e9a03642f4819f033a4efc9ea869d2b8212b425580812a6a00cc00b80b30822151c1c2870281b3039cb0980d900fa047a073c15f02c201f415440e381be06f416780e301ea202a071c0df037a02e40d5840681bf00f43a88171079e091cb90802901be131407140df81be038e559839d16a1037e01480df127e4f2c27091611a7e0ebc5cb80e70a89037e06f868101c603a42a282ab043503a61d78d3922a20da453a80e785560aea071cb970c322d8206fc5670ad624dc5cb8ac716c2345c60a40dd9b3a22d206dc0050051034e167820d0051030637a82be81771a4c5fd402383c6008a05bc6f5047502ae01e8766814f13c409c4095837a0d3a046c08509e9001e0038c8280db54d4b52814d085e067429c406193de4d6c4918d2306965512014c03d0051013e1b38549257100e61978922805308c403081ab00c21d3401480390702248a01ccba3009e292c1d88223007228c48684061805201b438f806116d20cbc117406d809e2d245b48061873a2b52027c0291746066c0de80390a12013c2c98c270eee0ecc387980111721fe403096c707965adc5b486f528ca0d3c0a98f9c80c300a4027859300e1013e0148ba30072013c3bb83cf2e362c7c18f938719d5013e0148ba300722a9461383b3238a0f2c0384039982e00e42b58bfe807300e4bce8c268073305c0d9856f149500a65d182310052292c01c8c2715aa5c841ce8b6880731d440388231056e00a452583cb181e305c2bf87510e2a1ddc1d98757238a22e42cb87f9162a096c4bc980b16d100a66078029009e2f3a014c1bd0052309c607814b00720f3403681bd0762088c030406daeda4b3c97f40619fae514c5b483690c26402a01cc029184e1c5c60781bd02962c7c01c8c2304c2088c0308029184e1d2c0de8d1880732c7c1e28029184e00e40de8c0f029601b43b2874b011a0c7c9c38ffe811b14c4bb687d280db303c0a58029184e1c5c0de85750e96346418f9387200d00e60de8029184e01b44e8803880c30c7c9c38fd31fde58fc13c402980c202341e48751037a02540a08b4907b61ddc0144095981e2f3c1be8c16811b303c5b48bd10b1a1fe45764061981e305c1be8bcf056e02345b4970f031e088c030408d8e2a2f443fc88b927c501862c694f324621f3431c806080db303c5258bcf272a013e2c08c1680931d44024404b919204fc2c140418e1a2e42016c2870615008638b8dbf11e610dc010802d0e2e36fc479825c8043008438b9315005a1db434e836b0002152402580411b7e23cc026804f083646cc2f58b94809f2e241d7942e809b5d64a12873880974c54479802d0042000402087171b7e0c7c0018309159d008602587170e7601040168dbf11e64c543a58d6515ca013418f800305a20082025c041005a1c5c3b6869d1b7e23cc98a95b1087610e4a6880310e7e5b3c86582d48083012c38b8dbf005a010400094490ace4c5439b85ff009e121c52f404f898a178c31a8d988097)))) (q (q (ReplayFast.packedGroup 6 0x29c083839516ea2c949878b70820f00140604103978a2ed424784c5061e099ca15863710721e1c16d40a7814e030601081ed04821662010c03d0042029e0008218804307b40d381d30a8a00f45cb80a70042071c04e814f05ca5fbc1ce80531661029e0f6858f03a6069c5c88b83172e2e8401081a503be0f34575409d836607fc24d805c80430084123939f00762a841ca8b9102922af2010c02107261512027c2d101d2097a010c4e7048e00ec0c893010ace00841d2832d100e1fdc421945d009e33d204dc4c50cfe20d440e93f6812b0e74563408f82ea05ac2b84063813659bc04e82788047008c031403f80ae06d45ab803f238a28e48e090230a1a02547ce403f87fa015c0db81b516ae2d34bf2803f203e41c48de8f991cae1f7c09a87b323621e749448453186206cc18d818522c900fe1fe80572fca2d340db81b516ae2b0451c8105037a0874114822b019a080c01f906f203a35b47cb8e55011e0594086809506ee145408391af014e09140609288807f06f462f803f1f8237ec7999021011e533c56584510f5a579c3e28569032900fe0de850d012a3d0c2d081131f2a00fc24f8f92802b005401d403f82d656ec221850f109900560128057002a03d40819591045a2d34042803f02b2070c0d98111023e0ff407a96d700b20b842da974d2fca045694495eb096100fe07a822d0302021491e9591007653acb8396d71472140c0e8831b022a046c01f41d181ea48f4ac894eb2fc90456a7596d71472407c01d8c75063604d48d8401581ea040cac89377045a48f45a6808502a204fc08a94eb16aa0b8c32f96d72cbe0bc451c8c57007e120c662913b236200548e141038076040c83a902303ae4712081c10303ba07420f2c3990585076e38086f309da4e120e8cb3b20e9073ea228056831704fc171413788ce00ea096d37704f5046e1c786530cba03ac15b84230961008e0e880231d2a073c7eb402583b6009205cc03b1472166c031c0631811027e6c789228137027c24c966e8087026c02197db00a60e0412c879f047e005a034d2f50235018e6298b7c801702e403480ff001600ec03483cb01ba018c06b96e3020a078c096804714260cfc13f97e4825b018c005803b00d203740cd8215019a04141e596e303c6549c24f81ff284a3334054803b0336081410a40a98a0a04dc1b64069860e327a00cc0dd01ae062c00c8d85041a5df2005c307037a018c45685db037a018c98083db059e01d44568105050e127ca4281e50a42078ca93823d0e361cb423381af1472134407685f31b8e002c6ad8b470491002e505806900061f9418b87f30fe21ec43cc80a9001604b46638fb4847b06f4031930107ae52140828075050e078c1ed84992a4e333406781e5093e0c5439b84ff002d018e39980630e9a196c3a5852907ae524c1ea8971169a115406f83072efa0a5c92882dd10fe10b4138852c80c7018c05cc005051d01b666680b280c71c9c39881a7022a037c09f806d00c60f54a49865f0746125414b85f51a8a1612031c06d01ae0c1c09f8115034e1c9c39987310cba018c1eb83d505de5ea42798cd7156d018e03180b900af015c10b803a81730c1c03681a70e4e2abc11e406d81ba037c39382a304da01b41bf838500c6085c05c42a38e4e045409f81a70cbe11cc23880330b09018e1838c9f01ba035c0c38d85115a037cba0808904fa1cc466b83070b66069c399819b043a09b424f853f03360ddc10382a3025206d403142a3824217ca11ec23d0b0909460e1827e83cb04e417941d1804607440f28e8e835315bc60c415d835209442f94097890e0c44001815d012e039c9a4803b279200f41ce802716620b94174880926221daa04bcc9f01ce4f243a68097114600ec151873f0aa6057c98887fe854700ec07382a302021ffc9ad815e812f00ec0738fa1064a333c04b87fe82bb039c9e48c9f079617040cd96b701ce4d6c7d0832502ba025c109429ba5621d62121c2430a89091600281a707fa182201dc03d0075023604680f7048a02242ec829b01a500e63a6803882e30f6c17584c88077287401d8a19063e22dc95989fb054e05c45a48a3f031e28bc9b39346863f05c41d9936710d10c6e1fc95e90e790c665c1836916950c365b08369172d00a6bc18028861734840144045808a00a2000c6a3000101c63518070821f043c0144123824600a20a3c1470051026604c80288327064c0144307898600a2181c611005102c6058802885f7110401442f98a3e00a207fc0ff005109061208028815f02bc01442cd859a00a2176c5190051014e029802885cf172c01442e38b7200a2170c3bd00510b7e4a7802885b31574014408d811a00a216bc2e10051093e127802885ab128401442d1897e00a2165cda7005100260048028858f4b940144131826200a2161d80500510afe25b8028817702ec0144011802200a2056c0ad0051095e12b80288577366c01442a992da00a214ccd8900510a5668180288523208401440bf817e00a2122c24500510a3e3518c94850f1ae40144281989200a213fcb2d005109ee5ae802884f32d0c014427386c200a2136ca95005109a659b802884bf0c64014425d965600a2126ca9f0051025e351809684770d6c0144239869200a211ad7ed005108c650f8028845f258c01442219af200a210dc8c30051) (q (ReplayFast.packedGroup 6 0x66cc0b8725062a1d340bf809703aa085a04bc21f00b60004b8981d30a92015409080012e125c4c2d688652566024457493d3275a064a02dc055012e1cccbdb805b00020c2c1d280918002024204bc05b00020c2cb8483a5008a0154048c18502ea00f45c0819280ef015400083a103264eb45b0405fa75a2b1a02dc0210e9a000402d81a70e4a056c2cd805f031201a6a7893112c1a02fa02fc74d00be0e042c2405f8b36017c01d405b807600843a6800100b6014c03480d700ee166cb30849b0e2e07cc4e881ff285201340618ccd0ffe01ae0cf80b300d501de010800100d207b451c80d700b6156ca14807700164ef2034c0010042041404881ed0176156c1ed804f00d10246000805b00a600ec2cd87172852024429081b10ab6156440782e70fea24fc1f58b2e8123166c02d850109ee06ea02dc03b074a000401081050a921d340c4804729e206d414a941d00b6159c2cd963f262203ccb0687170ab2096404e82cb082e4e1419480e102d6151408c803d1579016e000802100870264ac8402180020014010855b05f2016c0218091262203cca78960d00ba09ec0d9872929a2029418a84ff100a005a048c0050042000417c805b008650a409b404380021d340ce838301222294b2585ab276a1ac417a812d00ba08d403f81c70e5253440214091870600040f694290ab2156c01d81ab00a601dc24083db02160bfcb04847880ef000412f83da80d3097c02e405b80020be40f68005285200ec00a805b0356008a02dc0052852000417c81ed002a008401d964b0391009602b93b50171008600082f90e9a00140ad803b0042016cb0681ab0049016e0d38ac100ae01a405c40218002069c56082f90e9a00140ad87250076008402d87031092017e2ee85012e2d016e0d383fc80431ccc3928001034e0ff4b0694f10ab64c4401d874d0e06212404880d8800b15243a680012e120c2c0cd800f05f22b0400280210e4a1ccc0a2811d02fe5edc2f3821f0b5a218c90197ff02e9008600080052e121564b7382f903361d3402f86f50e520e34325865303f50016000830b0ab201dc560800105f230cc03b8021158200040da822b0e4a1d340bf872f05f2066cb8481bd06ee136c1408055036e13fc1c5805b27860fac002409180aa06dc27f83eb00b50086560800105f200849de407984063e8203bc0012e121ccc39a8045038a017202fc3210f6a342c98e402180020974114822b09b60b9a002d06122ae3bc47c2900702d20242001c19b071100060028003007a29d4001803d0a8a008401d80012a5222e43fc8bd1157a5b1412d817907721d445a6832b11721fe43a88b0706c60a94568400380ee0c440bc8021007600041dc8751169a000c073805f02be025c18e859b0bb501de18881790e9a008401d800107721d4403b8b4d0006017c04b8c6f063a01e42ed40778622000433e802100760ee403b829b0bfe1c6c0bc80010ea22d34001873f159a039c63893c880ef008401d857b0003001464f800102e901c617b8f2880430084b8481788043008401e81ef00ed0086167803d00e200f40008020813706543f64077801e123a028d07b21de39ac0518fac8043079c02880210ad215ac2b7810d17dd00860288021177a0014990402180aa11b4332807701562bac9d6869f10b61c5c01081c107a22e2c249809b174102ae02a807709d2139c33284cb275a216c92b88350b0200ec0e0839305ee05bc00280aa80ef015433284cb2e324eb2028c12b2972060c02880550cca06a403b803b07a602dc1d881031ace1d241598b1080ef01dc028812b030652e438f874b0b26066427c91f3233a1cc400284ed16ae211c14493cb02ae10d20ccc12b00aa0664028812b061e01540d494b9030619943a494951a7d06a6235846d17e506664c0897d178a10fc15740b7972e02dc5c5412b80a207041324051ae3600ec02a8051056600141c88b60816f2de41e08aea80ef086402a80772e36164c0e094b9000a132c1b48b3d061a2b8c5a882010ad6367a03bc03b0446015426583690cca0fac05b84e9178a1a042b78076816f00ec02a82b3000a2d8202ac03d19c200f402a8beb000202dc1208aa0816f00f402a8beb016e000467040b7807a01545f58be1016e00ec0108581033207b40f981d3034e2f8c1cb8b4b00a604ac07f927d035102de01e805517d602dc1858198816f00f402a8beb048e00f402a8beb034e00f45eb805517d614243a58b830e2e596c57c87fd17ca07fc0e381b3016e1c0c39b84ef2bf506a60d582a92e1d011607f8044834b0ee401d4195876e003a0c8c19b302e5c4c0d18bf50715015601e8aab00aa0e4c0cc405597060154c00856d17c1015645e87cf11764a040ca832f0e9a2e0c3a8805515f25b1c01d8b490446063ca7989231541015602a8b830e1e339c0c8861a832b09ac5a5419184b6064202ac751032a01540cc970900e106565ee8b83007654a445f881107e6001418c4191838e2f9202ac377000a01520c2c03d01c702540714175807a2db41ce8ad882d723e416482c51c4502be39d80af0e79053e07e81a70e2e4e320a4c26907320474046413592420f54301405fac7e017a08dc0f70829041e083803a822700ec9b381a8821b070401d4107acee008a060c3b907622e92053c03b2d5e06bc0da85dc804300ec01080c10002) (ReplayFast.packedGroup 6 0x80c028805d036a35f2002c00d000208a41158203003e5c24991873f0aa6001200fc013001a07e40fa8001045208ac1018051036e06d40de83d52f56097c0e3843d0b6e2b0401180550ab2141c93a804b00d21334260904323d2007c7948a1b1f6d01a681a85791f51012e7d791491cda3c8481d91eb23ea0a140b283dc8047000412f97af08b6187c99b400d8026012c0d5803b0046190c0998013009606d40d581b70046005432188a514260032025c0130c86012a011c00100ea008c0bd8cce8047008c1ec85532851008e01185530046000403480658b6e0192034cb9b000201d4667406585224d5a011c01300ca00ec232800707ae008c358801480cb004c2c5844900ca5454033c73f2a824ef2032c01329e2162c025405b8dea09ca028cb87008e2b32027c0130ac1013600983da809719ac01d404980260f5a01ac71b0aa64d440f08b630732083c62e401980021ccc49f805d00325eba017c1b92b4d00b61ae82030e7100ae04d81a4804308bc0e18c932fcd004e000824103a600040f6802b005a00841078211041200bc02a8001034e091c38b85590ab605040a781bd03e6004c01a880f04c500d625e8034802700040d387170ab200dc2ad81410a920cec0f685670b52219495980490096553402e87350025012e00081a70e2e098a024c163101e01447d69039275a2fe201bc04d10f236e40ff403585ce017403f87350bed00be00081a725720d9c38b87370bfe0a440f68021048e0c2c016856703e60e9402a802f006a00dc024804b275a2ae41cd8c0c8097012c1c98ad080972174458885b05622974a0882ad191e2252024c03d163500de1d2800103da159c01680210616069c12382910e2e1cdc2ff92b906ce00bc01a8055006e012452c839b1615012647b839314ad00de66e8282806b01542478a97147a4c244e186eb103621c2017c001034e1c5c02a87370bfe0a440f68567005e2ebc54b8bb908d613042f14021805a00ac01083d2805b00ac00081ed0e2e069c07e83d10b3200b416a873700fa013a016c001034e07b42cc871701fa00b2017c0372dd900b62ad855904be013c02e83070e7100ae00081a70056274464f402b800200ac0d382470e2e0f4c0038003075500ae00081ed05f2327a012c0010366071c10d82970e71008600081a7079a001c001832f2fde06ac95c82fb07190076003832f0356603a008cad906122c8a003c03b0002007417c81ed00420f6c01293f503fe00ac003852103621772003c001003a0be400181ed004201241ed802527ea07fc01582b700761d3400385dd033e5b7401680ff04f200440e2873e805b00040f683db007600042ee83810e9a0f6416b8d1108fd00ae06d853d005e4dec042811b03e1001e0008003003a0be40f6858b0042009428293f5000e00ec45288af141600ac0408087087a4ed406a8b49037e01940458301006a00b4111908e80570004010801d05f207b42c58221114a00946e780ad0a0a1054015803101aa01fc03e825300960e0491f8c32809700040108003003a0be40f6858b044222943a680251b9e02b42828415006200ac06a807f04a657ac45780ed07b64fd400382b700762d24032893f015e0a3402583d90e4607341118232804b0084000801d05f207b4001858b00920f6c167803b03b2179428393d1035e029c0dc88a505ea2014a0981bf01da019416482570dea00d40a9818b004a1cc461940258abe01ec6a48b4700d50086000801d00060be40f6806927ea07fc01d80210046015c01280eb25ea189403f82c72a6a09da010c03b115e0082024c1ed07f90076001801d0092166c02d806700d30ff4036850680cf016c001801d0092166c000806700d201b69e881af00ad01a6034806d022e014a034c1cf033e01a2036c1050cba0b640f24069aa6a073c1c3819d0dea02f44d782c280cf000c00e804907f9016e001801d0092166c000805b07b603240d680be80b7000c00e80490b36000402d97b707b6019ca7580732e0e01a4944824d05d212ca034c507035e504a033c1050366070c0749501040604c408a813d019e0bd4036850680b7000c00e80490b3628e4a8a807b0002041401d83db059e0adc02d873100e601a40a081af27d204f403393cb0ac609f4046864d01e2019408a8adf1a9217cc2af806b8fca023c2e340698e6201cc3a6800107b6000c035806880e70f6c0008171038e0bd405f406b8e4e4f2c2f284fd09a501a6082813105d202b4126811503b6141a02dc001020a000c0298295052202c49e58115027a01ca024c001020a07b438b81a703a607cc4e882ed0e6e014c1489527284a24fc9e58313199a012403582750a0d0076001874d0002035c06e801d03da1c5c0d381d303e62744176849707ee1cdc1489527284a004466682bd06fe145a00ec0010076000c2cd801d00b6037c0b6873f2a2a002c011405b803a28e42cd805b00d2002c6194069800204143a683db1a32057c0b082b705fe1c64041812480b7166c01d80b900434b3c31d401d9472166c00080030e9a062c171828702721cfca8a800b0ba5000e000802100b6074c001855b0ab250a42cd801500d202e400e825f020d0076290801c80d3000403440038002016c010874d0336025c00186f502fe1bd42ad855900f2334410980c70f6a0b9a03cc22b008e01e204bc02100b6))) (q (ReplayFast.packedGroup 6 0x507402440458022010401d83b92c7e028401b8463076a112409d941d0092009c8e284a313410106000822b0452080a01bc001000a005c028829f0456080a016c4171566039402a4023804600a601e8010804b01e428340238002008c39880ef038605042fb402380021c8c39881b301d2070c397815902a2044408f85ff030a15b4a80803d26c2008c341870b25ee22ec45e886f25024c1c3e7889d1156105c12d8025193e33341ce825b007a1d54000874d2e1207c45d3803b0746090c111852100aa57ac1b480b32fca3162012ca7516ca19b4014802507262cf2014c02b15c64824982846908de02d425a8b50804b00042b69709056e00a401d80a3166202d411181e90286052c9518b58804700f45b3803d0045007600e802a80470e74568401dae1200ea008c025006e000400e81d9045e009402780412e12066c025801129ea0aac0e3802d19ce33b43f5802325260ad4c0580ff287e01bc94486530cba043a020c0010e9a00740e1822f01ee01046b189232b520cbc9fd4041815600c600381ab00e1007602080ab004a0e4c018832f2f6e0dc4bdc96a303360072020c0ab004a1c6c2768c71006f0e4c018401780d20012009c70f0081002600481fd0026011402a83a5002d005600b8054801301e401b8013036a06ac000822b0452080c00497e5008e156429d80611ba20d44305835705260054085974105fa136c0694009800208a41158203002600dc02281b500ae018c16e840f08b601640048c9f036a06ac032824480130004004800480cb08a4218828b043a032c00a406389fe0004114822b040606d40308daf06e2591a030c013193d015e1cc928908a60fe466195e9049e0c0a022c1b5000208ac11482030aa6569c4238b63040e5f9c14e8cc2806f07dc0da8001045608a403c80370b22080c4f785532b4e011462e403780aa004c01b8017807a005a01bc013007a006200bc07303962e040f34013836a06acb8480132e26068c01b801f002e07dc02b809100a9015e1c486f50aa64a8c1fc95a6802f5c2400981ab07121bd44028016802706d41d281fd03ea004c002805500f2045c5ab8090802707e40fa81fd0356000400982bf2cfa197411c4037800208a4115820303565c2410f971307120e2c3258653006e159c02b859100065c1cb7180d300aa12f4049870880af00dc0fb81ab07121c0437a8001045208ac10181b505f227bc2a992a32b4e01166be8148806f06ac1c486f5100a5c2400bc74d036a08a400b8d1f08ea14cc2a58d22802f06ac1c486f5034208dc11588052e12087423b83ad0006005a00fc02b0109006699a80830061005603f805716ae06d400a803f0456011c29d801f193e3744097401380262d5c00180010a92035c16e821f00aa12f41d2806b04de16c443288632406006400fc07b0726023200cd2b3171e026c9e993ad006d004e00080dd002e002c0094017800208a41018b57043a00fc068807f2e261484043838903225c1c12a93c9012e17ca009c00101ae004c16e8229001a01e406e82032fca1cfc18d9707027e049c00b80d103f200fc1c4807e802f041413f84bb032e02f2009c00d2e2e0852006c501036a015c0058001035e085407c800d0e7e04f4101400d835e085400080df027e05445aa8013186600040a88b55042a0034031401381f2127c06b8c55019a02a409e896b01110036000815129d65b5c10a80d100f900160008075001a001400b83d9002601940aa801f008a097c00c81b300c10116002801707b2004c0068001014e01140e2935a803f1c6c99b4013802601f400680012e120114002801707b20714033401380fa001400b80a7002e00141ec8001003e312c39f814d02162e6c0a3808f2791004600980108123004c0484077802601da00ac013002902ae0098174814f004c09a40a38026030201fc013007d02860098112813b004c0c9406f802601ba04dc01302ed025e0098120811f004c2f2408d80262efa045c01309a5021e0098128810b004cb6940838026153203fc013124101f60098ac080f7004c564407980260ff2039c0131a3901c60098b4880db004ca09406b80260f52034c0130b2d016e009859a80a3004c2ce404f80262e92025c013164500de0098c108063004c5e9402d80263092012c01315b1008e0098b6c803f001400b83d900020064074954d01de0034bad801f0026179464f401f818a000408581e3059e0f64aab803104a6371c0de85f300e10066000810b03c6001400b83d9001a2b3439f820d052207140a0943b06e235f4aab80c5006251c200bc013000a00042a98ac10ab6156400b8719038e00940168037035a028200bc0130aa6000c560800d06d6013c64f80130ab60ff42ac800104be006408584ff0a0201d400f82031802195c062833106660bfc1d182b9002d007e000810b00ba08347d08b6b307e08c417f40198002042c03a87350e5a006402e820d0e060dc44788654800b06d4000800d045208ac1018023008e33040d58005003e0b7c1c58c9e8047004c0d5800500020034114822b0406007c16f838b05ce06d40de8d8300b61cfc15093c9247e248419d82d50462042c182871b0a660dca00fc001001a08a4115820300a206d4af78d7c800b000400682290456080c0da8005041a007c02380791982611464f401f8002001400682290456) (q (ReplayFast.packedGroup 5 0x1c0068028800f00f40008007193e0014001871b0046004c2c884ed1ac605041838b6300b230fc1174013800a000c64f80230032012405080130e36358c61a801b1ae1004e0028003193e008c37d83330aa6358c04f801b16ad001e00c80292672327c0018553011e100c02a931f0006142401486892f1a130445d88bd242620ac41a8785044e0894b29847d01ca4d7c906867330ce110c428854e800701540018029007a304c00980190eae22dc95980070726015402f8abc800f2f145c08bbc800700143a6800302820cbc1224003800200f4001809d0052003460980130eae22dc9598007073a01da008c25b04c2071c5b34007958e2e0402a4003802200a40068003007a304c01d805b000e0134b1f97ef28de407c01f803117ee54d40ae4011ae120014003963f056e000c011803102e65c1cc22400d87720072005c0010b222d5c0ab85c908561d344918033066a0af40668473059a09e4b3e4005807a0012004c59118723652002c0010022009c2a4802b00120f640028123002a041400f8603001a0094005820b04fe09440f1850b0e7d002e00080dd00161cfc0c68202801b0b4c0d7800c802b00042a4871b03c2054c5b140118002009c2a48011002e1c6c015801f002a13b49ad800902a6071401a81088023015401580150b22004400f80451702038a015c001006e041403a80270a92010438d823b005613b46a6815303d63172020c00100b600dc01385490082001c04c923d0356332c0364041802200ec05092ee8057000403a871b1a4e2d5a013c027006e028401d801500220ee4111802b008243d4023804302ce2d82023c001020a020406e810101ea03ec8f780ad07fe4e2c02a4043a47a08b48d1818106823eca020c55300b500ae00091f7008643e2013c0270056005400880410ada038a020c55323ed009e0008027002a0102015c015004e00ac2c880458002010604e8c9e8057000400a80170e364d6c4f781532a8a05f414c401f80325c2400f402780aa00440138b81002a0612013c011002a00acb848c9e802b00040138053008a0054020871b00961cec1b38011008e4ce403a82830282248c387980105320ca4a7d88b88097154c00a40478b22154c0008123083203741ec401580020114013805300290116000802700a60062020c001004e014c008803b0772088c02490d4804f009c0048041030e062439f4041800253bc988805c806f01440024027806e0044020803b01420ee40228047238a016c0008027077e14dc29982ca804f009c01d89a1095a03d4b06923d1b01011e01b8047000208b4988809901ea0b2c02d85350a5e022a023c13b030e) (ReplayFast.packedGroup 3 0x1e8009012a003c0058001001a00a4318885d007600140118003000e1d3438d84ed0aa6358c18a89231b1e150462e93cb00aa0cd402882bb0856126c25384ad0496008401983ff031e00bc0524009801e002c01d800d000a008c00180070e9a1c6c0148b3114ea2d84b5588bf102213b42a98d63062a248c6c7854106ce0154028800907e611b433982c116cd003e00380390005002e0008003000e1c6c01484472e12003c0058b3114ea1c3c008861a801700140148003000e0034b84800f0d161c6c1ce8ac70a8a15b43188369065620dc5e581430016154c01692a2801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37361 : (runProg 6 (evenMask 217) (s37361,get4 s37361 0) p37361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h78 h86 h91 h96 h106 h110 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,Z7230,(R u1 Z4 1)⟩,⟨Z743,(R Z4915 u86 86),Z743,Z743⟩,⟨Z1706,Z5749,Z1706,Z1706⟩,⟨Z2667,Z6762,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z170 68),Z3801,(R Z7396 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1950 u46 46),Z6112,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2810 53),Z6893,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4158 u86 86) u109 109),Z7498,(R u68 Z377 68)⟩,⟨Z1179,Z5263,Z1179,Z1179⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6350,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z2944 121),Z7001,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4415 u126 126),Z7680,(R u68 Z583 68)⟩,⟨Z1485,(R (R Z5449 u91 91) u102 102),Z1485,Z1485⟩,⟨Z2414,Z6618,Z2414,Z2414⟩,⟨Z3331,Z7112,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7263,(R u65 Z25 65)⟩,⟨(R u32 Z766 32),Z4970,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1789,(R Z5862 u126 126),Z1789,Z1789⟩,⟨(R u124 Z2703 124),(R Z6792 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,Z7420,(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),(R (R Z5129 u86 86) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2011,Z6176,Z2011,Z2011⟩,⟨(R u117 Z2848 117),Z6915,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R Z7565 u64 64),(R u65 Z428 65)⟩,⟨(R Z1231 u86 86),Z5309,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z7028,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z637,Z4518,(R Z7722 u64 64),Z637⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5501 u91 91) u126 126),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u48 Z2459 48),Z6662,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,Z7290,(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R Z5035 u109 109),Z864,Z864⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6826,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z307,(R Z3915 u91 91),Z7439,Z307⟩,⟨(R u30 Z1078 30),(R (R Z5166 u86 86) u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u48 Z2032 48),Z6236,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2899,Z6937,Z2899,Z2899⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4272,Z7615,(R u106 (R u78 Z485 78) 106)⟩,⟨(R u30 Z1300 30),(R Z5352 u102 102),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2238,Z6470,Z2238,Z2238⟩,⟨Z3105,Z7056,Z3105,Z3105⟩⟩,⟨⟨Z707,Z4608,(R Z7790 u64 64),Z707⟩,⟨Z1567,(R Z5560 u109 109),Z1567,Z1567⟩,⟨Z2572,(R Z6712 u64 64),Z2572,Z2572⟩,⟨Z3428,Z7179,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,Z7340,(R u4 Z153 4)⟩,⟨Z935,(R (R Z5071 u86 86) u126 126),Z935,Z935⟩,⟨(R u68 Z1862 68),Z6046,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z6864,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4104,(R Z7467 u64 64),(R u4 Z339 4)⟩,⟨Z1157,Z5204,Z1157,Z1157⟩,⟨(R Z2081 u112 112),Z6314,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2918 57),Z6968,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4352 u91 91),Z7654,(R Z545 u91 91)⟩,⟨Z1363,(R (R Z5395 u109 109) u126 126),Z1363,Z1363⟩,⟨(R Z2319 u46 46),(R Z6530 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3245,(R Z7081 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z723,Z4695,Z7824,Z723⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨Z3501,Z7199,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7237 u64 64),(R u1 Z11 1)⟩,⟨Z747,(R Z4922 u91 91),Z747,Z747⟩,⟨(R Z1734 u42 42),Z5802,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2689,Z6776,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z174 68),Z3808,Z7400,(R u68 Z174 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6899,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R Z4170 u86 86),Z7506,Z387⟩,⟨(R u32 Z1184 32),Z5281,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7007,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4472 u102 102),(R Z7687 u64 64),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),(R Z5460 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,(R Z6628 u64 64),Z2418,Z2418⟩,⟨Z3341,(R Z7117 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7270,(R u65 Z29 65)⟩,⟨(R u78 Z785 78),(R Z4977 u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1799,Z5895,Z1799,Z1799⟩,⟨(R u124 Z2707 124),Z6801,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3874,Z7425,(R Z249 u14 14)⟩,⟨Z1023,(R (R Z5134 u86 86) u102 102),Z1023,Z1023⟩,⟨Z2016,Z6186,Z2016,Z2016⟩,⟨(R Z2880 u64 64),Z6921,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,Z4220,Z7573,Z440⟩,⟨Z1235,(R Z5318 u91 91),Z1235,Z1235⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨(R u124 Z3086 124),(R Z7035 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4532,(R Z7732 u64 64),(R u78 Z680 78)⟩,⟨(R u32 Z1555 32),(R Z5528 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6670 u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3386,Z7160,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,Z7296,(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R Z5049 u126 126),Z888,Z888⟩,⟨(R u4 Z1833 4),Z6006,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6831,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,Z3971,Z7453,Z317⟩,⟨(R u30 Z1090 30),(R (R Z5171 u86 86) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2042,Z6274,Z2042,Z2042⟩,⟨Z2903,Z6941,Z2903,Z2903⟩⟩,⟨⟨Z505,Z4300,Z7624,Z505⟩,⟨Z1316,(R Z5359 u102 102),Z1316,Z1316⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7066,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z711,(R Z4626 u109 109),(R Z7802 u64 64),Z711⟩,⟨Z1572,Z5573,Z1572,Z1572⟩,⟨Z2581,Z6719,Z2581,Z2581⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,Z7351,(R u4 Z157 4)⟩,⟨Z942,(R (R Z5076 u86 86) u102 102),Z942,Z942⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6872,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4116 u126 126),Z7474,(R u4 Z346 4)⟩,⟨Z1163,(R (R Z5214 u91 91) u109 109),Z1163,Z1163⟩,⟨(R u57 Z2100 57),Z6322,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z6974,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4367 u91 91),(R Z7659 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1395 32),(R Z5413 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2402 48),Z6578,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3257,Z7087,Z3257,Z3257⟩⟩,⟨⟨Z730,Z4708,(R Z7831 u64 64),Z730⟩,⟨(R u32 Z1614 32),(R Z5704 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2646,Z6742,Z2646,Z2646⟩,⟨Z3536,Z7206,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7245,(R u1 Z15 1)⟩,⟨Z751,(R Z4935 u126 126),Z751,Z751⟩,⟨(R u106 Z1746 106),(R Z5816 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,Z6781,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z186 1),Z3828,Z7409,(R u1 Z186 1)⟩,⟨(R u4 Z990 4),(R Z5106 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,Z6146,Z2001,Z2001⟩,⟨(R u117 Z2834 117),Z6905,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4182 u86 86) u126 126),Z7516,(R u1 Z396 1)⟩,⟨(R u32 Z1197 32),(R (R Z5290 u109 109) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2199,(R Z6398 u64 64),Z2199,Z2199⟩,⟨(R u57 Z3013 57),(R Z7015 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z615,(R Z4494 u102 102),(R Z7704 u64 64),Z615⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5479 u91 91) u126 126),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2445,Z6642,Z2445,Z2445⟩,⟨Z3355,(R Z7127 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3682,(R Z7277 u64 64),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5003,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z6806,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3878,Z7429,(R u78 Z256 78)⟩,⟨(R u53 Z1038 53),(R Z5144 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6210,Z2024,Z2024⟩,⟨Z2891,Z6927,Z2891,Z2891⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4240,Z7582,(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),(R (R Z5325 u91 91) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R Z6446 u64 64),Z2228,Z2228⟩,⟨(R u124 Z3096 124),Z7042,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4540,Z7779,(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1559 32),Z5536,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6682,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3415,Z7165,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7304,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z911 u86 86),(R (R Z5058 u86 86) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z6020,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z6838 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z327,Z4060,Z7458,Z327⟩,⟨Z1134,(R (R Z5185 u86 86) u126 126),Z1134,Z1134⟩,⟨(R u48 Z2050 48),Z6296,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2907,Z6947,Z2907,Z2907⟩⟩,⟨⟨Z517,Z4312,Z7634,Z517⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5371 u126 126),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u106 Z2270 106),(R Z6492 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,Z7070,Z3211,Z3211⟩⟩,⟨⟨Z715,(R (R Z4642 u109 109) u126 126),Z7809,Z715⟩,⟨Z1599,Z5583,Z1599,Z1599⟩,⟨Z2599,Z6725,Z2599,Z2599⟩,⟨Z3467,Z7189,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,Z7367,(R u68 Z162 68)⟩,⟨Z956,(R Z5083 u86 86),Z956,Z956⟩,⟨(R u117 Z1909 117),Z6078,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R Z6877 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4126 u86 86),Z7480,(R u4 Z353 4)⟩,⟨Z1167,(R Z5233 u126 126),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6330,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),Z6979,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4379,Z7667,(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R Z5420 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 Z2406 48),Z6592,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3261,Z7095,Z3261,Z3261⟩⟩,⟨⟨Z735,(R Z4730 u126 126),Z7840,Z735⟩,⟨(R u32 Z1623 32),Z5724,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,(R Z6747 u64 64),Z2658,Z2658⟩,⟨Z3546,Z7216,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7258,(R u65 Z20 65)⟩,⟨Z755,(R Z4950 u126 126),Z755,Z755⟩,⟨Z1770,(R (R Z5837 u109 109) u126 126),Z1770,Z1770⟩,⟨Z2698,Z6787,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z208 65),Z3835,Z7414,(R u65 Z208 65)⟩,⟨(R u68 Z1006 68),(R Z5111 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2007,Z6160,Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6910,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4187 u86 86),(R Z7538 u64 64),(R u65 Z421 65)⟩,⟨Z1215,Z5303,Z1215,Z1215⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4506 u102 102) u126 126),Z7712,(R u78 Z627 78)⟩,⟨(R u30 Z1507 30),(R (R Z5487 u91 91) u109 109),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6652 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3373,Z7142,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3688,(R Z7282 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z849 65),(R Z5021 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z6821,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,Z3883,Z7435,Z302⟩,⟨(R u117 Z1065 117),(R Z5160 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,Z6224,Z2028,Z2028⟩,⟨Z2895,Z6932,Z2895,Z2895⟩⟩,⟨⟨(R u106 Z476 106),Z4252,Z7599,(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),Z5334,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,Z6457,Z2234,Z2234⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7050,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4592 u109 109),Z7785,(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1563 32),(R Z5551 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6704,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z7172 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,Z7329,(R u4 Z145 4)⟩,⟨(R Z916 u86 86),(R Z5064 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),Z6030,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6854,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z332,Z4080,Z7462,Z332⟩,⟨Z1151,(R (R Z5192 u86 86) u126 126),Z1151,Z1151⟩,⟨(R (R Z2077 u102 102) u112 112),Z6304,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2911,Z6957,Z2911,Z2911⟩⟩,⟨⟨(R Z540 u91 91),(R Z4328 u91 91),Z7641,(R Z540 u91 91)⟩,⟨Z1346,(R Z5388 u126 126),Z1346,Z1346⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6522,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R Z3235 u64 64),Z7076,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z719,Z4676,Z7818,Z719⟩,⟨(R Z1603 u96 96),(R Z5662 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2608 u122 122),(R Z6730 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3493,Z7194,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,Z7386,(R u68 Z166 68)⟩,⟨(R Z968 u91 91),(R (R Z5088 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,Z6094,Z1937,Z1937⟩,⟨Z2806,Z6886,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4143 u86 86) u102 102),(R Z7487 u64 64),(R u68 Z367 68)⟩,⟨Z1175,(R (R Z5256 u102 102) u126 126),Z1175,Z1175⟩,⟨(R u106 Z2164 106),Z6342,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4404,Z7675,(R u68 Z574 68)⟩,⟨(R u30 Z1450 30),(R (R Z5429 u91 91) u126 126),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u48 Z2410 48),Z6602,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨Z739,(R (R Z4906 u86 86) u91 91),(R Z7852 u64 64),Z739⟩,⟨(R u65 Z1689 65),(R Z5741 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6753,Z2662,Z2662⟩,⟨Z3575,Z7224,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7232,(R u1 Z8 1)⟩,⟨Z744,(R Z4917 u86 86),Z744,Z744⟩,⟨Z1712,(R Z5752 u126 126),Z1712,Z1712⟩,⟨Z2678,(R Z6763 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R Z7397 u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R (R Z5096 u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6895,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4160 u86 86) u109 109),Z7499,(R u68 Z378 68)⟩,⟨Z1180,Z5264,Z1180,Z1180⟩,⟨(R u106 Z2177 106),Z6354,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7003,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4416 u126 126),(R Z7681 u64 64),(R u68 Z586 68)⟩,⟨Z1487,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1487,Z1487⟩,⟨Z2415,Z6620,Z2415,Z2415⟩,⟨Z3335,Z7113,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7264 u64 64),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4971 u109 109),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1790,(R Z5864 u126 126),Z1790,Z1790⟩,⟨Z2704,Z6795,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z219 65),Z3866,Z7421,(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5130 u86 86) u102 102) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,Z6178,Z2012,Z2012⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),Z4199,Z7567,(R u65 Z430 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5312 u126 126),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2220,Z6424,Z2220,Z2220⟩,⟨(R u124 Z3083 124),Z7029,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z639,Z4520,(R Z7726 u64 64),Z639⟩,⟨(R u30 Z1518 30),(R (R Z5504 u91 91) u126 126),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u48 Z2461 48),Z6664,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R Z7291 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z5042,Z882,Z882⟩,⟨(R u4 Z1827 4),Z5994,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6827,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z310,Z3931,Z7441,Z310⟩,⟨(R u30 Z1084 30),(R (R Z5167 u86 86) u109 109),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2033,Z6262,Z2033,Z2033⟩,⟨Z2900,Z6938,Z2900,Z2900⟩⟩,⟨⟨Z493,(R Z4284 u109 109),(R Z7617 u64 64),Z493⟩,⟨Z1302,(R Z5354 u102 102),Z1302,Z1302⟩,⟨Z2239,Z6472,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7059,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z708,(R Z4614 u126 126),Z7794,Z708⟩,⟨Z1568,(R Z5562 u109 109),Z1568,Z1568⟩,⟨Z2573,Z6714,Z2573,Z2573⟩,⟨Z3430,Z7181,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3758,Z7341,(R u4 Z154 4)⟩,⟨Z938,(R Z5072 u86 86),Z938,Z938⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z6868 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4107,Z7471,(R u4 Z340 4)⟩,⟨Z1158,(R Z5206 u126 126),Z1158,Z1158⟩,⟨(R (R Z2082 u102 102) u112 112),Z6316,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2920 57),(R Z6970 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4355 u91 91),Z7655,Z546⟩,⟨Z1364,(R Z5396 u109 109),Z1364,Z1364⟩,⟨(R Z2320 u46 46),(R Z6532 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,Z7083,Z3246,Z3246⟩⟩,⟨⟨Z724,Z4696,Z7825,Z724⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5696 u102 102) u126 126),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2634,Z6739,Z2634,Z2634⟩,⟨Z3503,Z7200,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7239,(R u1 Z12 1)⟩,⟨Z748,(R Z4925 u102 102),Z748,Z748⟩,⟨(R Z1736 u42 42),(R Z5805 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2690 u60 60),(R Z6778 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z175,Z3823,Z7402,Z175⟩,⟨(R u4 Z986 4),(R (R Z5101 u86 86) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,Z6138,Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z6900 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4171 u86 86),Z7509,(R u1 Z389 1)⟩,⟨Z1186,(R Z5283 u126 126),Z1186,Z1186⟩,⟨Z2194,Z6382,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7008 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4484 u102 102) u109 109),Z7699,(R u68 Z592 68)⟩,⟨(R Z1497 u94 94),(R (R Z5462 u91 91) u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2419,Z6630,Z2419,Z2419⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7271 u64 64),(R u65 Z30 65)⟩,⟨(R u78 Z786 78),Z4978,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1802,Z5954,Z1802,Z1802⟩,⟨(R u124 Z2709 124),Z6803,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3875,Z7426,(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2018,Z6190,Z2018,Z2018⟩,⟨(R Z2881 u64 64),Z6923,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4232,Z7575,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5319 u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6438,Z2224,Z2224⟩,⟨(R u124 Z3087 124),(R Z7036 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4536,(R Z7775 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1556 32),(R (R Z5530 u102 102) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 (R Z2476 u46 46) 48),(R Z6672 u64 64),(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,⟨Z3390,Z7161,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3724,Z7298,(R u4 (R u1 Z91 1) 4)⟩,⟨Z894,(R Z5052 u126 126),Z894,Z894⟩,⟨(R u4 Z1834 4),Z6008,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6833,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z321,(R Z4052 u86 86),Z7454,Z321⟩,⟨(R u30 Z1093 30),(R (R Z5181 u86 86) u126 126),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u48 Z2044 48),Z6284,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2904,Z6943,Z2904,Z2904⟩⟩,⟨⟨Z512,(R Z4306 u126 126),Z7625,Z512⟩,⟨Z1317,(R (R Z5361 u102 102) u126 126),Z1317,Z1317⟩,⟨(R u48 Z2247 48),(R Z6489 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z712,(R Z4628 u109 109),Z7803,Z712⟩,⟨Z1593,(R Z5575 u126 126),Z1593,Z1593⟩,⟨Z2582,Z6720,Z2582,Z2582⟩,⟨Z3446,Z7186,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,Z7363,(R u4 Z158 4)⟩,⟨Z944,(R Z5077 u86 86),Z944,Z944⟩,⟨(R u53 Z1874 53),Z6066,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4118,Z7476,(R u4 Z347 4)⟩,⟨Z1164,(R (R Z5220 u91 91) u126 126),Z1164,Z1164⟩,⟨(R u57 Z2102 57),Z6324,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6975,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4368 u91 91),Z7661,(R u4 Z555 4)⟩,⟨Z1396,Z5414,Z1396,Z1396⟩,⟨(R u48 Z2403 48),Z6580,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3258,Z7089,Z3258,Z3258⟩⟩,⟨⟨Z732,(R Z4714 u126 126),Z7834,Z732⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5707 u102 102) u126 126),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2647,Z6743,Z2647,Z2647⟩,⟨Z3539,Z7212,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7246,(R u1 Z16 1)⟩,⟨Z752,Z4936,Z752,Z752⟩,⟨(R u106 Z1752 106),(R (R Z5826 u109 109) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2694 124),Z6782,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3829,(R Z7410 u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),(R (R Z5107 u86 86) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,Z6148,Z2003,Z2003⟩,⟨(R u117 Z2835 117),Z6906,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4183 u86 86) u126 126),Z7519,(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),(R Z5291 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2204,(R Z6400 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z7016,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4496 u102 102),Z7706,(R Z620 u14 14)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5483 u91 91) u109 109),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2446,Z6644,Z2446,Z2446⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7278,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z5004 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z5966,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z6815,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z3880,Z7431,(R (R Z277 u86 86) u102 102)⟩,⟨(R u53 Z1039 53),(R (R Z5146 u86 86) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2025,Z6212,Z2025,Z2025⟩,⟨Z2892,Z6929,Z2892,Z2892⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4248 u126 126),Z7585,(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),(R Z5328 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6448 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3097 124),Z7044,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4548 u126 126),(R Z7781 u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1560 32),Z5538,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7166 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,Z7305,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z913 u86 86),(R Z5059 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z6022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6849,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z328,(R Z4064 u91 91),Z7459,Z328⟩,⟨Z1135,(R Z5186 u86 86),Z1135,Z1135⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨Z2908,Z6948,Z2908,Z2908⟩⟩,⟨⟨Z518,(R Z4315 u91 91),Z7635,Z518⟩,⟨(R Z1338 u122 122),(R Z5382 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6502,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3232 u64 64),Z7071,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z716,(R (R Z4644 u109 109) u126 126),Z7810,Z716⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5586 u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,Z6726,Z2602,Z2602⟩,⟨Z3488,Z7190,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,Z7368,(R u68 Z163 68)⟩,⟨(R Z964 u91 91),(R Z5084 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),Z6080,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R Z6882 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4134 u86 86),Z7481,(R u68 Z361 68)⟩,⟨Z1169,Z5234,Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6332,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6980,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4380,Z7670,(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),(R Z5422 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u48 Z2407 48),Z6594,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3263,Z7096,Z3263,Z3263⟩⟩,⟨⟨Z736,(R Z4732 u126 126),(R Z7841 u64 64),Z736⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5730 u109 109) u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2659,Z6748,Z2659,Z2659⟩,⟨Z3547,Z7218,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7259,(R u65 Z21 65)⟩,⟨Z756,(R Z4952 u91 91),Z756,Z756⟩,⟨Z1782,(R Z5855 u126 126),Z1782,Z1782⟩,⟨Z2699,Z6788,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z212 65),Z3837,Z7415,(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),(R (R Z5113 u86 86) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2008,Z6162,Z2008,Z2008⟩,⟨(R u117 Z2845 117),Z6911,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4188 u86 86),Z7547,(R u65 Z422 65)⟩,⟨Z1218,(R Z5305 u126 126),Z1218,Z1218⟩,⟨Z2214,Z6408,Z2214,Z2214⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7022,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4508 u102 102) u126 126),Z7715,(R u78 Z628 78)⟩,⟨(R u30 Z1509 30),(R Z5494 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6654,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,Z7284,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),(R Z5027 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6822,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z3884,Z7436,Z303⟩,⟨(R u117 Z1067 117),(R Z5161 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,Z6226,Z2029,Z2029⟩,⟨Z2896,Z6933,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z478 78),(R Z4256 u91 91),Z7602,(R u78 Z478 78)⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨Z2235,Z6462,Z2235,Z2235⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7051,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4600,(R Z7786 u64 64),(R (R u78 Z699 78) u94 94)⟩,⟨Z1564,Z5555,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z7173,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,Z7334,(R u4 Z147 4)⟩,⟨Z917,(R (R Z5065 u86 86) u109 109),Z917,Z917⟩,⟨(R u68 Z1857 68),Z6034,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z6855 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z333,Z4088,Z7463,Z333⟩,⟨Z1153,(R Z5193 u91 91),Z1153,Z1153⟩,⟨(R (R Z2078 u102 102) u112 112),Z6306,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2914 57),(R Z6958 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,(R Z4336 u91 91),(R Z7642 u64 64),Z541⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6524,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3237,Z7077,Z3237,Z3237⟩⟩,⟨⟨Z720,Z4679,Z7820,Z720⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5676 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2610 u122 122),Z6733,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3495,Z7195,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3795,(R Z7387 u64 64),(R u68 Z167 68)⟩,⟨(R Z969 u91 91),(R (R (R Z5090 u86 86) u91 91) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),(R Z6098 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),Z6889,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4144 u86 86) u102 102),(R Z7488 u64 64),(R u68 Z371 68)⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨(R u106 Z2166 106),Z6344,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),Z6989,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4407,Z7676,(R u68 Z577 68)⟩,⟨(R u30 Z1452 30),(R Z5430 u91 91),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u48 Z2411 48),Z6606,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,Z7109,Z3321,Z3321⟩⟩,⟨⟨Z740,(R Z4907 u86 86),Z740,Z740⟩,⟨(R u65 Z1692 65),Z5743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6755,Z2663,Z2663⟩,⟨Z3577,(R Z7226 u64 64),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z7233,(R u1 Z9 1)⟩,⟨Z745,(R (R Z4919 u86 86) u126 126),Z745,Z745⟩,⟨Z1715,(R (R Z5794 u109 109) u126 126),Z1715,Z1715⟩,⟨Z2679,Z6764,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z172 68),Z3805,Z7398,(R u68 Z172 68)⟩,⟨(R u4 Z980 4),(R (R Z5097 u86 86) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,Z6118,Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6896,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4167 u86 86),Z7501,(R u68 Z379 68)⟩,⟨Z1181,(R Z5266 u126 126),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6358,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 Z2951 57),Z7004,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4419,Z7685,(R u68 Z587 68)⟩,⟨Z1490,(R (R Z5453 u91 91) u102 102),Z1490,Z1490⟩,⟨Z2416,Z6622,Z2416,Z2416⟩,⟨Z3337,Z7115,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7266,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4973,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1796,(R Z5868 u126 126),Z1796,Z1796⟩,⟨Z2705,Z6797,Z2705,Z2705⟩⟩,⟨⟨Z225,Z3868,(R Z7422 u64 64),Z225⟩,⟨(R u68 Z1016 68),(R (R Z5132 u86 86) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,Z6182,Z2013,Z2013⟩,⟨Z2866,Z6917,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z431 65),Z4200,Z7569,(R u65 Z431 65)⟩,⟨(R Z1233 u96 96),(R Z5313 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2221,Z6426,Z2221,Z2221⟩,⟨(R u124 Z3084 124),(R Z7030 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4521 u109 109),Z7730,(R Z651 u109 109)⟩,⟨Z1553,(R (R Z5508 u91 91) u126 126),Z1553,Z1553⟩,⟨(R u48 Z2463 48),Z6666,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3384,(R Z7157 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7294,Z88⟩,⟨Z885,(R Z5045 u126 126),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z6828 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z315,Z3958,Z7442,Z315⟩,⟨(R u30 Z1087 30),(R (R Z5168 u86 86) u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u48 Z2038 48),Z6270,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2901,Z6939,Z2901,Z2901⟩⟩,⟨⟨Z499,Z4292,Z7620,Z499⟩,⟨(R u30 Z1305 30),(R (R Z5355 u102 102) u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2240,Z6482,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z709,(R Z4616 u126 126),(R Z7795 u64 64),Z709⟩,⟨Z1570,(R (R Z5564 u109 109) u126 126),Z1570,Z1570⟩,⟨Z2575,Z6716,Z2575,Z2575⟩,⟨Z3441,Z7182,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3759,(R Z7342 u64 64),(R u4 Z155 4)⟩,⟨Z940,(R (R Z5073 u86 86) u91 91),Z940,Z940⟩,⟨(R u68 Z1864 68),Z6052,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z6869,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4108,Z7472,(R u4 Z341 4)⟩,⟨Z1160,(R Z5208 u91 91),Z1160,Z1160⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6971,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4356 u91 91),Z7657,(R u4 Z548 4)⟩,⟨Z1366,(R Z5406 u126 126),Z1366,Z1366⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨Z3247,Z7084,Z3247,Z3247⟩⟩,⟨⟨Z725,(R Z4702 u126 126),(R Z7826 u64 64),Z725⟩,⟨(R u32 Z1611 32),(R (R Z5700 u102 102) u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z6740,Z2635,Z2635⟩,⟨Z3505,(R Z7201 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7240,(R u1 Z13 1)⟩,⟨Z749,Z4926,Z749,Z749⟩,⟨(R Z1738 u42 42),(R Z5809 u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2691 u60 60),Z6779,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,Z7405,(R u1 Z176 1)⟩,⟨(R u4 Z987 4),(R (R Z5103 u86 86) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,Z6140,Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6901,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4175 u86 86),Z7510,(R u1 Z392 1)⟩,⟨(R u32 Z1187 32),(R Z5287 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2196,Z6392,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z7010,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R Z4491 u102 102),Z7702,Z595⟩,⟨(R Z1498 u94 94),(R (R Z5473 u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2420,Z6632,Z2420,Z2420⟩,⟨Z3352,Z7122,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7273,(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4991 u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1803,Z5958,Z1803,Z1803⟩,⟨(R u124 Z2710 124),Z6804,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z251,Z3876,Z7427,Z251⟩,⟨(R u53 Z1032 53),(R (R Z5137 u86 86) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2021,Z6202,Z2021,Z2021⟩,⟨(R Z2883 u64 64),Z6925,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4236,Z7576,(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1248 57),(R Z5322 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z6440,Z2225,Z2225⟩,⟨(R u124 Z3088 124),Z7038,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4538,Z7776,(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),Z5533,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6678,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3412,(R Z7162 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,Z7300,(R u4 (R u1 Z92 1) 4)⟩,⟨Z899,(R Z5056 u126 126),Z899,Z899⟩,⟨(R u4 Z1836 4),Z6010,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6836,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z322,Z4055,Z7455,Z322⟩,⟨(R u30 Z1096 30),(R Z5182 u86 86),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u48 Z2045 48),(R Z6292 u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2905,Z6944,Z2905,Z2905⟩⟩,⟨⟨Z514,(R Z4308 u126 126),(R Z7626 u64 64),Z514⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨(R u48 Z2249 48),(R Z6490 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7068,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z713,(R Z4632 u109 109),Z7806,Z713⟩,⟨Z1594,(R Z5579 u126 126),Z1594,Z1594⟩,⟨Z2585,Z6722,Z2585,Z2585⟩,⟨Z3462,(R Z7187 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,Z7364,(R u68 Z160 68)⟩,⟨Z947,(R (R Z5080 u86 86) u109 109),Z947,Z947⟩,⟨(R u53 Z1879 53),Z6070,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z6875,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4120,Z7477,(R u4 Z351 4)⟩,⟨Z1165,(R Z5221 u91 91),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6326,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4374 u102 102),Z7662,(R u4 Z557 4)⟩,⟨(R u32 Z1399 32),(R Z5417 u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u48 Z2404 48),Z6584,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3259,Z7093,Z3259,Z3259⟩⟩,⟨⟨Z733,(R Z4716 u126 126),Z7835,Z733⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5717 u109 109),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2648,Z6745,Z2648,Z2648⟩,⟨Z3540,Z7213,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7247 u64 64),(R u1 Z17 1)⟩,⟨Z753,Z4938,Z753,Z753⟩,⟨(R Z1761 u102 102),(R (R Z5830 u109 109) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2696,Z6784,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z206 65),Z3830,Z7411,(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),(R Z5109 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2004,Z6150,Z2004,Z2004⟩,⟨(R u117 Z2836 117),Z6908,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4184 u86 86) u126 126),Z7520,(R u65 Z415 65)⟩,⟨(R u32 Z1202 32),Z5298,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z7017,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4499 u102 102),Z7709,(R Z621 u14 14)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5484 u91 91) u109 109),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2447,Z6646,Z2447,Z2447⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,Z7280,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),(R Z5010 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6818,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3881,Z7432,Z281⟩,⟨(R u117 Z1062 117),(R (R Z5157 u86 86) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,Z6214,Z2026,Z2026⟩,⟨Z2893,Z6930,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z472 78),Z4250,Z7586,(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),Z5329,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6450,Z2232,Z2232⟩,⟨(R u124 Z3098 124),Z7047,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4549,Z7782,(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1561 32),(R Z5540 u126 126),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6688 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7170,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7306 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R (R Z5061 u86 86) u102 102),Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6026 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6851,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z329,Z4067,(R Z7460 u64 64),Z329⟩,⟨Z1137,(R (R Z5188 u86 86) u126 126),Z1137,Z1137⟩,⟨Z2062,Z6300,Z2062,Z2062⟩,⟨Z2909,Z6953,Z2909,Z2909⟩⟩,⟨⟨Z526,(R Z4316 u91 91),Z7637,Z526⟩,⟨(R (R Z1339 u94 94) u122 122),Z5384,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u124 Z2276 124),Z6510,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3233 u64 64),Z7073,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z717,(R Z4648 u109 109),(R Z7811 u64 64),Z717⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5659 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2605,Z6728,Z2605,Z2605⟩,⟨Z3489,Z7191,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R Z7369 u64 64),(R u68 Z164 68)⟩,⟨Z966,(R (R Z5086 u86 86) u126 126),Z966,Z966⟩,⟨(R (R Z1919 u102 102) u109 109),Z6090,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2780 117),(R Z6883 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4136 u86 86),(R Z7482 u64 64),(R u68 Z365 68)⟩,⟨Z1172,(R Z5247 u102 102),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z6981 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4392 u109 109),(R Z7672 u64 64),(R u4 Z564 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5423 u91 91) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2408 48),(R Z6598 u64 64),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u124 Z3295 124),Z7098,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z737,(R Z4904 u86 86),Z7846,Z737⟩,⟨Z1659,(R Z5731 u109 109),Z1659,Z1659⟩,⟨Z2660,Z6749,Z2660,Z2660⟩,⟨Z3550,Z7220,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7260,(R u65 Z22 65)⟩,⟨Z757,(R (R Z4964 u91 91) u126 126),Z757,Z757⟩,⟨Z1787,Z5856,Z1787,Z1787⟩,⟨(R u124 Z2700 124),Z6790,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7416,(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),(R Z5114 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2009,(R Z6168 u64 64),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z6912,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4195 u91 91),(R Z7556 u64 64),(R u65 Z424 65)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5306,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2215,Z6416,Z2215,Z2215⟩,⟨(R u121 Z3036 121),Z7025,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4510 u102 102),Z7720,(R u78 Z631 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5497 u91 91) u126 126),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6656,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3376,(R Z7144 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,Z7285,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),Z5028,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5981,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,Z3885,Z7437,Z304⟩,⟨(R u117 Z1069 117),(R (R Z5163 u86 86) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z6232 u64 64),Z2030,Z2030⟩,⟨Z2897,Z6934,Z2897,Z2897⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4260,(R Z7604 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u30 Z1293 30),(R Z5338 u126 126),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2236,Z6466,Z2236,Z2236⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7052 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z705,Z4604,Z7788,Z705⟩,⟨Z1565,(R Z5557 u126 126),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6708 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,Z7176,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3739,Z7337,(R u4 Z151 4)⟩,⟨Z922,(R Z5067 u86 86),Z922,Z922⟩,⟨(R u68 Z1859 68),Z6038,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z6862 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4092 u109 109),Z7465,Z334⟩,⟨Z1155,Z5197,Z1155,Z1155⟩,⟨(R Z2079 u102 102),Z6308,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2916 57),Z6959,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4340 u91 91) u109 109),Z7652,(R Z543 u91 91)⟩,⟨Z1349,(R Z5391 u109 109),Z1349,Z1349⟩,⟨(R Z2316 u46 46),Z6526,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3243,Z7079,Z3243,Z3243⟩⟩,⟨⟨Z721,Z4690,Z7821,Z721⟩,⟨(R Z1605 u91 91),(R (R Z5678 u102 102) u126 126),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2611 u122 122),Z6734,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3498,Z7196,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3797,Z7389,(R u68 Z168 68)⟩,⟨Z970,(R (R Z5091 u86 86) u91 91),Z970,Z970⟩,⟨(R Z1946 u46 46),(R Z6100 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2808 53),Z6890,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4148 u86 86),Z7495,(R u68 Z372 68)⟩,⟨Z1177,(R Z5260 u109 109),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6346 u64 64),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2942 121),Z6990,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4413 u126 126),(R Z7677 u64 64),(R u68 Z580 68)⟩,⟨Z1473,(R (R Z5443 u91 91) u102 102),Z1473,Z1473⟩,⟨Z2412,Z6608,Z2412,Z2412⟩,⟨Z3323,Z7110,Z3323,Z3323⟩⟩,⟨⟨Z741,(R Z4910 u86 86),Z741,Z741⟩,⟨(R u65 Z1698 65),(R Z5745 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6758,Z2665,Z2665⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,Z7235,(R u1 Z10 1)⟩,⟨Z746,(R Z4920 u86 86),Z746,Z746⟩,⟨Z1724,(R Z5795 u109 109),Z1724,Z1724⟩,⟨(R Z2687 u60 60),Z6767,(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3806,Z7399,(R u68 Z173 68)⟩,⟨(R u4 Z982 4),(R (R Z5098 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6898,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,(R Z4168 u86 86),Z7503,Z384⟩,⟨Z1182,(R Z5277 u109 109),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),Z6370,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2953 57),Z7006,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R Z7686 u64 64),(R u68 Z589 68)⟩,⟨(R Z1495 u94 94),(R (R Z5456 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2417,(R Z6626 u64 64),Z2417,Z2417⟩,⟨Z3339,Z7116,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7269,(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4975,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1797,(R Z5871 u126 126),Z1797,Z1797⟩,⟨(R u124 Z2706 124),Z6798,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z228,Z3873,Z7423,Z228⟩,⟨Z1018,(R (R Z5133 u86 86) u102 102),Z1018,Z1018⟩,⟨Z2014,Z6184,Z2014,Z2014⟩,⟨Z2878,Z6920,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4212,Z7572,Z436⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5316 u91 91),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2222,Z6428,Z2222,Z2222⟩,⟨(R u124 Z3085 124),Z7034,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4524 u109 109),(R Z7731 u64 64),(R u78 Z679 78)⟩,⟨(R u32 Z1554 32),(R Z5521 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2472 48),Z6668,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,Z7295,(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,Z5046,Z887,Z887⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6830,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z316,Z3959,(R Z7443 u64 64),Z316⟩,⟨Z1088,(R (R (R Z5170 u86 86) u109 109) u126 126),Z1088,Z1088⟩,⟨(R u48 Z2039 48),Z6272,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2902,Z6940,Z2902,Z2902⟩⟩,⟨⟨Z503,Z4296,(R Z7622 u64 64),Z503⟩,⟨(R u30 Z1306 30),(R Z5357 u102 102),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2241,Z6484,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7065,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z710,Z4620,(R Z7796 u64 64),Z710⟩,⟨Z1571,(R Z5565 u109 109),Z1571,Z1571⟩,⟨Z2576,Z6718,Z2576,Z2576⟩,⟨Z3443,Z7183,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,Z7347,(R u4 Z156 4)⟩,⟨Z941,(R Z5074 u86 86),Z941,Z941⟩,⟨Z1865,Z6054,Z1865,Z1865⟩,⟨(R u53 Z2757 53),Z6871,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4114 u126 126),(R Z7473 u64 64),(R u4 Z345 4)⟩,⟨Z1161,(R Z5211 u91 91),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6320,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z6973,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4364 u91 91) u126 126),Z7658,(R u4 Z551 4)⟩,⟨Z1394,(R Z5410 u126 126),Z1394,Z1394⟩,⟨Z2401,Z6577,Z2401,Z2401⟩,⟨Z3256,Z7086,Z3256,Z3256⟩⟩,⟨⟨Z728,(R Z4704 u126 126),Z7830,Z728⟩,⟨(R u32 Z1612 32),(R (R Z5703 u102 102) u126 126),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,Z6741,Z2639,Z2639⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7242,(R u1 Z14 1)⟩,⟨Z750,Z4933,Z750,Z750⟩,⟨(R u106 Z1740 106),(R Z5812 u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2692 u60 60),Z6780,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,Z7408,(R u1 Z180 1)⟩,⟨(R u4 Z989 4),(R Z5104 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1999,Z6142,Z1999,Z1999⟩,⟨(R u117 Z2833 117),Z6902,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4176 u86 86),(R Z7511 u64 64),(R u1 Z395 1)⟩,⟨(R u32 Z1191 32),(R Z5288 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z7011,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R Z4492 u102 102),Z7703,Z599⟩,⟨Z1499,(R Z5476 u91 91),Z1499,Z1499⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7275,(R u65 Z32 65)⟩,⟨Z811,(R (R Z5000 u102 102) u126 126),Z811,Z811⟩,⟨Z1805,Z5960,Z1805,Z1805⟩,⟨Z2715,(R Z6805 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z254 u14 14),Z3877,Z7428,(R Z254 u14 14)⟩,⟨(R u53 Z1036 53),(R Z5142 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2022,Z6206,Z2022,Z2022⟩,⟨Z2890,Z6926,Z2890,Z2890⟩⟩,⟨⟨(R Z464 u42 42),Z4239,(R Z7577 u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1268 121),(R Z5323 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6442,Z2226,Z2226⟩,⟨(R u124 Z3095 124),Z7041,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4539,Z7777,(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1558 32),(R Z5534 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6680,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3413,Z7164,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7302,(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,(R Z5057 u86 86),Z905,Z905⟩,⟨(R u4 Z1837 4),Z6018,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z6837,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z323,Z4056,Z7456,Z323⟩,⟨Z1129,(R Z5183 u86 86),Z1129,Z1129⟩,⟨(R u48 Z2047 48),Z6294,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2906,(R Z6945 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z515,Z4310,(R Z7631 u64 64),Z515⟩,⟨(R (R Z1336 u94 94) u122 122),Z5369,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6491 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7069,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z714,(R Z4636 u109 109),(R Z7807 u64 64),Z714⟩,⟨Z1595,(R Z5582 u126 126),Z1595,Z1595⟩,⟨Z2598,Z6724,Z2598,Z2598⟩,⟨Z3465,Z7188,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,Z7365,(R u68 Z161 68)⟩,⟨Z950,(R Z5082 u86 86),Z950,Z950⟩,⟨(R u53 Z1885 53),Z6074,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z6876,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4124 u86 86),(R Z7478 u64 64),(R u4 Z352 4)⟩,⟨Z1166,(R Z5227 u109 109),Z1166,Z1166⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6328,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),Z6977,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4376 u102 102),(R Z7666 u64 64),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),(R (R Z5419 u91 91) u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 Z2405 48),Z6590,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3260,(R Z7094 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z734,Z4719,(R Z7836 u64 64),Z734⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5723 u126 126),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2649,Z6746,Z2649,Z2649⟩,⟨Z3543,Z7215,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7257,(R u1 Z18 1)⟩,⟨Z754,Z4946,Z754,Z754⟩,⟨Z1765,(R (R Z5833 u109 109) u126 126),Z1765,Z1765⟩,⟨(R u124 Z2697 124),Z6785,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3831,Z7412,(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),(R Z5110 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2005,Z6158,Z2005,Z2005⟩,⟨(R u117 Z2843 117),Z6909,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4186 u86 86),Z7532,(R u65 Z418 65)⟩,⟨Z1205,Z5302,Z1205,Z1205⟩,⟨Z2210,Z6404,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7019,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4500 u102 102),Z7710,(R u78 Z626 78)⟩,⟨(R u30 Z1505 30),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6650 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3372,Z7140,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,Z7281,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),Z5011,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z5972,Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6820,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z301,Z3882,(R Z7433 u64 64),Z301⟩,⟨(R u117 Z1064 117),(R Z5159 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,Z6222,Z2027,Z2027⟩,⟨Z2894,(R Z6931 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4251,(R Z7587 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1280 121),(R Z5332 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6452,Z2233,Z2233⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7048,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4552,Z7784,(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1562 32),Z5541,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6702,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,(R Z7171 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,Z7308,(R u4 Z144 4)⟩,⟨(R Z915 u86 86),(R Z5062 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),(R Z6028 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6853,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,(R Z4076 u102 102),Z7461,Z330⟩,⟨Z1146,(R Z5189 u86 86),Z1146,Z1146⟩,⟨Z2066,Z6302,Z2066,Z2066⟩,⟨Z2910,Z6954,Z2910,Z2910⟩⟩,⟨⟨Z532,(R Z4327 u91 91),Z7640,Z532⟩,⟨(R (R Z1340 u94 94) u122 122),Z5386,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u124 Z2278 124),Z6512,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3234 u64 64),Z7074,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z718,Z4674,(R Z7816 u64 64),Z718⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5661 u102 102) u126 126),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2607 u122 122),Z6729,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3491,Z7193,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3792,Z7383,(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R Z5087 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6884,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4142 u86 86) u102 102),Z7486,(R u68 Z366 68)⟩,⟨Z1174,(R Z5254 u102 102),Z1174,Z1174⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6340,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2939 121),Z6984,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4400,Z7673,(R u4 Z566 4)⟩,⟨Z1447,(R Z5427 u91 91),Z1447,Z1447⟩,⟨(R u48 Z2409 48),(R Z6600 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7104,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z738,(R Z4905 u86 86),(R Z7847 u64 64),Z738⟩,⟨(R u1 Z1663 1),Z5738,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6752,Z2661,Z2661⟩,⟨Z3574,Z7221,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7262,(R u65 Z24 65)⟩,⟨Z758,(R Z4965 u91 91),Z758,Z758⟩,⟨Z1788,Z5859,Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z6791,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,Z7418,(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),(R (R Z5127 u86 86) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z6174,Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4196 u91 91),Z7558,(R u65 Z427 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5308 u126 126),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R Z7026 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4512 u102 102),Z7721,(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5498 u91 91),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2452 u112 112),Z6661,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3378,(R Z7151 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R Z7286 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,(R (R Z5034 u109 109) u126 126),Z859,Z859⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6824,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z306,Z3886,Z7438,Z306⟩,⟨(R Z1070 u86 86),(R Z5164 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2031,Z6234,Z2031,Z2031⟩,⟨Z2898,Z6935,Z2898,Z2898⟩⟩,⟨⟨(R u106 Z482 106),(R Z4268 u102 102),Z7613,(R u106 Z482 106)⟩,⟨(R u30 Z1299 30),Z5339,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2237,Z6469,Z2237,Z2237⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7053,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z706,Z4607,Z7789,Z706⟩,⟨Z1566,Z5558,Z1566,Z1566⟩,⟨Z2560,(R Z6710 u64 64),Z2560,Z2560⟩,⟨Z3427,Z7177,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,Z7338,(R u4 Z152 4)⟩,⟨Z928,(R Z5068 u86 86),Z928,Z928⟩,⟨(R u68 Z1860 68),Z6042,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6863,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4100,Z7466,(R u4 Z335 4)⟩,⟨Z1156,(R Z5200 u109 109),Z1156,Z1156⟩,⟨(R (R Z2080 u102 102) u112 112),Z6313,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u57 Z2917 57),Z6964,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4346 u91 91),Z7653,(R Z544 u91 91)⟩,⟨Z1358,(R Z5393 u109 109),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6528,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3244,Z7080,Z3244,Z3244⟩⟩,⟨⟨Z722,Z4692,(R Z7822 u64 64),Z722⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5679 u102 102),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2613,Z6736,Z2613,Z2613⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,Z7390,(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R (R Z5093 u86 86) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),Z6110,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),Z6892,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4154 u86 86),Z7496,(R u68 Z373 68)⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6348 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2943 121),(R Z6991 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4414 u126 126),Z7679,(R u68 Z581 68)⟩,⟨Z1484,(R (R Z5445 u91 91) u102 102),Z1484,Z1484⟩,⟨Z2413,Z6610,Z2413,Z2413⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩,⟨⟨Z742,(R (R Z4913 u86 86) u109 109),Z742,Z742⟩,⟨(R u65 Z1700 65),(R Z5748 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6761,Z2666,Z2666⟩,⟨Z3581,Z7229,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37361 ok37361)
