import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2056315) (lf 1044916484390223892) (lf 90117)) (node (lf 1351717) (lf 112160789856261) (lf 1044957166320730172) (lf 1351717)) (node (lf 17181425840) (lf 15435874356) (lf 17181425840) (lf 17181425840)) (node (lf 140202699612319) (lf 936838890701586468) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187973) (lf 3178765) (lf 1153025968278323222) (lf 1187973)) (node (lf 11745452171) (lf 12483338298) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 17181925436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3440955) (lf 936856480001851424) (lf 11879456911)) (node (lf 16174686353) (lf 1080989262411497479) (lf 16174686353) (lf 16174686353)) (node (lf 114912656949392) (lf 9372081021903331885156) (lf 114912656949392) (lf 114912656949392)) (node (lf 15906676941) (lf 936825693675978764) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 3457383) (lf 8560118009296671146032) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 139648580960334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 1022435872601735188) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 1153022669206519822) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335429) (lf 114852565098911132447113276) (lf 8560280123490093989908) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 819750798753185838) (lf 8191291225207982391364) (lf 88859811084653856798556166)) (node (lf 13490495683) (lf 1144052852273938484) (lf 13490495683) (lf 13490495683)) (node (lf 57731139018789) (lf 1022438072832983078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885804043) (lf 3326229) (lf 1153011674895384602) (lf 2885804043)) (node (lf 1433647) (lf 1080976069681348684) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 16912449614) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899561) (lf 140752723673156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3342661) (lf 6789194542823244169252) (lf 10134659219)) (node (lf 33538930286613) (lf 1144040758115811430) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 972854491232043020) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 3457393) (lf 8191345257408394657840) (lf 12550627475)) (node (lf 32439015923739) (lf 1135032461027147876) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 2072821) (lf 8117504219226196017166) (lf 2072821) (lf 2072821)))) (node (node (node (lf 565253) (lf 141304358756543) (lf 972859988789952534) (lf 565253)) (node (lf 2751782949) (lf 1144009971790233646) (lf 1153042464845299792) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9371981917422762115126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 140752723509296) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1207006482650996740) (lf 3227941) (lf 1044925280483049504) (lf 1207006482650996740)) (node (lf 97318524477583) (lf 14362001415) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 8486529212276024311894) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 140752723771472) (lf 909355) (lf 909355))) (node (node (lf 1220755) (lf 3244369) (lf 8560172045895129923620) (lf 1220755)) (node (lf 105015777091763) (lf 11678236718) (lf 105015777091763) (lf 105015777091763)) (node (lf 16443482261) (lf 1022399588314824718) (lf 16443482261) (lf 16443482261)) (node (lf 132507192074449) (lf 7231790287708884205582) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14765211788) (lf 3375485) (lf 1153035866164822072) (lf 14765211788)) (node (lf 34638576148527) (lf 1035923578652573742) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350219) (lf 1022431474957811738) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130743) (lf 7674539170375017906196) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 335879) (lf 1157564759124410608) (lf 1153018271696814102) (lf 335879)) (node (lf 15637749925) (lf 139647037456436) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 126456320278586) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 124807320944700) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 3260721) (lf 936849882931986464) (lf 711647915559436422)) (node (lf 62125695688745) (lf 16107233392) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 131956831289446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 5534689831825006821388) (lf 2056395) (lf 2056395))) (node (node (lf 7896026202252887867526) (lf 3473755) (lf 8560118003799113007142) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 1080963976731164726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 140752723230734) (lf 65427317907479) (lf 65427317907479)) (node (lf 974931) (lf 882783596853854222) (lf 974931) (lf 974931))) (node (node (lf 999903581552427150) (lf 102263641554949) (lf 972885277557686332) (lf 999903581552427150)) (node (lf 17114325167) (lf 1144014369366392884) (lf 17114325167) (lf 17114325167)) (node (lf 1810651) (lf 124809065988128) (lf 1810651) (lf 1810651)) (node (lf 136905775325369) (lf 7674584206371291693076) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 155655) (lf 1007675) (lf 8560145015501272629268) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1294341) (lf 8191246185913173721150) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 17046683700) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088606) (lf 140752723410980) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1253521) (lf 3326221) (lf 8117504223624242528278) (lf 1253521)) (node (lf 11879669901) (lf 1080966174076698682) (lf 11879669901) (lf 11879669901)) (node (lf 5167996939) (lf 14362001486) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404901) (lf 1022431477373730878) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027202705) (lf 3195197) (lf 140750776483872) (lf 14027202705)) (node (lf 3691421747) (lf 1135032459349426276) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 9372081023002843512934) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1941709) (lf 7674584201973245181964) (lf 1941709) (lf 1941709))) (node (node (lf 972878684850667668) (lf 3228009) (lf 140749300006960) (lf 972878684850667668)) (node (lf 16711622839) (lf 1135024764445753430) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 140752723279892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 990869989521588238) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335431) (lf 1153060609606910172) (lf 693636810013884438) (lf 1335431)) (node (lf 100616656707747) (lf 963865986829303854) (lf 8191345268403510935620) (lf 100616656707747)) (node (lf 15369543875) (lf 12214452278) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132933) (lf 140752723427366) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3277079) (lf 855768595756974106) (lf 11476770955)) (node (lf 26941189316623) (lf 119855827861582) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1135032458745249870) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063144) (lf 1022438074980466758) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403111059) (lf 3260743) (lf 7010591500505180471332) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1135039056553410672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 124803965485068) (lf 14564352197) (lf 14564352197)) (node (lf 16040911023) (lf 7674737324360576057356) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 3391859) (lf 855785088431390776) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 1144046257351671920) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 1130525562327777302) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 8191345238716696985614) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1613957) (lf 9445881521099734106302) (lf 6125057705276382412822) (lf 1613957)) (node (lf 3288670245) (lf 9060335668) (lf 1153043564893814872) (lf 3288670245)) (node (lf 127008023060679) (lf 112162668904506) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 1022421581366280248) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187981) (lf 3162407) (lf 91263491948576) (lf 1187981)) (node (lf 96218744414351) (lf 14630469637) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 126458467762266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133264657432618) (lf 140754334449752) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 3424599) (lf 8191291207615796346916) (lf 10256777027746147745798)) (node (lf 105015777091735) (lf 1294388) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691476) (lf 1022413881966198798) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419314353) (lf 675618011578810382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122606218076311) (lf 3473789) (lf 8560280143281303289912) (lf 122606218076311)) (node (lf 1432179320012849198) (lf 126455514972206) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610245001371) (lf 140752723329050) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781975) (lf 792714901499150356) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598021) (lf 3293443) (lf 8117396137233185439766) (lf 598021)) (node (lf 1400875) (lf 963870384875814966) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 139650460008506) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 124807857881148) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 3408183) (lf 104457765879840) (lf 1187857)) (node (lf 1369155862660497424) (lf 16644104312) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1712209) (lf 136355548954736) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3195229) (lf 8117423167627042734118) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 102265185222714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 124804502126612) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 7674584203072756809742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 19327623184) (lf 138547525812229) (lf 999907975236206652) (lf 19327623184)) (node (lf 140200551866527) (lf 1035940071326974004) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810637) (lf 17181728800) (lf 1810637) (lf 1810637)) (node (lf 136905641238713) (lf 7674593213570546450452) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 286731) (lf 2056379) (lf 1153029266679037972) (lf 286731)) (node (lf 15369314469) (lf 125354929872996) (lf 1153035866567475262) (lf 15369314469)) (node (lf 13624729795) (lf 1135032458745249844) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 91266109374502) (lf 843875) (lf 843875))) (node (node (lf 1646745) (lf 3260687) (lf 1153042460952985622) (lf 1646745)) (node (lf 15906250893) (lf 1144016568994218042) (lf 15906250893) (lf 15906250893)) (node (lf 6107521091) (lf 14630469710) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404873) (lf 140752723623998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3277119) (lf 140751984590880) (lf 1812111379)) (node (lf 3959840787) (lf 1144039658134208519) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 15234719776) (lf 6107586579) (lf 6107586579)) (node (lf 7584211023) (lf 1153018271025725452) (lf 7584211023) (lf 7584211023))) (node (node (lf 1270046982567772170) (lf 3359083) (lf 7674728336952530599984) (lf 1270046982567772170)) (node (lf 16711622809) (lf 15302115428) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882121) (lf 1022408384944848918) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131061) (lf 8117423154432903200782) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597579) (lf 14093884496544902529086) (lf 738672804677025814) (lf 1597579)) (node (lf 127005875298467) (lf 1035923580733145134) (lf 8560226107782356140102) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 125356540198966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 124806381404208) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624270987) (lf 3178785) (lf 8191345245313766752282) (lf 13624270987)) (node (lf 34637770743823) (lf 126452897726542) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939107644646129676) (lf 1144052852273938510) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052578913616040) (lf 140750776721478) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161240211) (lf 3457357) (lf 1153022670682914852) (lf 14161240211)) (node (lf 34638441930791) (lf 1144050653250650117) (lf 34638441930791) (lf 34638441930791)) (node (lf 14161584277) (lf 1022431474018287628) (lf 14161584277) (lf 14161584277)) (node (lf 62129722499121) (lf 1153035863212032012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 7305793459875714990136) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 1144009971319865390) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 675621310113693716) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 319495) (lf 141304359002353) (lf 8560027923010472411158) (lf 319495)) (node (lf 7046832169) (lf 1105972) (lf 1153049062720471132) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 1135009369000886330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863553039) (lf 3309863) (lf 140748628738080) (lf 43433863553039)) (node (lf 131404458745999) (lf 15301640197) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 139652607492186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941707) (lf 140752723886174) (lf 1941707) (lf 1941707))) (node (node (lf 100615985504407) (lf 3211609) (lf 8560280132286187012132) (lf 100615985504407)) (node (lf 135802102669463) (lf 136350046027828) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1022421578547707918) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 7305586271203111387150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014031999119) (lf 3383707) (lf 936853181466918972) (lf 105014031999119)) (node (lf 12819325111) (lf 139649654702126) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 124806918242336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 66527500640313) (lf 891794094777696276) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335897) (lf 3547567) (lf 891795194289553430) (lf 335897)) (node (lf 3959775267) (lf 1035927978913873974) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 9372062984415078187066) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755017) (lf 124809065988156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3178809) (lf 118753161871392) (lf 5435957263)) (node (lf 16174686383) (lf 16912539772) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418185) (lf 139654620758136) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501029) (lf 675616912067182604) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797333) (lf 3514795) (lf 8117504232420335550502) (lf 2214797333)) (node (lf 31339772813337) (lf 1135009371282964538) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1022418280415428628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 7674593210272011567118) (lf 2007251) (lf 2007251))) (node (node (lf 2617548835) (lf 10604306484) (lf 999913472794427452) (lf 2617548835)) (node (lf 140200551768223) (lf 126450682937396) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938767) (lf 1022418281489170468) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956054201) (lf 8560081965106489327636) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 548899) (lf 14020088513050675347548) (lf 8191291198819703324692) (lf 548899)) (node (lf 56628003282983) (lf 138549069389948) (lf 7674737355146901635140) (lf 56628003282983)) (node (lf 11953832472922519257092) (lf 1135033558256894004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3195157) (lf 936833390257373210) (lf 1006739467)) (node (lf 1062946280492531852) (lf 13691314252) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14698504387) (lf 15301640270) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803301) (lf 1022435875822960708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422740499) (lf 3195205) (lf 140752387293216) (lf 3422740499)) (node (lf 12550824099) (lf 1117019160351539302) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1022399588180606988) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 855760899175579660) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671579283) (lf 3285391) (lf 8117504237917893689392) (lf 10671579283)) (node (lf 34638710399003) (lf 16912728188) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486510616) (lf 124804636573718) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980582645) (lf 7674728318260832927758) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953183) (lf 82467398877206) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1116988374025961518) (lf 1153042464174211142) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 139650191573046) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003056068993060733092) (lf 1022431476434206768) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3293473) (lf 828752495148040224) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 138547525812302) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 131955757547606) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 1022438075651555408) (lf 893003) (lf 893003))) (node (node (lf 1243006692703223812) (lf 3457359) (lf 140748494700580) (lf 1243006692703223812)) (node (lf 93696104730989123407855654) (lf 1144052852877934716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 1044959917515800588) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510795824) (lf 1153043559793541132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832279693) (lf 3449251) (lf 1153029269094957112) (lf 14832279693)) (node (lf 68723570860085) (lf 9371783754641110941742) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961290) (lf 84669039607834) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1368199) (lf 17249067249) (lf 1153012774138593302) (lf 1368199)) (node (lf 12416524455) (lf 131950455947316) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1130525564609478712) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593105863934074886) (lf 3522863) (lf 990888681219162144) (lf 9961593105863934074886)) (node (lf 8781505959783715651726) (lf 15435874309) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 131956697071716) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 639588116927201292) (lf 1958091) (lf 1958091))) (node (node (lf 118209782145171) (lf 3342681) (lf 8117360117232259432486) (lf 118209782145171)) (node (lf 105015642742935) (lf 100066161967158) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 1022431474152505358) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818463007429755056) (lf 1153006176531857422) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 855771350710796430) (lf 3506559) (lf 1044939574134423612) (lf 855771350710796430)) (node (lf 12819292335) (lf 9372062977818008420398) (lf 12819292335) (lf 12819292335)) (node (lf 191321265094732) (lf 124807723647008) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956300009) (lf 140747420729364) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1187975) (lf 3227913) (lf 999881586957058070) (lf 1187975)) (node (lf 1532075) (lf 1144014369970962486) (lf 1532075) (lf 1532075)) (node (lf 15638012101) (lf 119860458373196) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 127550328954940) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3309881) (lf 936853181466918944) (lf 3288604689)) (node (lf 1450153) (lf 17046757502) (lf 1450153) (lf 1450153)) (node (lf 12396716465226405969936) (lf 9371981942711529554020) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980517101) (lf 1153006176397639692) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972959257) (lf 3457381) (lf 1153040263003439142) (lf 5972959257)) (node (lf 66524279119913) (lf 126454441230414) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631447) (lf 1022424877485293588) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 8117360104038119899150) (lf 2023635) (lf 2023635))) (node (node (lf 11476983971) (lf 102265185058821) (lf 1044953867785797692) (lf 11476983971)) (node (lf 17248542897) (lf 1135024762163740724) (lf 17248542897) (lf 17248542897)) (node (lf 1576312102422495310) (lf 1022424878559035428) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 9445854497302812229816) (lf 8560117993903508357140) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 155653) (lf 1024123) (lf 140747420958740) (lf 155653)) (node (lf 55528894308389) (lf 112160790339660) (lf 140752387293244) (lf 55528894308389)) (node (lf 140750240546992) (lf 16107044916) (lf 140750240546992) (lf 140750240546992)) (node (lf 140202699579551) (lf 1022435873675477028) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1253509) (lf 3195149) (lf 7674737329858134196246) (lf 1253509)) (node (lf 12550758563) (lf 12483354682) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 1022424880303865918) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940559) (lf 3473723) (lf 1044942872669356064) (lf 14026940559)) (node (lf 16174686377) (lf 1117018060839911524) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823225868432) (lf 9372026979807314968678) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1941733) (lf 1044912086343483404) (lf 1941733) (lf 1941733))) (node (node (lf 12416393365) (lf 3506535) (lf 1153022671488221232) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 14362591318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 1022439171136667668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 855761998687207438) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597573) (lf 9445872513900345131228) (lf 1153042460818767892) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 837765197262700590) (lf 8560226106682844512324) (lf 88859811120682653817520134)) (node (lf 125907571876035) (lf 102266795671606) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280644) (lf 1022439172344627238) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885902347) (lf 3162391) (lf 1153012774407028762) (lf 2885902347)) (node (lf 26941189349415) (lf 1135019265209892940) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 17046683726) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 140754334285892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403094675) (lf 3162439) (lf 7674638258362913259556) (lf 10403094675)) (node (lf 31339638464533) (lf 1144040757645852679) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 990868890009960460) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111123) (lf 3482023) (lf 1153042462697816112) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1144039660281905252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1022435872735952918) (lf 16711885015) (lf 16711885015)) (node (lf 2007269) (lf 8560226076996030562318) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1155205) (lf 140204310257855) (lf 990874387567869974) (lf 1155205)) (node (lf 3288670247) (lf 1144009971924451374) (lf 1153043564356943952) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 9372026953419035902006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 140754334122032) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3260709) (lf 140748494503968) (lf 1155211)) (node (lf 131403519221927) (lf 14362402902) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 9150611998930776129622) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 140754334384208) (lf 811083) (lf 811083))) (node (node (lf 1253525) (lf 3260753) (lf 1153029267752779812) (lf 1253525)) (node (lf 101717107957927) (lf 100066161770548) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443285653) (lf 124804099473422) (lf 16443285653) (lf 16443285653)) (node (lf 141303419347177) (lf 7674512145478718750734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14765162636) (lf 3391869) (lf 8117540271112959230008) (lf 14765162636)) (node (lf 69823216705591) (lf 117659421818926) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350171) (lf 1022435873004388378) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783975) (lf 8559982885914686996500) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3162371) (lf 828744798835245078) (lf 598023)) (node (lf 12416589993) (lf 837769595309211702) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 131953878499386) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 107758783856700) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 783705509597364358) (lf 3309873) (lf 990893079265738784) (lf 783705509597364358)) (node (lf 62125695688721) (lf 16643981317) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364581849158054887438) (lf 136354877866086) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056363) (lf 666609712812425228) (lf 2056363) (lf 2056363))) (node (node (lf 7896026205551489900678) (lf 3490139) (lf 855775192826740774) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1116992773750194230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 140754333843470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 936826793187606542) (lf 974899) (lf 974899))) (node (node (lf 158331889188880) (lf 125353386082309) (lf 140750642249788) (lf 158331889188880)) (node (lf 17114325151) (lf 12482723892) (lf 17114325151) (lf 17114325151)) (node (lf 139103053766861) (lf 124809334456352) (lf 139103053766861) (lf 139103053766861)) (node (lf 141303956283625) (lf 8560027921910960783380) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 286727) (lf 2072827) (lf 7305793440084505690132) (lf 286727)) (node (lf 10773348927599102173188) (lf 1294469) (lf 1153030369009254462) (lf 10773348927599102173188)) (node (lf 5570617411) (lf 1035953265466703924) (lf 5570617411) (lf 5570617411)) (node (lf 139652943790238) (lf 140754334023716) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 1384593) (lf 3162383) (lf 8560226081394077073430) (lf 1384593)) (node (lf 11476967565) (lf 1080966174210916410) (lf 11476967565) (lf 11476967565)) (node (lf 5302214723) (lf 1026938369496236110) (lf 5302214723) (lf 5302214723)) (node (lf 136904835916005) (lf 1022435875420307518) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 936845489248256140) (lf 3244349) (lf 990906273405468704) (lf 936845489248256140)) (node (lf 3959857203) (lf 1135032459483644004) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3260777) (lf 8117423173124600873008) (lf 1269787)) (node (lf 136901614297257) (lf 1144031963700510806) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002144061472918) (lf 1022401787874983958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 1044913185855340558) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597575) (lf 1139548161054703836) (lf 7674539171474529533974) (lf 1597575)) (node (lf 100617059377319) (lf 11678031918) (lf 1153042464039993412) (lf 100617059377319)) (node (lf 13758963909) (lf 117659958689846) (lf 13758963909) (lf 13758963909)) (node (lf 130307766132901) (lf 140754334040102) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3293463) (lf 140747823611930) (lf 13624254603)) (node (lf 34637904994319) (lf 638981) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 1080990361923141710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1022439174492110918) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3293511) (lf 7674674287159932289060) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 1144046255673950320) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352149) (lf 1022421578413490188) (lf 14564352149) (lf 14564352149)) (node (lf 17114718383) (lf 1153030365653811212) (lf 17114718383) (lf 17114718383))) (node (node (lf 102815008776339) (lf 3424627) (lf 936849882932019256) (lf 102815008776339)) (node (lf 94905178124557991190806554) (lf 918829986595897390) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 1044959918186889238) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 1153042460416114702) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1105927) (lf 9445881521099733975230) (lf 6789140491931134230550) (lf 1105927)) (node (lf 3825541157) (lf 425989) (lf 1153049062452035672) (lf 3825541157)) (node (lf 127008023044291) (lf 9150503897146556252218) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1022424879901212728) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758505101) (lf 3211559) (lf 936839987327189024) (lf 13758505101)) (node (lf 105015105904783) (lf 14630821978) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 131956025983066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 1022439175968505948) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 3473751) (lf 8560226089090658467876) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 125354929586228) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070428668052) (lf 1022418280012775438) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132506789224625) (lf 6124994650483552600078) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014032031887) (lf 3506557) (lf 1153043562746331192) (lf 105014032031887)) (node (lf 1432213954964701238) (lf 131953073193006) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9224371956933029675210) (lf 124805575901216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 828743699054985236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204817) (lf 3326211) (lf 1153022669743390742) (lf 204817)) (node (lf 3154468899) (lf 12214902838) (lf 3154468899) (lf 3154468899)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 114355853721660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3424567) (lf 107756703416352) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 16912449541) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 138554572243056) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194661) (lf 7674512144379207122956) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797335) (lf 3277149) (lf 8191210143922015158310) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 12483543098) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 1022407285298987028) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 8560027918612425900046) (lf 2023669) (lf 2023669))) (node (node (lf 158331889188880) (lf 139646903238663) (lf 1044943972181000252) (lf 158331889188880)) (node (lf 105015642808479) (lf 1117004865827602484) (lf 105015642808479) (lf 105015642808479)) (node (lf 2072797) (lf 17181925408) (lf 2072797) (lf 2072797)) (node (lf 136905641107641) (lf 8560036929110215540756) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 548875) (lf 2072701) (lf 7674737328758622568468) (lf 548875)) (node (lf 1026913085091496068) (lf 126454441500774) (lf 8191345265104976052286) (lf 1026913085091496068)) (node (lf 14161600707) (lf 1144039658134208564) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 124805710315558) (lf 811075) (lf 811075))) (node (node (lf 1646761) (lf 3293455) (lf 1153043560464629782) (lf 1646761)) (node (lf 15906152589) (lf 112159246368844) (lf 15906152589) (lf 15906152589)) (node (lf 13758980291) (lf 1026940568519524430) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 140754334236734) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3350935) (lf 999920069864292384) (lf 3422724115)) (node (lf 12550856883) (lf 1080990363332509798) (lf 12550856883) (lf 12550856883)) (node (lf 12470404365078690807826) (lf 16845135932) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584210991) (lf 7231952416195958210572) (lf 7584210991) (lf 7584210991))) (node (node (lf 1270064574753816586) (lf 3391851) (lf 8560172052492199690288) (lf 1270064574753816586)) (node (lf 1116994424628641944) (lf 15436333158) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66526426882073) (lf 1022413882503069718) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566565) (lf 8191210130727875624974) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335443) (lf 14093884496544902398014) (lf 747680004065984534) (lf 1335443)) (node (lf 127005875364007) (lf 1035923580867362862) (lf 1153035867104346182) (lf 127005875364007)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 1022421580829409328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3211553) (lf 1153042461221421082) (lf 11476885643)) (node (lf 34637770711055) (lf 131950321729614) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 119861129461846) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 140752723689542) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 855774093315112996) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1144050653720461432) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 1022435872064864268) (lf 14832836805) (lf 14832836805)) (node (lf 62129454063665) (lf 1153040261258608652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094669) (lf 3375481) (lf 7674728341350577111096) (lf 10403094669)) (node (lf 1126004372998013082) (lf 100067235512366) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52233044189211) (lf 1022408385213284378) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800631) (lf 6789077440436839301140) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 581639) (lf 17249067261) (lf 1153011674626949142) (lf 581639)) (node (lf 7046897705) (lf 125353251864628) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575462789254) (lf 117660227125306) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131407143297191) (lf 1022435875017654328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863536651) (lf 3326247) (lf 828759092217905184) (lf 43433863536651)) (node (lf 7010555477762724118670) (lf 15301910628) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 8486529214475047567450) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941675) (lf 140754334498910) (lf 1941675) (lf 1941675))) (node (node (lf 118208171548823) (lf 3227993) (lf 1153043561404153892) (lf 118208171548823)) (node (lf 105015642841255) (lf 139648580960308) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587207) (lf 1022424877082640398) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 7674521152677973508110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 122606218043535) (lf 3408255) (lf 972881979022753852) (lf 122606218043535)) (node (lf 12819325103) (lf 9371972905825460846638) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 6644269088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164312) (lf 936830091722489876) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598041) (lf 3383707) (lf 936831191234347030) (lf 598041)) (node (lf 3959775243) (lf 1080963975187660854) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 9372080998813587701818) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 120952923586620) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3211577) (lf 122052099407904) (lf 2214731789)) (node (lf 11879702697) (lf 17046683653) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 139654889193596) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693645) (lf 6789077436038792790028) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410069) (lf 3375461) (lf 8191291208715307974694) (lf 3825410069)) (node (lf 66524279136309) (lf 13691502668) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 81370504724500) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 8117315068041846112270) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 100066161770501) (lf 1044949469739221052) (lf 11208532131)) (node (lf 9371806279240076607646) (lf 138546787237940) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825364451415) (lf 90166597746724) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 1153018271562596372) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675347516) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 138549069406332) (lf 8191246189211708604484) (lf 30239724199971)) (node (lf 97926681079912863791333380) (lf 1144040757645852724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 936839988602601510) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3227925) (lf 1044919782924877850) (lf 1812045835)) (node (lf 129754184630412) (lf 1026932874152804428) (lf 129754184630412) (lf 129754184630412)) (node (lf 14698504331) (lf 15435874382) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 1022438074846249028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5570224147) (lf 3227973) (lf 140753058463776) (lf 5570224147)) (node (lf 12550824083) (lf 1117019160485757030) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1022401787203895308) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 882782497342455820) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671579275) (lf 3375473) (lf 8560226095687728234544) (lf 10671579275)) (node (lf 33539064422427) (lf 17046945918) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900403601495359512) (lf 137998776107030) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114405) (lf 8191237152325639897102) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 106501) (lf 141304358953151) (lf 855766396733489174) (lf 106501)) (node (lf 8486322024707362447494) (lf 1116988374160179246) (lf 1153043563685855302) (lf 8486322024707362447494)) (node (lf 56630687948871) (lf 8486529194683838267446) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1022438073504071728) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1206973497100812292) (lf 3326241) (lf 90163980304416) (lf 1206973497100812292)) (node (lf 97318524510375) (lf 139647037456462) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 136353804124246) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 1022439175163199568) (lf 892971) (lf 892971))) (node (node (lf 10182836929063844724740) (lf 3490127) (lf 7674701308757696561188) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 819750800296689710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 140752723214348) (lf 14564237461) (lf 14564237461)) (node (lf 13577312605488242360368) (lf 1153049057351761932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10335977612) (lf 3473785) (lf 1153030368606601272) (lf 10335977612)) (node (lf 173726931304500) (lf 112161863598126) (lf 173726931304500) (lf 173726931304500)) (node (lf 104576584825608357357895706) (lf 124804905009178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114800375) (lf 7969669061156398088212) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1630343) (lf 17249050873) (lf 792716001816215574) (lf 1630343)) (node (lf 15637749927) (lf 136347495333895) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 8855419042361449857082) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1044959920468590648) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 96217938927759) (lf 3178801) (lf 1044931877552914464) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 15436144742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104534087) (lf 136354743648356) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958059) (lf 7231763265011608305676) (lf 1958059) (lf 1958059))) (node (node (lf 118209782210711) (lf 3359067) (lf 8560081975002093977638) (lf 118209782210711)) (node (lf 135802505322663) (lf 981884784928833590) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 1022435872199081998) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 792711602964267022) (lf 974965) (lf 974965))) (node (node (lf 999886538786652302) (lf 3539327) (lf 140750239547452) (lf 999886538786652302)) (node (lf 12819292319) (lf 9372080992216517935150) (lf 12819292319) (lf 12819292319)) (node (lf 191323345494106) (lf 124807857881120) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956299961) (lf 6789140490831622602772) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1253511) (lf 3260681) (lf 1044917583901851670) (lf 1253511)) (node (lf 1400971) (lf 918836587625283642) (lf 1400971) (lf 1400971)) (node (lf 14564335817) (lf 125358016593996) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 127558583386172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3326265) (lf 1044939574134423584) (lf 5436088337)) (node (lf 16174686377) (lf 1035953267547095140) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 9372026978707803340900) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 738667307118886924) (lf 16175177933) (lf 16175177933))) (node (node (lf 5973155865) (lf 3359079) (lf 1153042462026727462) (lf 5973155865)) (node (lf 66524279119897) (lf 131951999451214) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 1022425976996937748) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 8560081961807954444302) (lf 2023603) (lf 2023603))) (node (node (lf 12013854883) (lf 102265185673274) (lf 140751984590908) (lf 12013854883)) (node (lf 17248493745) (lf 14630469684) (lf 17248493745) (lf 17248493745)) (node (lf 1576329145188270158) (lf 1022425978070679588) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 9187586568371679461560) (lf 1153022669609173012) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 548869) (lf 1040507) (lf 7305766418486741418004) (lf 548869)) (node (lf 10773132748219717271556) (lf 10603839493) (lf 140753058463804) (lf 10773132748219717271556)) (node (lf 17181376688) (lf 16643981364) (lf 17181376688) (lf 17181376688)) (node (lf 139652943790294) (lf 1022438072698765348) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1384581) (lf 3244301) (lf 8117459187627968741398) (lf 1384581)) (node (lf 12550758539) (lf 1026922978548154426) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 139651667968076) (lf 5167996995) (lf 5167996995)) (node (lf 108807751456828358694338600) (lf 1022425979815510078) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3506491) (lf 936857579513495584) (lf 11879456909)) (node (lf 16174686353) (lf 1117018059967332359) (lf 16174686353) (lf 16174686353)) (node (lf 131955422757008) (lf 9298276032309361573990) (lf 131955422757008) (lf 131955422757008)) (node (lf 16980484301) (lf 140746883858444) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 3539303) (lf 936845484885508144) (lf 14563877013)) (node (lf 12416639145) (lf 1026938373388664918) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1130525562193559572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 936826793187835918) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138823) (lf 1153060609606975724) (lf 8560289130689348747284) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 918829990421299246) (lf 1153035866970128452) (lf 88859811120685952419553286)) (node (lf 13758931139) (lf 9371783759039157452854) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280612) (lf 1130525563401519142) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3211543) (lf 1153018271965249562) (lf 9597722763)) (node (lf 26941189349391) (lf 1144026464598868044) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132727140365) (lf 1035953265466703950) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803241) (lf 1022431477910601798) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013707411) (lf 3211591) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 33538661720085) (lf 1144040758250029158) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 140746884087820) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 3539313) (lf 1153043562209460272) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1117019162029260902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1022438071759241238) (lf 14564384921) (lf 14564384921)) (node (lf 2023543) (lf 1153035863346249742) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1044917583901622294) (lf 1220741)) (node (lf 3825541159) (lf 100064618266676) (lf 1153049061915164752) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108202919607636519910162470) (lf 101161714024504) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 13758472331) (lf 3309861) (lf 792724797103849504) (lf 13758472331)) (node (lf 105015240155279) (lf 1080981567373705302) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 9372081014206750490710) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 1022439175700070488) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 3342673) (lf 7674737337554715590692) (lf 1237015)) (node (lf 101717107957911) (lf 102265185058868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854691524) (lf 1022407284896333838) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057856721) (lf 8559955861018387841038) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421577519247) (lf 3416479) (lf 1153040264211398712) (lf 87421577519247)) (node (lf 69823216705583) (lf 119858445107246) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1022438072027676698) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783959) (lf 738671705165398036) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 139269) (lf 3195139) (lf 7305739397988488773654) (lf 139269)) (node (lf 15637815465) (lf 918834388602028086) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 136351925076026) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 124807723647036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 783713206245908614) (lf 3424565) (lf 1044936275599491104) (lf 783713206245908614)) (node (lf 1369121227842846736) (lf 16644087928) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644900102929465358) (lf 138553901154406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 7896026205551422750854) (lf 3539291) (lf 936839987327369254) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1135007172259708982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1022399588717477908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 990869989521358862) (lf 811091) (lf 811091))) (node (node (lf 158331889188880) (lf 126452897726469) (lf 936857579513495612) (lf 158331889188880)) (node (lf 105015911309471) (lf 1144016568389681204) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 138003608223776) (lf 14832853197) (lf 14832853197)) (node (lf 141303956283577) (lf 1153011674492731412) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 548871) (lf 2089211) (lf 7674728321559367811092) (lf 548871)) (node (lf 11342749859) (lf 1294343) (lf 8191291221909447508030) (lf 11342749859)) (node (lf 13356277955) (lf 1080989262411497524) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757470) (lf 1022413883576811558) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 1646737) (lf 3211535) (lf 1153035863883120662) (lf 1646737)) (node (lf 11879620749) (lf 1116994971229945914) (lf 11879620749) (lf 11879620749)) (node (lf 6107553867) (lf 1035945568885194830) (lf 6107553867) (lf 6107553867)) (node (lf 128108608659625) (lf 999903577525436478) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3309885) (lf 1044949469739221024) (lf 1204243)) (node (lf 3959873587) (lf 1144039658134208517) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9372081028500401651824) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 1153011673955860492) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707987) (lf 3309929) (lf 8560145030894435418160) (lf 50031738707987)) (node (lf 136901614297241) (lf 14631026778) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076798001593970114710) (lf 124804636344342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 140747018305550) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1204363) (lf 2089087) (lf 8559982887014198624278) (lf 1204363)) (node (lf 100617059360931) (lf 11678048302) (lf 1153049061109858372) (lf 100617059360931)) (node (lf 15369576645) (lf 8486466144289054965814) (lf 15369576645) (lf 15369576645)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3326231) (lf 8560226083593100328986) (lf 10403045515)) (node (lf 34637770743847) (lf 1089614) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 1135033558256894030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 1130525565549002822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3342663) (lf 8117396144929766834212) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1144046255808168048) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832787653) (lf 1022424876948422668) (lf 14832787653) (lf 14832787653)) (node (lf 1144046262788341934) (lf 8191291194421656813580) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 102815008776331) (lf 3473779) (lf 1044936275599523896) (lf 102815008776331)) (node (lf 105015911276699) (lf 11677368366) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 140754333909014) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 1153043559927758862) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 122887) (lf 9445881521099197104318) (lf 738672806287671318) (lf 122887)) (node (lf 7046766629) (lf 1089588) (lf 8560289170271767347292) (lf 7046766629)) (node (lf 963880284776317062) (lf 12482887738) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805324288199) (lf 1022425979412856888) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1679501) (lf 3227943) (lf 990883183660941344) (lf 1679501)) (node (lf 105015105872015) (lf 14630838362) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 136354072559706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941731) (lf 1044959922884509788) (lf 1941731) (lf 1941731))) (node (node (lf 10256777044238889312262) (lf 3490135) (lf 1153035864822644772) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 126454441230388) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 78071969841166) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419117745) (lf 6789077437138304417806) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122606218076303) (lf 3539325) (lf 1153049060304551992) (lf 122606218076303)) (node (lf 1432213954964701230) (lf 136351119769646) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9224371956933029675162) (lf 124805710135328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 81367887249428) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335889) (lf 3416479) (lf 855766396733718550) (lf 335889)) (node (lf 3959808043) (lf 12214919222) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 124808529051708) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3473719) (lf 108856349261856) (lf 2214731791)) (node (lf 1369155862660448272) (lf 16912523388) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434569) (lf 139654083887216) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389533805) (lf 8559955859918876213260) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410071) (lf 3162463) (lf 8560145025396877279270) (lf 3825410071)) (node (lf 1515577) (lf 1080966175754420282) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 1022408384810631188) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 1153011674090078222) (lf 2056437) (lf 2056437))) (node (node (lf 158331889188880) (lf 95668115906606) (lf 140750776483900) (lf 158331889188880)) (node (lf 140200551833775) (lf 1144026463994478644) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353229) (lf 1022408385884373028) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185305) (lf 1153012774004375572) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 286739) (lf 68727329235005) (lf 8560181044298291658772) (lf 286739)) (node (lf 1368103) (lf 131951999639664) (lf 1153042463637340222) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1080990361923141684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022421580158320678) (lf 811043) (lf 811043))) (node (node (lf 7379454317793767374980) (lf 3326223) (lf 1153049058022850582) (lf 7379454317793767374980)) (node (lf 96768433094796) (lf 13690830853) (lf 96768433094796) (lf 96768433094796)) (node (lf 14698520779) (lf 1035947767908483150) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915977) (lf 1022425980218163268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3547567) (lf 140752253059104) (lf 5570207763)) (node (lf 12282388643) (lf 1080990361923141639) (lf 12282388643) (lf 12282388643)) (node (lf 1761491) (lf 1022395190134030348) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 7674674273965792755724) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064576834265106) (lf 3457387) (lf 1153029268558086192) (lf 1270064576834265106)) (node (lf 1531963) (lf 16107421808) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510664) (lf 1022418280549646358) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389566517) (lf 1153025967741452302) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 792716001010778134) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1080959577006932014) (lf 1153040265150922822) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 136351656640566) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 1022424879364341808) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3244321) (lf 1153049058291286042) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 131950455947342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 9298140915524447191126) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 140754334302278) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3408207) (lf 936838887815741476) (lf 1220629)) (node (lf 31339772698647) (lf 1144050653250650119) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482329) (lf 1022439170599796748) (lf 16443482329) (lf 16443482329)) (node (lf 13577312605488510992464) (lf 8191345237617185357836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832328853) (lf 3408249) (lf 8117450199120411656248) (lf 14832328853)) (node (lf 1126002723126591642) (lf 9371765740242601426990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398278171) (lf 1022413882771505178) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798679) (lf 675621311992741908) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1171591) (lf 141304358969585) (lf 747680005542428694) (lf 1171591)) (node (lf 11342766245) (lf 125351036878855) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 8855401027962940342330) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 1022438074040942648) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9961448974183116652550) (lf 3440943) (lf 96761050169376) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 15301640199) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 9372081016405773746266) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 140753059471464) (lf 1958115) (lf 1958115))) (node (node (lf 118209782161559) (lf 3277145) (lf 1153049058962374692) (lf 118209782161559)) (node (lf 105015642841239) (lf 837769596852715574) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587159) (lf 1022425976594284558) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107209818288) (lf 8559964868217642598414) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 122608365592727) (lf 3441023) (lf 990896377800671292) (lf 122608365592727)) (node (lf 12819325087) (lf 9371981913024715604014) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 15234203680) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 972858889278324756) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598057) (lf 3178761) (lf 972859988790181910) (lf 598057)) (node (lf 1433771) (lf 1116992772206690358) (lf 1433771) (lf 1433771)) (node (lf 14027399365) (lf 13690847308) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 122052435230780) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3227961) (lf 127550328635424) (lf 3288473613)) (node (lf 11879702673) (lf 17046741118) (lf 11879702673) (lf 11879702673)) (node (lf 12396576851988690042896) (lf 9150621013826612281444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501005) (lf 675616913946230796) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893717) (lf 3391845) (lf 8560226090190170095654) (lf 5972893717)) (node (lf 66524279136297) (lf 119857371365454) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 124804502355988) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 1153012773601722382) (lf 2056439) (lf 2056439))) (node (node (lf 11476967587) (lf 100066162417718) (lf 140751447654460) (lf 11476967587)) (node (lf 12819308721) (lf 139646433083444) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451407) (lf 124805576097828) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812360920) (lf 7010591491709087449108) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1138821) (lf 14020088513050675216444) (lf 1153035863748902932) (lf 1138821)) (node (lf 56628540203047) (lf 139648581017726) (lf 8560181070686570725444) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1117024657037197364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747))) (node (node (lf 5033271307) (lf 3277077) (lf 140747823382554) (lf 5033271307)) (node (lf 129753781928076) (lf 1035940071326973957) (lf 129753781928076) (lf 129753781928076)) (node (lf 981896882577490058) (lf 16107044942) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789388457) (lf 1022439174357893188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422773267) (lf 3260741) (lf 7674593222366639472676) (lf 3422773267)) (node (lf 837769598262853778) (lf 1135033558995271782) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698602707) (lf 124803965255692) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 891789696731414540) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550660251) (lf 3408241) (lf 1153035865627951152) (lf 12550660251)) (node (lf 34638576115755) (lf 1035953269224816740) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900403601495359512) (lf 1022424877619511318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040053) (lf 1153029266276384782) (lf 2040053) (lf 2040053)))) (node (node (node (lf 172037) (lf 141304358887647) (lf 882787994900365334) (lf 172037)) (node (lf 8486322024707295297670) (lf 1135002772535476270) (lf 1153049061244076102) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 9371972910223507357750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3178789) (lf 882795691481792544) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 14362001413) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411))) (node (node (lf 1243022086067363844) (lf 3178833) (lf 8560145024297365651492) (lf 1243022086067363844)) (node (lf 93696104703966975552176150) (lf 837765198806204462) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449493) (lf 140754333827084) (lf 16443449493) (lf 16443449493)) (node (lf 13577312604388730732592) (lf 666610812324053006) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120956615032972) (lf 3187075) (lf 8117504242315940200504) (lf 120956615032972)) (node (lf 173731159187508) (lf 963865983540903982) (lf 173731159187508) (lf 173731159187508)) (node (lf 104576584816600607743361050) (lf 1022424877887946778) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130791) (lf 8559964871516177481748) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 139271) (lf 17249050865) (lf 7010555464011580047382) (lf 139271)) (node (lf 11879653541) (lf 138547525812276) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 9298140900131284402234) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 140754334187576) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 3211569) (lf 140749299908640) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 16107044869) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 138553766936676) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859787) (lf 7674485122781442850828) (lf 1859787) (lf 1859787))) (node (node (lf 6715326495144419672198) (lf 3391835) (lf 1153018272770555942) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 12215107638) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 1022438071222370318) (lf 52232641470487) (lf 52232641470487)) (node (lf 958547) (lf 828740400520101902) (lf 958547) (lf 958547))) (node (node (lf 999903581552459926) (lf 9060122629) (lf 891820483057057852) (lf 999903581552459926)) (node (lf 17114325175) (lf 12214255668) (lf 17114325175) (lf 17114325175)) (node (lf 191323345494092) (lf 114355853721632) (lf 191323345494092) (lf 191323345494092)) (node (lf 136905775456473) (lf 7010501419716539875348) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3293449) (lf 140747555176470) (lf 1384583)) (node (lf 11745452195) (lf 102263641718842) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 126457528238156) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 17180680252) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3359035) (lf 140750239547424) (lf 5436219409)) (node (lf 1450129) (lf 1035953267681312868) (lf 1450129) (lf 1450129)) (node (lf 132505178579089) (lf 9298276031209849946212) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974509) (lf 76969840738316) (lf 1974509) (lf 1974509))) (node (node (lf 10268893333) (lf 3408231) (lf 1153043561538371622) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 136350046027854) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068487) (lf 936830092997951508) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056419) (lf 1153018271159943182) (lf 2056419) (lf 2056419))) (node (node (lf 12013887651) (lf 102265185058823) (lf 999920069864292412) (lf 12013887651)) (node (lf 12752191664) (lf 1135026961187029044) (lf 12752191664) (lf 12752191664)) (node (lf 140202699612375) (lf 936838889090973732) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854497302006923448) (lf 855765297222090772) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 90119) (lf 1007707) (lf 7674701299961603538964) (lf 90119)) (node (lf 10773348921001831055364) (lf 10604306510) (lf 7674737351848366751806) (lf 10773348921001831055364)) (node (lf 1597507) (lf 16912449588) (lf 1597507) (lf 1597507)) (node (lf 122610177982622) (lf 1044959919126413348) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 1646725) (lf 3260685) (lf 1153030366324899862) (lf 1646725)) (node (lf 11879669925) (lf 1026922978682372154) (lf 11879669925) (lf 11879669925)) (node (lf 6107537483) (lf 9298185946023162839116) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205487591464) (lf 936853182742134846) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940557) (lf 3522875) (lf 1044943972181000224) (lf 14026940557)) (node (lf 1466419) (lf 1117018060974129252) (lf 1466419) (lf 1466419)) (node (lf 131955422724240) (lf 9372063008604333998182) (lf 131955422724240) (lf 131955422724240)) (node (lf 2072813) (lf 7231862344203410636812) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 3211625) (lf 999895880608219184) (lf 14564139161)) (node (lf 12416639129) (lf 1117010365936238678) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 1044959918052671508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 972855590743670798) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 1153060609606975708) (lf 1153049057888632852) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 95666571952174) (lf 1153040265016705092) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 112162400469046) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3227927) (lf 1153022670011826202) (lf 10403029131)) (node (lf 34637904994343) (lf 117656804573262) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468997) (lf 1117018059967332430) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579048063176) (lf 1022435875957178438) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3227975) (lf 1153018272636338212) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1135039056419192944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 76972458213388) (lf 14832836819) (lf 14832836819)) (node (lf 17114718439) (lf 1153029266142167052) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111115) (lf 3359091) (lf 1153049059767681072) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 1135033560538775654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 1022439171270885398) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523817079) (lf 1153040261392826382) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1351813) (lf 9445881521099734106334) (lf 140747554947094) (lf 1351813)) (node (lf 7046766631) (lf 102263641554996) (lf 8191345279398627213400) (lf 7046766631)) (node (lf 118210990497987) (lf 9372080996614564446262) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563297027211302) (lf 124806918275128) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3326245) (lf 828753594659684384) (lf 13758472331)) (node (lf 131403519221903) (lf 1144031962157006934) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 125358956118106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 3162451) (lf 1153030367264423972) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 10603839540) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 1022408384407977998) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303419314385) (lf 1153002877996924942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014032031895) (lf 3441021) (lf 8191345261806441168952) (lf 105014032031895)) (node (lf 69823216672815) (lf 125356003328046) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 1044959918455324698) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783927) (lf 747678904554356756) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 335877) (lf 3260675) (lf 7674674279463350894614) (lf 335877)) (node (lf 15637881001) (lf 100064618463286) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 138550948364346) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 108858295500860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 783713206178758790) (lf 3473717) (lf 140749836845088) (lf 783713206178758790)) (node (lf 11216124826914795094032) (lf 16643981319) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100949364644899552838074382) (lf 139653412798566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023323630321834) (lf 6789068428839538032652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1253401) (lf 3178845) (lf 140748628918310) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1144014371514466358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110882003) (lf 1022401787740766228) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 140747018076174) (lf 811059) (lf 811059))) (node (node (lf 19327623192) (lf 136348502523909) (lf 972886377069330492) (lf 19327623192)) (node (lf 105015911243935) (lf 13690830900) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353243) (lf 127558583386144) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238745) (lf 7010510426915794632724) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 155659) (lf 2056411) (lf 8560172037099036901396) (lf 155659)) (node (lf 15369281699) (lf 1294471) (lf 8560226103384309628990) (lf 15369281699)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491))) (node (node (lf 1384601) (lf 3244303) (lf 8191345243114743496726) (lf 1384601)) (node (lf 15906250917) (lf 1135009369739460666) (lf 15906250917) (lf 15906250917)) (node (lf 5302214667) (lf 1135024762163740750) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803303) (lf 1044959920871243838) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 3162431) (lf 140751447654432) (lf 1543675923)) (node (lf 3959840803) (lf 1144039658604183652) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 9372081032898448162936) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 1153012773467504652) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707979) (lf 3342697) (lf 1153025970023153712) (lf 50031738707979)) (node (lf 16711622825) (lf 1144034162723766362) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 7674701296663068655630) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 1153006177068728342) (lf 1335435)) (node (lf 127005338427555) (lf 1026916381478387758) (lf 8191291226307494019142) (lf 127005338427555)) (node (lf 15369609413) (lf 119858981978166) (lf 15369609413) (lf 15369609413)) (node (lf 128108474179749) (lf 96763667513392) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3162395) (lf 1153035864151556122) (lf 11476787339)) (node (lf 25841409253391) (lf 1105998) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1135043453861691470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 1044959921408114758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 3391821) (lf 8560118002699601379364) (lf 12013756563)) (node (lf 1499191) (lf 1135043454599921784) (lf 1499191) (lf 1499191)) (node (lf 14832787605) (lf 1022425976460066828) (lf 14832787605) (lf 14832787605)) (node (lf 1974385) (lf 8560226075896518934540) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 3506547) (lf 140749836877880) (lf 120409073901723)) (node (lf 1126004372998078634) (lf 1035923578652360750) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117012018962432152) (lf 124804904779802) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800679) (lf 1153049057485979662) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 188423) (lf 9408965512754617893054) (lf 7674584207470803320854) (lf 188423)) (node (lf 3825606697) (lf 425991) (lf 1153043565162250332) (lf 3825606697)) (node (lf 1035937878814244998) (lf 1080966172667134010) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288167) (lf 936849884207251512) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3260711) (lf 1044926379994693664) (lf 1171471)) (node (lf 131403384938639) (lf 1080983766396960858) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 138553095848026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 140752723869788) (lf 2056429) (lf 2056429))) (node (node (lf 118207768879251) (lf 3178841) (lf 1153040262869221412) (lf 118207768879251)) (node (lf 135802102669479) (lf 131951999451188) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854576788) (lf 124804099702798) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9445818464107210014928) (lf 675618013457858574) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122608365592731) (lf 3359103) (lf 882809985133166652) (lf 122608365592731)) (node (lf 1432213954964668462) (lf 138550143057966) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9224371956933029609626) (lf 124806381305888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 882786895388737556) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598033) (lf 3514795) (lf 882787994900594710) (lf 598033)) (node (lf 3154468875) (lf 1026920779659116598) (lf 3154468875) (lf 3154468875)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 118753900298300) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473615) (lf 3522871) (lf 114354578489376) (lf 3288473615)) (node (lf 1450159) (lf 16912449543) (lf 1450159) (lf 1450159)) (node (lf 62127843434513) (lf 138555109113976) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194637) (lf 1153002877862707212) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893719) (lf 3318163) (lf 1153030367398641702) (lf 5972893719)) (node (lf 31339772813353) (lf 1116994972773449786) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 1022413882368851988) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 7305658328797149446158) (lf 2007267) (lf 2007267))) (node (node (lf 1335331) (lf 95668115922990) (lf 972891874627551292) (lf 1335331)) (node (lf 140200551833759) (lf 639028) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 1022413883442593828) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 7674638249566820237332) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 548883) (lf 68726792364093) (lf 1153030366190682132) (lf 548883)) (node (lf 30239724216359) (lf 136350046150776) (lf 1153049060707205182) (lf 30239724216359)) (node (lf 1613893) (lf 1117019159478976564) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 3178773) (lf 84666422132762) (lf 1138699)) (node (lf 129754184630436) (lf 13691297868) (lf 129754184630436) (lf 129754184630436)) (node (lf 13758980235) (lf 1135026961187029070) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 1022431477776384068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3178821) (lf 1044957166320730144) (lf 1812127763)) (node (lf 12282388627) (lf 1080990363466727526) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1022398488668962828) (lf 1794259) (lf 1794259)) (node (lf 7449927759) (lf 1153022669072302092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1270064576834265098) (lf 3506539) (lf 1153030368069730352) (lf 1270064576834265098)) (node (lf 34638710399019) (lf 16644292728) (lf 34638710399019) (lf 34638710399019)) (node (lf 1549287205854838808) (lf 82470016352278) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 115457101795695841518534718) (lf 828744798566613014) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1080959577141149742) (lf 8191345269503022563398) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 138550679928886) (lf 56630151028807) (lf 56630151028807)) (node (lf 8707908163813707907236) (lf 1022425978875985968) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 792723697592205344) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 136348502523982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 126458199326806) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007725) (lf 1022435876628267088) (lf 1007725) (lf 1007725))) (node (node (lf 10182836929063844724740) (lf 3440975) (lf 1044925280483246116) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1144052852743716988) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836757) (lf 1130525561656688652) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510992432) (lf 1153042460281896972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832328845) (lf 3424633) (lf 8560172056890246201400) (lf 14832328845)) (node (lf 9224227823600260169882) (lf 102266258800686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 1022418280818081818) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1237127) (lf 17249067257) (lf 7674593214670058078230) (lf 1237127)) (node (lf 11879653543) (lf 125353386082356) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1022439173552586808) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593089371192508422) (lf 3457327) (lf 936845484885409824) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 15301927012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 126459138850916) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 639588115048153100) (lf 2056431) (lf 2056431))) (node (node (lf 118208171532435) (lf 3293529) (lf 6789194543922755797030) (lf 118208171532435)) (node (lf 100617327796375) (lf 918834390145531958) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721031) (lf 936826794463068174) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464106941382832) (lf 1153003977508569102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 122608365592719) (lf 3473791) (lf 999903577189630012) (lf 122608365592719)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605901) (lf 124807320944672) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466033208) (lf 1044916484389994516) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3211529) (lf 990874387568099350) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 1135007170716205110) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 117661435084876) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 124809468690492) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3277113) (lf 17180360736) (lf 5435957261)) (node (lf 16174686383) (lf 17046683655) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540187664) (lf 9298194966416557129828) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177957) (lf 1153003977374351372) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 3424613) (lf 1153035864956862502) (lf 3825475609)) (node (lf 66524279136281) (lf 1294414) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976631495) (lf 1022421578950361108) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 7674638246268285353998) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 100066162434102) (lf 999917870841004092) (lf 12013838499)) (node (lf 17248542905) (lf 14362001460) (lf 17248542905) (lf 17248542905)) (node (lf 69825364418639) (lf 1022421580024102948) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445854497302812360888) (lf 7674674278363839266836) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1204357) (lf 14020088513050138345532) (lf 8191345242015231868948) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 139648581034110) (lf 1153030369411907652) (lf 88858040197222780681601030)) (node (lf 11953940561512800755716) (lf 1144046255204073524) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069))) (node (node (lf 1812062219) (lf 3293461) (lf 8560027925209495666714) (lf 1812062219)) (node (lf 129754184581260) (lf 1035940073407561804) (lf 129754184581260) (lf 129754184581260)) (node (lf 1679437) (lf 16643981390) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1044959921273897028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570256915) (lf 3293509) (lf 1153012775078117412) (lf 5570256915)) (node (lf 33538930286629) (lf 1144040757645852677) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 936825693676208140) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698143899) (lf 3441009) (lf 1153040263674527792) (lf 14698143899)) (node (lf 34638576050203) (lf 1117018062517633124) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549304248486395928) (lf 1022425977131155478) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 303109) (lf 141304358887615) (lf 936831191234117654) (lf 303109)) (node (lf 1384489) (lf 1135002772669693998) (lf 1153040265822011472) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1044959919931719728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1207006482449645572) (lf 3195173) (lf 936838887815544864) (lf 1207006482449645572)) (node (lf 105015240155303) (lf 14362386518) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301325) (lf 139652339056726) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 140751447810128) (lf 909387) (lf 909387))) (node (node (lf 10268876947) (lf 3211601) (lf 7674728330355460833316) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 95668115456046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832672917) (lf 1022398488803180558) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363561) (lf 7010429358823966933006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14765211796) (lf 3219847) (lf 8560226100085774745656) (lf 14765211796)) (node (lf 1564735) (lf 11677581358) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1022425977399590938) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 1153003977911222292) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 204807) (lf 17249018097) (lf 8560081966206000955414) (lf 204807)) (node (lf 12416524453) (lf 139646903238708) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 125356808634426) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 104460248924220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6420178585566483398790) (lf 3244337) (lf 101159096746016) (lf 6420178585566483398790)) (node (lf 1450033) (lf 16107217008) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 139653278580836) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 1152999579327774732) (lf 1859755) (lf 1859755))) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 828753594928267302) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 1026920781202620470) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1044959917650018318) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 78069352366094) (lf 958515) (lf 958515))) (node (node (lf 999903581552459918) (lf 100064618266629) (lf 936856480001851452) (lf 999903581552459918)) (node (lf 12819226783) (lf 1035927976698888244) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 124808529051680) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456441) (lf 7231862348601457147924) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1646727) (lf 3326217) (lf 7674701301061115166742) (lf 1646727)) (node (lf 12550791339) (lf 12482723845) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 131955086458956) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 17181728828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3391803) (lf 891820483057057824) (lf 9731956877)) (node (lf 1974449) (lf 1080989263820882020) (lf 1974449) (lf 1974449)) (node (lf 131955422757064) (lf 9372063007504822370404) (lf 131955422757064) (lf 131955422757064)) (node (lf 16980484325) (lf 882782497342226444) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 3424615) (lf 1153049059096592422) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 138549069316174) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976533143) (lf 1022431474555158548) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 7674674275065304383502) (lf 2056403) (lf 2056403))) (node (node (lf 8338730055520019054755) (lf 102265185689658) (lf 140752253059132) (lf 8338730055520019054755)) (node (lf 17181425848) (lf 15301640244) (lf 17181425848) (lf 17181425848)) (node (lf 122610245099679) (lf 1022431475628900388) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445854496202495295672) (lf 936830091722719252) (lf 9445854496202495295672) (lf 9445854496202495295672)))))))
set_option maxRecDepth 524288 in
private def p39983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5a9d5c39127530bfc20253a7910626fc45253a5809e22940a453a38be617d46454ad395a62b5c04a48b991c607b44b788b8a74301dc103939f917e21da43dc87b0272266444e52e380ee4b8c4aa539d92a626c44a0430186020252460c9b111814e6e0818094a733061c04a4c8f8bea323a9cbc305060602529cac2f10e4a0b622a7c80b0bd649722a3c5470ee2153a9bec80f0b9e173436c937ca7274ddc2e886e70a4a148c13d939184ee00e29c7c413081a1512941c19d25054e3640687c30e4e21229a0c80907864d02936c80b0f4249b21d7c3af109125264dc894893271c4427586c9132613829c5c97112754e260c38263270f042404a4907922a241a9c2c2ef05a94e0e1778400a5fb0bbc16c49819346260297bc6c925fa240a4e7c80907864bda418c9cf11fa2014418876307454e0694389c0a6ff1cdc16f82d4a6fb1de4427537b8d9e1b2c1f786a8926727044e88932a5ff184497f53798f5e1c5441753778dba1e0c2e85375887619029b9c10101c14dc637c885d10494c9e21784cea4b311e404a5257892a145c2ef85d0876b204492b83b524b20c6418d9326a6df03340e0536d916222be4de88aea6d7079422e9369916e4d9e9718076a4af20443728283050a495a9b2c8b511eb26c447a536384c21aba4c9c993138a24d29b0c95711f325bc47c43af8ef60eba9afc70f105d4d763928754932b2654364535b8e46211a9acc72505a94c963e28846938720443c3831906364c942e9486d90da270a9abc4eb0e714c3640384870dea4c32439c8731382206a9aac81104fe0f4c1d9535384fe1b9a9a8c42f098d0f960ce83e4a69f1dcc3c38548a6931c249a4534d8b1e15229a5c2792693033414d495b93a2256a41ac80510694d1e3d085eb104d4d1638d8834a6871c8c42653418f6620ca972c07725ca0e0a99fc12902c94c6e13c819d10224c6a978c36d25e10f96408831307ca0ec299ec5190a3600e299dc81107d2213a2c5c7cd02b60daa2c2c58b0ef2161299cc71d100a1ecc1e38830a66f20143d787151061191e3088646a66b2144424533387da2122998c25b04aa18d2997c6190c3a08da4c8c87313221b224b1c6c9138227444c8486f90de258a996c81107694cae37a85d70eb94ca6991831b102206841da475d8bea20142828819138221cc4ad89cf24f114162fa848d0e3620143ad875d105e14142dc495d938a2572993c49b264b126401c5323892e124c01c532189d612ba282c50512b94be638492f8a63f4c0c4ea531d8c36187401c531b87aa0eca98cc51d0bfe174a98bc7b10bee20ba98ac9c91263268c49853138e6e4c464e189c513394c3e92f899aa61b274c436895d139e21cc4e085d710321d742dc530b8e1e4c264028830a60f185c38192b8a60b4bb44e748d98db61b2c14b487190e22362981c9b912fd4c0613682b4a4cb499436452ff8876191a4a5c9811346252a97ec9a313294bee17f8296a5f3033414e52f7861a0e8a97ac26d061a0eaa979c51d0f9a17fc0ad858c905f201441752f185be0ff2977c95b25db27444e048d79346235a975c059046a1ca494f52e98f820e243fd52e7870201dc972c8f725c7266443d52e1862e1e2409683648c97103422742c380b2192c1618236a5bf011c12a81f304254b7602c8257057e08d209bc171022204dc0f392db91324b664df88b2832f14742e64195832e003c0ca52d781e6078a093c127024a1e2296ac06d00ce026c05d52558f964952969c46f0a0515b63bd87870b05159e2b3856d0f114b4696890d304a6436a968c24f04a24392967c04503060252966c65108e64aaa965c6190ca61b9a960c05b25814b2602c827504ee08da963d2b90dce203c0d852bfa57e440c230910ca1ff43fc22d8459220143fe882846121fd4b166ed845b1bbd4b0e961910708b2440a961c45f08ca43fa960c41108994afe234846522014af69298453257711b423784c6a573204413c86e6a56f061c23f92b2a56b090c12890cea557016495552b380b2096404a52b1849e0df2957c1b31f994ab6008800104960812955c239006e1142954c46f0a0d4a9e02d847301294a9688d8733221d445e88b884122354a8e30c880d0f861e22950c47d0fde1d1c35748bf937e22fa94fc25500b207cc11c529d857e4a6e02c82570475248e4de8922a53320343dd92978e560f84424529590161bfc3cf8824a5270e3c1c88094a52311f404a528f8d6a1aec3b483a3135626e4480528d87aa4a12945c7bf0b4e160a944c51d101e174c24c844ea50f274447e51cf900a0c343d983ab24ea20c2282c86d13a513fe27f808d0a093c668e78f1909464742942c811250709e41d9526b901649aa940c6170c6549fe45389b1111d49f63e68788a4f7056c0ee5279900a1c6c246882f0ec216e293bc4770fe949c630b842f0c7523fe4029276874f2014938887313820e9c47f886d13a649de41988350eb61acc40d43a7874a1d7c1d3527593a649ce4e288fea4e3201447e89cf074a1d8c419526f86160e8a936c5eb104549ae2f5882a874f0e9c35d881aa4d320441d7526788f21aba932c9c51325498e3c686f51035498618683a8a4bf27444e7525d8f4220aa92dc86f13b149662e887870769495e2e885230a4a00e292ac6190e5208cc32f525388221152354c7c7109d1a9e35380930d51) (ReplayFast.packedGroup 6 0x4c664079318832f203c0cb52cd84b64b32950c26725414a5e4069296846b016411a423780b208da11cc059047108f602c823c88a3016c228445580b61152227c05b089d113602d844c88a7016c229525380b6494a425c80d109521264068848909b20344264847901a211a427c80d109d1aa640686a88477016411d45cf901e173a2e6c80f0b99174e40785d28b97203c2e545d1901e1742413c80b104d07fe30e81fe882b186c20a40e380aa038a073c05501cd197e30c865e82bf015c0af416180ae05820b2c05702c9058e02b816281cb015407240df80aa037a070c05501c1057602b815c8c6b185c31a46398c2e18e232ec6190cb9196e30c865a8cb3186432c46578c32195a109c047042510c60248430876320441d843b390220eca31bc6170c6d18ee30b863a9057202c4154829901620a2412c80b1049208e4058822a7d701549f553e990064fa266ac80319a9495e4079256a413011c9044e2b8dee38aa9bbc80f26ed4cbe02c932ea533215c94c53f791f20e02431c86300354fd606f80af27e702c437353f188a2186c20987888a431b7c14282830f12147e28f852100714fbe1b181d506cd496e38a86429277496c49d53eb82064faa9f6c411089d4fae05880e0a7d3201c4048c5ca7cf1e6c9f2c6990fe93356403880519a94f8e02d8584a7c3187436f821305314f7e307861119ed0e363ce85ad0ff10e2e1c6838aa4ef32842fb8cbc8c671e6c93b8632a7bb1efc3ce85a30ff14f6e28a854a8fff32842fa8cce8ffb1ff43b587fea7b311c423b8414a7af1e7428b8788a41b4f540198129046e0daa1c5c38b0129482603e802904253cfe79f900709ae40127c9cf93241a135c90453d580ae01641b553d38f3a16ac3fa53d18f820e340a8836490e7200c43953cf87b2100a9e5c6110e321edc9e553c984da4f229d4c7c127514f261e293c8a79b0db4193539f85fe4e7a9e5c21d0c854f2638e8831900620c29e3c7710ad21fe29e2c7930de2206e401881aa7871eec9d9481d90062072937c26d24dd4f0616f82b4a77f1a3c976c7210ea120c640d92ed106124e64d1893891fb17cc417487390e623f29dec31d0f114eee404826d07820e8a9dcc2ff053d4ede46b8902a76b090471343b7857a0b141db4e3d80ee38f406053b38e4621229d4c38907b60d8a9cfc38907b6100a96cc7210cb13b4e301935a9d93145c2f0854c9d871c9417b87509d470bfc7514eb587121f043fb4e2b8c2e38aa751c043008e0a7a4bfc97f137224da715c79b0d3218ca36bc6d70086011c9d486e31c561d2c14c4e5d8b46160a4bcc9a312f138ae36b804300921b842658a97008601247618ea3094634f2445c04d137a222c06b4dad916e07aa6c2c7150c8121e64d8887900ed2a164a281e5122622ea400c077273e08123bfc9771372271a3b6c17f01291b5e9d488010efe1b5c3aa8a85101e20343ba876d060a4e5c9498d850ff1323e15f8236954f253c451c9bd11451dfe02a805b191e1fcc6d68aa70efd26a64e289a90ed12a9e7618eb509ae358a3bfc77f00ae016c3ba8589154e3b242ad8eb49b5b015c6d64c8f80b2015c3c0877506ce29b46d68c8f066a3972647c0591c5528a626b855b154d20069d48a8510021dd43b68c8f0ff21d2c514929290f721ec03b4cb183ca295e65888a694533b24721877f0eea1b8c36b805700aa016402d8dad1ac638ac16b8eb50b120aa42ad8a2894a7254444cc9bf113120065428a532752295c647874b0d1e19843e7807901d2041c08188009d27175c6424e5986160ca2712c4630b3d20063c986f10c1e20047218ec91bd634f46b18179007602640268e25103227244d189790c4a188c124846300ee02ec71eccb510ed389676481790efe1db42ea85450c963ad422e8cc50b3d379645a81ec991f168c407880d191d36a608781489b0b16a4647c6051da620346478cb39966328c2f88cbe996717cc2fa8c88991f203c4068ba799a22e2664885f71965295e9d4868f0d4a2a1436b82ff0eaa295c3ba876d0ff21b5c371880d101e2bc4749877f174e0f641ef8c8f05ae08e401b8033089e182c5c48d3783020572647c2a10eea1db43fc880f101a1cbc3e78103059a02540b385a9030218246478e591c7a36a46f28e25049e03e419a82eb070223d446f4ba78eea1db43fc8af1179e2e9c081809502ce16a40c28c8f0206203c40680e30a02181404b80a5093e38f46f28d851a6e03e401e80bd1d5b078c441d2d911052e9e7498af1174e38ac6b182a91c852e9e407880d0efe1dd411d8359046e0f6c01b860b089e2e265c4858d191d2e26407880d0efe1dd4305844f0b1a3ab45c48ba708762dfa749ce93077e100a52bd3a905fe1a94529861f150a1b8c52b92930052084c14b4a578dae1d543718a56a7632754475c9b911d54ebe3cb89ab937226ac3b449539362254a9d6c8b1275726f44454cc583ca254c658c9b11169323e407880d191e335465885f11989252e3da85631296190249fc93f196b26fc4414c8f996a17cc6474cb5996a17dc64b53a98dae2a1a529c6d714a61a64543c2ff0ea1294e5298a858eea1b5c3b686a30e9e11ec3fa4a53a7524eac54293ad10223a041828a52950b4ea437186d710221d5466e8e8114a6295e083829a94a7295c9498a850772294a52bca870772295a9d6cb091616)) (q (ReplayFast.packedGroup 6 0x49f2a6ac13b29a7226445254d18e3a20daa67c24d26cd53363c6881c87630c4c1e883b0a9970f5c1d883b30ef61b6c42454c9910e2272290c52124d1531e119836aa98b1bd440f54c38252057aa60c309067552fe3d3949aa97b1c1c41254bb86260f4493454b9861226aaa5bc6c7075552d61dc89aea9671f8c32b54b187120ffa4d8c7c70e5626c2a57c7a9135552b618a8236a9570e249ee54a98d762082a53c2750535529613a82d8a94709d437354a181e60302a4fc79d07121fe2a4ec48d0e3e139aa4dc819260a20caa24c79b2891526633093caa92f1bd463f549590ae524e3dd884aa923029401c546d8e5651b2a47c7bd0cbd12c620b84b09a171ecc3d68d0aa8331bd4a0c548d82fa0572a45d31f279552260668709290f09d4177829aa90b21f44e054838eca263a9b4d36903c55206372829aa8ff06040b1547d84b208eaa3dc1fd007151e63d1846d086151de2a485470f4610c2a3ac0890a1151ce3e2884ea84350844275471826a06eaa37c3f9109d51b61f0884ea8d7226443a54698e0618eaa33c49528b1519613c9268a8c712542f285d0a8c3274c4368818a8bf1bc43c98818a8931ef4a2453f98d164fe2a2ec7c30e4e211a13fc3d304fd516e1318392a8b31c2406684cca8af19843fa54558cc210cc32b54498d16195c32e86cb0e524cc4a248234a8a7163c3e954518a2e1512a27d305103551360d483b4a897040c16c544983e618d2a23c40d08990e9640d93810749511639387c308e211fc32b54438e4e1f0c32f865704b61ac2a20c5150a8950fe2c4803302b950f6887910909ae3d9aa1dc25b046950e64ae85b8a86f10644898076a86b25ec4d95433a22244242ad90468c671a7c31954319352274a3b4c86f0ed150be05680dea85b1e742d587f8a85721b44da542984ce1aaaa13c78f0cca1f52a12c2792659508e13386aea8431b6c1d9495f85b20b6c13e82388ac7158c4a4895e91c7238c43b427f84fe49a2073c0ad01cd4fe638093f8a83f10bc2f48544a83b446c88887d121cd506e43b88e305d550669778820a82f17842e5541584a609144de541390ca2232a08c8a310d5503e3d19280a6a31c049a8540d815a4d2aa05c0ad01c1502639582f58f76211a179c2f505e60252a03c5df280b145c2e5540387c25006395884ca7ff0c2c1d553fd8dea20629fdc7010f464fe62179280a7eb1f1494b53ed8f1a4f8637a85d727264bbc40c53d7820603929e3c93912c14ee62b585ae90471c142f68822a72714342eb9375890e16e299ac2650d554cce24685b8a5eb0bf417c8094a57b04a40ae528f90ee238c176528984da0eaa93cc2650d5d24de49b89490ac549be08080e4a2f345e431f9234a4c31034228525ba4ca25f271ec03b1c79483640793929327120c4c951cf80aa4fd2769c61727c136a618b920c929718444a546b78d6e4a3a319c6170c6536163da9374875f20341d74c8f80b64af24e8c05b251127162fa9278937f0f0c8e749bd8c22496a4dcc779278d26de40793d69363203499943b790220eda4d7c80924dd26b60278da8934f18446c249a3901a3b4a4d0c6fd2771266602c8c8e932f203499a499587824bd24c5c47b0a01191630886448c47183c31146418c221902103c03f040d082601f8208840b00fc102441b8082106a20cc04108311076020841c817f00ec05f40bb807602ea05ec03b0179030601d80c08297013c0a54149809e05220a6c04f0299051e0278146827700f409d40d5809a035206bc04d01ad036602680d884430144110422380a2088a10fc051043d089e0288226827b00f409e441f8082107a105c03f041508960288224827300f409c49899012498221fc053087d11060298440887b014c21e444580a61112221c053088520ce40288328c871844321492f938a24ba4bac9c512e921f64e8887c92f727444bd48679332219a48ec9991239233e4cc88ce9187266446148879332221a4b8c999131523864cc88e09123266444849439332250a494c9991251249e4d88988923726c448d48cd93622332453c9b1114d226e4d8889a922b26c449348ef922a23ba4a6c9711299263e4d18994931b268c4d04977937226da472c9b911c924864dc89769227244c490496f9226263a4acc91312b125164898944925b244c496496d92de2632486c96f1219238e4b788e291a325bc46848c592de2312432c9bf10c925a64df8968923326fc48c4909937e2422289c9bd0a25218e4de8862928f26f44b6490f937a243a464c9bd11911da64d7876890ff26b43b4487d934e1da2364c9970d91144e4a3851280ef21fc03b487790fa01da43ac87700ed21ae43a8076803721ac00d486790ce006a434c86900352196432801aa68b20149a243a390120e8a1d5c80907550e9640483a4875320241d4481990062062410c8031041207e401881ea4c7200c9314837900a20da2ddc8070b7516fe40385be8b73201c2dc45bd900e16f2312c60f0c49189e3078626a7b3016c9f653c38c364f6269bc0571a6d4ece40693c2a6e720349d9534b80aa4dca96cc61925b1202e384934a8daf202c36b528390224a0a9cac27527294d0e4069342a6e3202c9b8535b901a4d6a992c80d26490b0e12b82c2a5d70954975525d901649729a3c80b268d4cc630b93308c97016c325533f80ae4cfa98bc71b262d) (q (ReplayFast.packedGroup 6 0x19447d7963106ae1e24aa0852b14a92c160298f9f00a23dd420986511f5e19546b18d610ee61e743d1958b25be3e047b696351f4e550429e8a559f3a58a47a3441380a23dd40298f9f00ae358c6b0841306be0d5c1a68f8114aa15cca9293dd1f4e1e8c96f942d1eda58d47d74a559f0201447ba80531f3e49847ce8b050f3a1e8c96f8f6d285a3ebcb1a86211f4e295429e9632a85b096cb1b4b0580a63e7c9308f8100a23dd46b193f108e211cca168fa7160a58e696f96258e064a02582cfaf1f3a3db431c8b04882701447ba80531f3e358c6b09625047200cc0fd96392a4a104c0b0563980a63e7c0288f752c4a08e401996311f4e4a7c7b6879d0f46562c7c096351f5e58de23986acac6b1e8c3ce8b050fa23e7452d85432c670c8c7a35631830215cc0b0562580a23dd494f8f6d00a63e7c049808f2c4a3e9c2b98451006a0582b12c0511eea09647c0825b1f5e023c2c787d10ffa296c1918f47024258947b3562f80be018c0c0859f1f4d58b60298f9f00be018c2a885730b363e9a582c7d10c422c12b15c91d12a958a6191862114a954962bd85810f114aae0f588b3113204ea209c091011e1144955841306be5492b13c259047158960298f9f00ba017c03181610aa215cc0f18fa7116a588e4a9859690471e84411428386320a0c934543b8cbe50ec32b56218c760984940561f8e120a72ae7c78f2b9d52ce3de94b30f1158760848400ac3706a42f283b493871e1c4e156198a1a16fab0bc7b32611570eae189b2ac2b073c30556138a96130c2a456118f820d92a0cd3930bae50623acd44f105d1d5e3ac86cb0ead006e489801a9b0b18446c2560fa5de16f2b06c81925de4ccab05c8571091582640c942b0fa5581e32087d30866163c2c15605806608d29d0c24d2741580e2fe884eac0305fc0b155ff92f62702afec9c9131a1cd24e1c5d30936270a47ec7b111f957ee33a87d2abf30c7c312493392662062afbc9d512ee1f4a938c7a324e157d64288824abe703d417280bb196a2372af8d5cd0fa557be98486c1074557b63ea95eb92ee267aaf4c6890e421d3aaf3c723264957964c7887ea9bf537c98455e3861221f2af0c4790861577e34587faabbb10ec98b85f713ae24e4270494b8876252aaedc66105be1cdaaecc7cb0f11575e0f98234ab771c3c3d386752b764c22ae3d5c713ad57564ba899ca9eb53d44ea55d388fa141aae8c5150b5d573e33a8622ab9b25d44da55cba4be4c22ae4c6630c45571e4c68736ab8b15143bc87faab87497c41755c18f2a0ee440d55bf885e1532adec51d28c556ee987873491df4f2c10e898511de0cfaadcc15f07de05823eec7e70fba1e22adbc2b3043d56d607681e2ab670c8c10247e182fe1fcc3f587e10cb20d34ad8c1612b5f04b40958788ab5b24b444a55ab84fa08bcad4c72905a9569eac3886aab4b06042b9815eab47043c09d548f8d961b6426544d18d56523c35844c989a21b442644a8581f62a1427a55a186320a0c996559f827656761be959b91f2227aaccc8c5123d565e31f8220ab2b00dc21887a32b27083cac8c7030c69563e07d8de4ab1b001c05e558b82fe09641a68392ab1318fc1108443125a234aac3c8a3028d561601d80f710d5560e31484bb08615606324844e8ae319342b88450aaff03cc01d804f021e21eaa9ec267030e1fcca9e47458da61b9426647418e8a1d04373557d80ea01c40368cc5998a165aabdc6f70d5955e649688acaaef1c9c42753a180a200fc0f893a10442232445e886b0cee081aa9dd53b117955d620c957392262222ab8c6af2adf023c2d7556d8a4e1e22ab5c1090a1155a604485aea2f345e49255567897e1422ab2c1070a0d558e0a38015043d55863ce87f6aabf145c2f0955d833e1732a33c5e528cd556e2398452a80f1254a0355598ed61de42a455578e560fc442655558d961b6426654a38e12528aaa9c91311414e8601f866d0cc64e82aa8c0930116141aaa7c7f30d5d55360dc829ca6271bb4989554b88be21e2aa4c7cb0e5208cc32c55478da21b9414b4369896a1304373436186d21dec1b0554582ea043c2ad814aaa8707c4035806d11a223e4462822306fe199410455418a5214e43c4553f930221faa9ec315072554ee4648220aa7304bc3c45537806a1132a9ac10f027154ce0fb8212aa6318b4109552f8c5e1ac2a96c13b2a57003c05d552380e601bc00880152a4554a62b99446aa4f0d441a28788aa4b0d5c3c455238176532409c5521822204e2a8fc57f089954761919510aa37229444c8138aa3310c4a8bc44f0d12140aa8ac00f0179544e0878139112e228c4d6551180e601d4104950faa1604f2a86c8c91179542e462889eaa130cd40f88222aa070264a815507996a2232a82c7030dce0a2c31a54d38276534c0a4550381ae223465a80bcaa03029407f80e0a9ff1e143bb8366a9fb4c24a7dd275074553e612e8212a6274c4c40c54f78f820d8a92cc04924b153d64bb87d4a9e71acc98454f18efe188a3b1c763074553be08b8146a9db03bc07690d6a9d7027c06b4f5b81f603c47ad4fdf807a010401f8fdea9d3119c75e54e79d4e387c31f8ec6a9cb0d240b154e38f5e4cdc98f89a6856f09b415b526188da4982a70c2770dcd537e4bb89d4a9bb07c410254db9b0e0c9470354d98bd21522a6bc8110626) (ReplayFast.packedGroup 6 0x27cb83578f82d65c8ab31d66319c15e360299368af17074ca805789925a01dabc3c46526d15e1639784feaf0700d4bc1464d8206038214fc64d089d0a5614a86d3053d5e0e2b9844caf0300ccbbfc62f04255df60a5977baaf2110248ec4092a8a247420e55d9806608d411b83172bb15de631786acac5758ac2cb5777830e1fcc1c956f588825bd420e57758ca208e2bb9c6512ee311cc227576f88de1132bb6d62504255dae239844caed312f4280576781ee128c05e5765813602f2bb1c1712e755d8625096f6aebf116c21e575d8b662e32badc16b2eb332c40a4575784ce0252baac5e12ea7145c2e856a5828e0e0447c88aaaa3705a4a8d96a4aea31364a81574f81325d3607580d6ae971a6437b8750ae935cb4b9e5747ab5e057a9b2c1e326ca0e02ba2c8992e795d0e0c392b2ae830d541ae8788a76721549d9573f88e21132b9ec8b303d95cee08796c8ae73128420c5737838a530ab9ac55f08790d2e09081d102bd0d061a583410f110f9ea8083e72cf55cce13092a6ae5b32d448c972cae631f1c4254a1f8a2e173250eca1f143a0252b97d52702c15cb62548419002602f2b95c0532a955ca600f802701295c9e0fb831cae2700740128094ab370724b89552d996a54b2958c17306424ac4acd813cae4b12a405e5723809e4da2b90c40f08615c7e4d4897d0c8d5c7623d856b08995c6e0298409286d548e03a9523040e23044618885113a5c6605d800f02715c5e13386ac998f31ec66385d719b95c560b89520815702a405586e6ae2715bca615711807a07b445988b511325c3e43c800902714d869b08382ae1b18bc218570b89b2035a7aec0fb01e23d72b84c2b301a95c1e26b80d6ae0b0d6496e487b807a21eab81c03d02ea119c43d5701881218fc21f56ff839650bab7ec7a1104d530e0c094c2adf714542c656f988f61422b7bc459081210f420c96f592322492b79c3ef07e208d2163c78d10350af615e82c70dcd5bc60e494c2addf156c0a456ed82220c8c09d56eb811e024432886aeaa5f11e4a97462d8c5a4b7ab74c1810ade057ab73c0512dcb21dcb71c8f906f95b864688222a99f00fc0b7804f08d6533ab6fc16b022e32c40a34a5382ea04e452985968af315e4096815eadbb04a469b56db84960ccc1be56d988a61154046803101c55b5e12081f104115b5628a85a30f3a152ab69c1692a255b464949367000a10f2b67c0f926d15b3628385010df6133ab65c0af057a038ab64c1e525b604e2b63c46d288d4a460849290ad8b0b0411b802f01c55b0e020846326cd5b0604f80d4a39f075c8e756bf9ada18fc6bd56bd8ab636aab5dc62512ea25f2b2dc7332cb55ae6056931cad5f1b7cb5756b780ae0164a7f56b580ae04a498e819b02b95aceb468df11c8e0c946b856b181da3562b57c29d2d1e0a6ab56c7331bbd5aae6b481751bc149ae383876f24d55aa6190817302755a9e0b496a5821e051ab44c6170c3230366058c0f0cd63032b42d6851d3e118475e53b5ad124ed470356a3802a0812b50c32529b95a7e3a486a6ad3b05e40b88d80ad37185c96f5699913a04e2b4bc0ff014a037ab4ac04700860a72b49c0f32d23026c05d568f8c2e1874a7c4c1d81fa03bc6ac4c17983a305ab46d68d1aea0c7c6b5568d86420c8c6fa568b9c260c846b65689849a091c6f65687808200fc6fc568588d2119474b568383e22002b3fd67f10e95a0607980fb1a6154b644c952cacff226409e567d807a01046bc4cab9956360ab3dc0a501c557aeaf58736a8371ccca0d5679acf238fc1218e26acf309441238e0caca311c4b28567791520522655c6191b0e35fc6b78d6d0e6635ec26a863f195559d649884aeab771bacadd4aa782922a9c2cb4c1d8cc63072b39c665182959c60759366acdf4eac06a566d81e659ae04d96699d5a02eab33c6170c3a3b12b32d66319ae19d467056638cca19ac66c56618c423762b2fc16b0291247648e88a8acbb014c0278d9eacb703e494756598eee1e0c30c861b089e1622b2bc6170c3a0984109565584c20a62b29c96d10ed594630c861b0ad61142a0dc2a92835593e25c964d88ea10c217dc2fb04ce1d42b25c3351b1958be022962eac931ddc3c286190c3a0d941b383eb046d591e33196459c0e361c1918e5aac87180c23d95690a0d590623a8107097a1422b1fc6170c322b6c56b866315c1559e0839566ac7b4b7c16a563b820e1402b1bc8c910d558d62fb8b769d8b097c1094b89905a32cc5c44eab9ba2372c1918d689b4f3aac762855b1b4d58be09180a7263958b630b86190122023c3555629999a18045cb52e388fa1d2c6b1c1090a0d2c160d381a30071296e38787a7261129562f98c5280bf013c02f8f568fc34b8c2cb465587024d842cd44138d961b4c16c40639252255202fcd631ac2014c0288f9f1eea104c32886530caa2c1402f87f50fee15cc3f0405f9ac2358c0288f7500a63e7c2098655160a56bc3288a5500be3e9cb1883572a82589202fca550c3e01447ba958b1f0235846b180531f3e104c32a8b052b5e19447d7863d00be018c03087d10d0a25bc4b888fb12aa58b4b178161065e0e0252ac0511eea562c7c080531f3e104c3288faf25be3db452a8fa70fa2296ca92c31f1f1950b60fd831c94ab01447ba92df1eda35846b180531f3e104c32a8b052b5e)))) (q (q (ReplayFast.packedGroup 6 0x55ce07b84a32ae55c761a883930f7e0582ab9c41f2ae60302298c5310a861e22b8cc5572e32018e0318596ae33155c26a843cad971f441c0552383a64f5aa8cc04f02de21e2a8bc2470c4254460f88206aa1f1e6c31a54e18202038cb6593f2a8f701d403680c12ae6106aa3cc281059e4fcaa23c10328170734a055077822205d409c502984a605ec43c4fb58dfa1d4a6cdc17b0fa2167a006c041123621e40068418853f220c96b40a9853e40a4054906f08b241c4231907508ca41ec230907308ae366ca238fb5008a06d40c29479015241bca238fb51b363bd414f9029036a41dc254846120e601cc037810320723d3c75697a0a8f3016c04a85072d9a1a4c9ec544780e601bca2388b303c640e2a23cd9b1dea01cc0378cb511325c62948c3230279366e054906f08c241cc08384651b3641ea445c8b1001e222a82dc4a92a050a7e22b80a920de1184839846520f60a7c054906f08c241cc083905b1f6a062c2319075252214dc83b52918baa07028e7c2a92d81416e088807300de5b2481c4d9b88ae0a7e82d8506818f510c35340a9815241c422f907b08ba41d403980750a763ed414f904d018e099c12d906320aa0c8ca8794dc818f02a4838845d20ea14ec7da829f209a117c83d845b20e6031c30f8d9b20b71d1c83e4d9b815241c422d907300e601bcb2095231de9031e054907108ba41d422f907b08b641cc22b80c68ae300ac21844bb85da238445b429f815241c422f907b08b641cc22e907508ae18bc13080c7a0fa1d1c3f686b081530a7c054907b08d65442054c0a9081a115c25d8457018e103405495832b02366c6cc857129c1221e08180e2818f115c20680a9018e12ee77a8107097a5462063c457081a02a4ac19581053e40a4063904d009201bc03a8d9b1b32026c2b886e70976127c44380bd1f6a221446694470c9618f43e4865120aa07c411082a125c6416ca3d82a71e9e41b4298853b0206473c2c345c584ca4a4225dc40d08ae10c425d80a88ae302a4206845709665c8425dd517020640e4bee8f4e853f02a4206805b0092115c6cd8d9909763ed4091853b20ea11ac83d95812b060a7c2988571007202ce05a80b30dcd15c6206845708621e8c054907508d641ecac195811b36366401794790f1207f43739447093a17242c3429f88ae10340548d991b3614ec83a846b20f6560cac0812300b6012425986e7016600e40fe85430a620a7c3c444bb8ae212ec83d846b2fc241d225dc571026a02a425d85c52a7b12e40e145c58b8a366c22b840d015256046cc95830dce012402d80b3007207f421887a328f21e2429681c2a8f3115c14f45c58152103422b84b3016a511cbf0849d0a2a1714a3c44bb88ae103405495810ae23bd40248d9b1b3200cca9e849f110e12cc25d86e6910f016c039806f2fbe227444380c0aa7b15c477a80c7209a1034039806f08ae10c430f95228c631d2c93c45718152031c2068457020e12f421887030f46545c31a40a9818e4134206805b0092115c6cd8d9920e6119c234907520f615c405484310a76550430f8fb52a7a04bcb8e8ef5014e18c401c571d9b3641cc2339075081a115c234907b0ae2366405495412a7a04bc29990770a763ed421886290c3e031c826805b009201bc2528631007202d405680b31e9e1b9cba8864920f215ac930553da0e6119ca88d0750a7614cc0df463183de54f4a88832320c502a6206845720e6119c83a846920f614e42b880491b3636643188533096e131429d9541015204c40df547b80ea115c15482210c7a113a054c05b2e3a02a4a3d571dab021b9a318d07308ce41d4299907308ce41d429d81c2818f103402d804908ae366c6cc80c70c6241cc233846920ea41ecb8682610ae2550429981f72f0255543a293230e121b9a318c0c708ae511c32585150f9218c4b8e97e10b0d18c622b94470c961f2420686311b363664259842f2fca41ec23590752a824b7ca9992d92aa15f9613086490dce5f8e0fa82128c6312ec3188430afc314ec29981c2818f115c0639073020e5da2063c40d00b6012422b8d9b1b32119c234907520f65c3413085712f0255040fb80c700715f7ea908139205204340598038ae3b115c206971d2e1a41d4235907aafbb0264039806f2cd15f6e4598cb501755f660818500aab31bec3735479aab215242a394790b115f5e37a84870bae12aabeac461094258aeb158418afa71f149b9535b90aa4d6abe8c72b07e22122be7d42525725f360d281a126395f2e24184aa971f1dc43bc87f8937316143df89b90b052e2e237844e97032e2c5c085f1171d5f269d588a301ae55a6007814685b70234ab442d385b61b6c16957c796ee180c64457c586260f44a3257c3841e07fabe0d31d0f3a10343c4831900715efe24a8c82af7b27244bc8626ab931bacae445798af25bc42e857bb8a3a17f42e557b98ee60d92bdbc6ed2b815ed63c68758af6709b44df57b18e42195abd7c6011095546e087951aaf5b118420484d52e695eae0b49534af5321649b957a782fe0d240ae459d92aa1672a9cc6f70c6904c60989538af4b1294bd0c0992f41166e3e8859aaf471a9c938c70124e15e8607580bcaf3f1024baf579d89aa5d7abcdc1f1043d5e66020846126cd5e5e076975a803f009c00f818508f60252bcacead01795e4e2388094af23) (q (ReplayFast.packedGroup 6 0x4c22b1ad6351705572e38e98d8a86b572c4e049bd8cca509ca1a89bcb1b707840ee80ad01c5636638d8bbe939b27344d758d797362e342fa8b76b01b1c94c0658d5acf6076ac69c611091a61c29a9c80d0e564d4ac68c6013185633e3e383ef2f5d6336301884ab197067430345fd8bfa4c92c64c3ef0f8e212299dc7c50c064ceac63c2f1318b09d49a458c387de1aa2c60c6f518f562fe0ec884103b562f6c20943ab177616c26755e38f5a578ac5cc7270cad61d6c3a8148a74b21940b493a4b1631f143958603316162de02480470c7562d63e28582a5070fa494158b38e5662c61f8884eb15f3bf487784a321d562b63e890f4b1571a24aa454af8c2252baaedc89b12811d9e36e87888d8b1b143b383a2845f08bcaed58a988d221e2c53c661082e4a02c52c46909e9628e3de8656b14305dc9b4589f8ee61dec3fd589d8e3e263a9bec19f26f9626e46788b6b133016402d865eb12f1b9414c5895afba28bac49c21f119e22a2c26c70d30996246269898eb11f024c11b44af890e12ba49fc93f09e96236386866b0f52190ac45c4e928b1622627980f30e721afc257588781ae4eb69d681e4af2b026c0799794b10b044409d52ab822205c495558838cd61ea43ea58818e221cdac31c61130c5607e18a981ea77b00d401b93bcaf9713acbe5587f87d6531ac3ec151031161ee4c08d84b0f3036c0855877819a1d149a4587590ce22a2c39c6110e2e263ac38c717132161be18b80388cbb1f2c32e586d8e2261a2c35c34705b161a62758734b0cf573cc32d5d50e69618e3da89aaabd71bac33a95eb0f2d21a64628868b0c31c9c3e18658b0bf083c14b558f90f2563ac2ec0c30381616e36886e505396166023804305290fb639583ed0d51615e10a8658990f1bbc3758c86b0ab00d40d85853826206c2a5cc7ad29714b663e492d8b0a304a4bd3584f881e12729abc71126ad613633587369a0b19d4682584b8dd619d4ae79849abaa1cdac23c6cb0db2131ac22c417098d610e33082010c69610602d844b007160fe12c8236b07b198c684497b92f6266ac1dc18102bd56a611995a8a98f1f2ca6358398cd633e2c1bd43b0db21052c1ac05700aa0782c19c56d1a6e1632c18d6210d5e4a02998d331046d60be3d4870d0cd6190ca1a87d4b05b13242668049264560ae31a92670c7550e647e850d0be650e44e9582985fe609e37e875491db09b4186821d06720ad446b88ecb04b05fc0af55db8e520b54aed8658b04704840af58218e4a0bc437e8751052e198410085ceb03f09f411681feb03b1b0498445cf8de21e4c31245258a462c142e685cf0a4a126c01c4231846207fa291c5230932172ac0dc495019a1c2426758198dd619d44bc898d2b9e128439a58178cea6056a7a8a5a932f1be44cb876b1049571e38786eb14b619d4ae358138cca4f2a9bfc7292a9208cc330937eb0231c9413a82f10dfa0b54c07d2df052d5fc64e086c12fe1603613a86fd0dcd602e92a976b2a911e5e3cb86752ffd53e6384961f29f20a6ac04c829104e600e365876b109157b6af68736ad771bac33196bb3005513ea279308b00f1bb43ca87a714b619d44eb89d513a625e44bb886d0c4a1f5418f881ab00b57049c094b4b007198c9e5580187be1002bffc3730f5a1f52b8fc6112e3d5c460b897108cab05ec32a452190221482a0fc7a3283d02d637080b4a8c31bb4a3053918dda4e42b15c4632c555ff612596e2aff705e4662571b88b25c6aa59c61929655b4602996d0aff305c4b64559f82e6567aac4c45f2b11541630b9504a7e3016c9f849938dde264aab9c4612ae55b2e0bd96caa05311ac814505b81d6416abcbc1172f2d5d6e08b975aadb705acb6d55d9a65e576248ec45d12395ed63d397b4ae5b03ccb9657f782d6079252aca5518b155fe0b5957eafeb05dcada55dd8e365772ab8c47f2ae123be3db88eeafe711d42804ed38d9a3b4a09bc03d026d585e38796168b3306042cc571d82fe5c726cdc46b1b354a460b99290addb05ccb76579181e25e42b83c0f12e0d5c2e078970aae031194b8056ef82de5bbab50c2412d415b1608096c485f71bf417d57e982e204e2a81c0eb2a05565e1239596ab67092cad9554f84ce553aa13c7a9284d527e3e0949eafcb1f0cbf4577f83025f92ba8c2612ea15dde130977eab0711f4ac1463188fa18c2a98c2612a610f9e07f83e6869705f41a5552f84c254babbac2672eed5c3623c970cad5f096cbba54dd84825372ae7c6eb2b9d59be36696aeab0311ccac04d858e2e3612af4c6f72bd1547e237951ea9db03c4a764f5b81fa3d6aa72c17f29c950563d79414a7f31e6c9fc49bd8f5e26f24d6c1691359269e3d789a693471f144d1499984ae26624cbc723132d2656404899491b703bc175966f11b5575e12a95d680bf013402f567b81fe59eaabbc7c32aed4f6623793d88daf1b3c36b52eb83e64baa325c46d0c9502d609880b503615186a309616a723513cb0b520d819a185c24a920d099e1b9c0d181a7084e4e42a53c2f1294d273648389cd10394d6e3dd935aafe34a1c1d157ef8d661aeca7e57ed833a4d52bf5c7cb0cbd5fa63019576a733098c9cc57e784ca1ac2bf2c57502c116661a6856902c116562ca80730b315f7e23380fd10d55f763d18638af0324644c3577988de114aba8c4792ef1) (ReplayFast.packedGroup 6 0x495c27f848131d63afc4c743778786086c18687ad14b6275447593410b6e0ddc37689d324e6275c4c689310e1e5ecc1d582690d8e1cbc5ff98a7175a1c0c3d1849f05de63ac14d80b912d516de18687ad07861e342db8be729126512c53cbad29122f9aae3c2ef2b770f7c1fe4aa782de2a9a434c03f10d25b5a9a0c051009e0cfa4b5c735314e12b21bbc78d28c2296c4ea897713ae25e438787ad2b8e605cadd95cf2bf6606407e837706ea5b0c4b585d88437086ccbe83b92682300a9d8c45f26d14d0610d878d07861eb418693410b6e6574c638b73318e0bfc1ef890507fa31d410a836d276265dacaec21b26820c343d683c30f1a16dccbe83b9328b2eb45f397b30bd20334c0ec18b038152dea5b85bea683086ccbe83b917f60bfc3e7821b32fa0ee45a485e10a2e6164197819f2f7e495c2e685d1028605042f7848109361264aa38a5117ce4d0401c89d7041e08345ff839309b60ff41ef8bacaf7f067c0df52d983e65dda10dd993043633aa26dc60f0de6663a10dd99307861eb418684db04362f3cbdf89d511d6301c1b98339042a24141ef8b988437664c26d83c3061a5ecc0c5821b19ba4b643c88c06a5b31eb4ca289d512ee23ac472871d0dfa60740df85d50bd2320c603848706e65ffca1c83390cc232f410a821d25b23392c0ec7a3026a301c1b9995c84371eb4ca289d512ee23acbd9818d031e2bbc57583c3061a2024307878f1356143c286821b06e6301abdfc5b10ffe4d029a6c5b51355136ecc983c30f5a333c407851705fe1bf426d89d512ee1784bdf8617269a6034c99826d179d4d363d185e10a2e2bc43d69547041e301cc7683730f2205049a687d6af7f664c66785e10f5a0f0c37e84db13ae25e417f851719ba5efc5e7872504ea522414d82971906032410099850cc219943a98ce50a0211bc96f865aaf7f183c136999532661bccbdf44db89b64c2235ec78902620c722dbc6f50bae526c9fe86bd0b6e270492f928730396656136998f090264cacc9c7070a9d664636c84ceb31f202438e826d131d6556caa8900b31b1bfc2a758758f225ffa10dc7ad06720cec3eb821b02de61d2afdc78f2bf5662e23b854cb313062c0ed598782860e4acc2c78f0de61892cc1c5e131cd276e2358878920b09d439282f105a91afe48389db120a21bc28685f3106e1afc2df59818f92192acbfc3df05a965f63d6878d139d65ee3358d84aa7707c4a9d8208b2f31be442e8ec2b2ef1c6c2fa8836b2eb1c6c2fb8836b2e70f7c0ee49cf861a0f0cbf7881b139e513acb8c27505ad65be36886d90ea165b63e487290cb165ae0458089072565a63e484490b05659e143828f0dcd6076c0e83aab2cb101496e83feb2c71c8432d553f8c2254fc9e5596186da1012c00c2f73001657e0ed81dd07be59eabd9c71d2f6565060628497099920a604499408e0b05f40b045e38e0a178c41454c186e65302a27d7ef289d273e4e086c1250e273ac8ec26d32396576bff98430655656e45881e6b2b30ee45d6591d87464e0441054f38e426472a1ac25f11b11af6a7986b50d7a50d440c5957b00a2d22c33c67530cd4836c85920ca7231c3c9c858578e4e1f0cc2b595591ca0c9aca9d8410cbd4cee1d986db2675653e365994ea5fb1cac97e59518dda2062ca7d555099e11d428358cb8352632aca6c263259d652e387871b1939652602b805503b1651e92f9317192165161e398d8a7634ec419c45ed8bda60264299808b2670f0c18685cb0ba217bc0c5993310650bee12f88d905f5650e10e890111d60ce2ca0c15331b564fe2758c4ca8ab120c39a945509c107a643388b703cf079c03581e8a5e31c34978593d9382497c98b8c2884fb5224642422f84fa08baa54d27310da52a41d1593b8e4a3b0cc9cc2d304b6257ac9bc17f02c1647637b991ca8c31c3ca30593584da646aaf8c6752be2573ac99d275075564c612d823ab25f0874c4643a583160e92a79c803135226ac4e989c729e564b63358640b2571e9c9af48fd8e1e23f2c94c6190d4e3b529aec2f726b9649e18587a729fb0f1438e826d29f964962fa8c74b247033c16e537d8c024df2c90d6030db25eeac8fc28105b964763448750b2371c7c2418990b13b1234c4e59198f8e645e303884ab22b0bfc200591385ee0b4a26dc71b1941123e52b814c891707b443388b6873b1b6c14d43118dee4a02187c7150c220f144c0839d06220c3c4c7848f0916136c4328647134e232c123821ea9e753cc40c5911828a0762c87d67b03bd109e2138414b21b1bf414d58718c2261c2c85c6db26916426a448bd08c8f1c5432359078be62e0ac82c3c531b1640e0d483b0b20309b41d458ff8cea335a115c2750e560bbc16c82d52a0208ac116829b052a1c0c10952f18cd6620c9788736b0371794c0d49cd87722732a42c30b290a5702ad4c27505de56a2c7ec1bf0386029c0d856c584ae5b12c7dc7c707ba5ea2c7ccc83194213ac67558ebb1d62f9aa12c1a9284963de3e6851d02b617fc2c358f583ee1e22c37c31530dd63cea8082d6b1cf067cc73582184ea6082c78d7bb0db217f2c77d1fb240a1f448d758ed8dca126424d9695007163ae60184eb17dd63a63e28788b1cf17fc0cb58e589d63222c71c72b2c071f14b01582382fa608ac70c9cb27f9637e37a9804b1bb087432358d98e3a))) (q (ReplayFast.packedGroup 6 0xc2c5738ae30bda1864abb87270bde1c1c30f8851179a09b432283a9172e1b0c30986151cce5f9430084e109ce5b1c66684ed01a6398c0c6801b083d2146406827525fa528c067848109cd1c1ed158ce9180a08ac19f885319de1bb4d1489c919b6183c3228bcd04ea0bbcc079a208c8b5fc46328809078267d461a8b9731a233322f6cce90e221bb4671839719b6198c39b8645042a0a9cd108bcc872f49c467188e50f2a5fc463283b906160804108832d026a1e8c9fd842f0cc21abc23f8d850a96145465d433fa71a338c5cb8c871976327c21d833f23da494c930977908a647d423984eb240a320433187330e12336c8c484cb051a18da19fd7f118ca2e5c6438cbb271a338cd0e8c9f087618442f7880907720e5c67789930bda3202115cc05120608ac677980910a6214494a938d19d2336c3538ce30cc647648b692df0e0e52f489e876b064a212480486db2a9908aebf88c65180a0ee48ed9a2b19d21bb4bf88c65180a0ee472f879512060c2c4049a29300a271c4e08bcd11d61cac1158c352c523334b018cbb0f720cfc43e8b970aba18048eb422bafe23194d158ce90dda3014c028bcd0f2a08ac6669629972e62c4a448c9f197666e4640422b8f8e67dc1154903980a5fc46328215345633a4d108bcd1206214c67794b58dda6012481d7f118ca0854d108bcd04da68ac6748c0510124e346718611043a30d4b988c9f345a33bca5a86ed12066274b145a2da71a338c10a9a21179a087461a87c710921b2c9365955861652d41dc879532a9688613a9a20b4570bfc42c8400b4535fc463288532f6e33bad13c26707256896214854ca5ff1c5c97f5a2384b60d821d7c72307ae21641d75a218e564e12bf8d31b172d5fbe053803882ab0f6416a82f302aa0e1c1b0544fafde513cbf8881ab43f0ee46025a1d877e5004b988bcd078230d293dc5ff24f5679632f99e50cb1686e9c09944b4330144b4158bb8e1262eacf3c98f33cd685e9c093c4b42b183cc9a899b30d1684e08392a8b0d31c44c345a1185fe1d5ad07c7212875529e37e94a6b26b2024c9a56078f52581ad06c6fd150d682e37284c6b41346543109126b40f135c8765a05833e1832d01c32f2bad50aea1582c6b4030f74abb59ffb1ee4bcc23889d0b3fb19944d359e1842a6782cfdd25f267167e62ea945eb0d319d4c3456e38496173a455d6e31155677e1fa8756ac6f05dccef4225ac6e089241ad30510691d8e41a88330d821d8acfbc601316567d6136989cb3e71ecc41b54d5821e05a4a6a5431a8626332c22c5d5308967c646188f6b3df198c5d259ed85c613cc39c59eb8e1e20d2cf4c6631b0966563319994b3cf2724a2f587bb0f625824e7c7b3139d679623999e384c21ac2cf0c2df2601677e1be99dd91ea3792bd4c3e32f51676e39282f70ea5676623d8d62b3af05b4b7259d58e3617d441754f58f4e53d4c954cfd8cd6198c67e59d38f3a1fe2319c79b0e461eec3195653aca61a1ac2fc27730bd67462388450b39f1efc3fd454f8da2153ace6c4170a89646617f9348b21b0bfcc8653e790b64d1a9c4c3dd323118ce37b86992e964f9c319874f27121fdac29c0b330a5672ea6497aab393216430559c789ae4232ce2c3dd2e615d5e23e9756b3871ec49af59c1833e495acdfc3e3276566f61f19492b3770fbcb9859b98be24f82cdbc5f327c166d63d3882ea7cb1e8c3df85a310be4f92cd9c6f924d966c60fe831cb35f14cca4759ad8a2a168c2c342bb84ae07e415d8234ad070904b415563914e2334ab159ab8132035252bc1e514ae5a9acd4c477009201540809398a4b7496c9e559a793924ff2cd2c9c710354ca6384827925f20334217820f2652133ac70c86f31c14cce28685f126651dfe2e7877f28bd668e09a854cb3432a9c00187e0a83317c4a0c52dba5b604f2cccc10f10f554ee120953ab253185cc9458d3900e634ab65c2532d95473e07791ceb2eb2164ccc58cd8f6265d2ad4c3d92b51191e3d78646990f1f14c6649978dda321a118c3150461214642889968b3304b42cc554f88fe553a762c1f71d89569e02895a6af83016cbe056e7807e5b9aae6c6652b9a509accfc6fb0ea14976383925cb33b05c443d4cfb8cca33eaca1d8db02020782c9cc30d32864eea97bc26d25ee4eea94bc723252e0f8417b8ec326ba1f0cc9c999b88fa5f62cccc3e30c024d0ac5cc7c331710bee17f82fab16f21649a1588981f26222b3ac4e92ce91bfe37f98b6a41b616440785e52419665e1079546b32b1c3439a597d87822ec2affd45f2bfe604abf2c3e32fc9657640687c50f1216342b681812b5e05729ddc30d2775534e08794d2b28b09b41d153578dde4d5ac99c46b0fc15736ae69984b14f1dfc40c57ff881a10c2a5bd27312ba52daa29c7a32c494d0637e8ec29d7f18140ed46c78e1e1cd22dbc0f326d112c63d193fb085e1984a298544873702e425843778bc2287a10dd993078620b43d687cf061a202410d872f14b627544e988e511d625dc436934110c20ddc1b987910f2e5ffc19d87d70cc21a0433f816f2f6e337438187a327f618d49408c83040210b4195810f10f6294c07484f30aaa142475f94b886ef664c60383c304361e349c885b728c2175437687cf105a664c397886106ee062c1cd83c314b6275c387872f0f5a20245fd85173266) (q (ReplayFast.packedGroup 6 0x304ca31968f04264b7c049808b05360d9c9d4934901865be401c8159025211440df85e10c1a2e046558e57064239da609c6170c32304aa31c6232d653b4630b8619008e297c5879647164139c63118e710f0a1ddca4686190c2e1a9c3b787f908fe4ea4c5187832956530cb7394630c123b42b73c7830c2e186c3b784310a9a18342f08ed09ce3186430b86a70c461e0c30d876f0fda152ca6c95e08c47188c32ac61719bd188e02296b719da1bb419787770f0a185c36686190282050c98e989d0cc21a9cbc998a30f9e63443f6983331ee608c2a8928b06c60f64c53873509d2188c49089c728be1754b9999411d25188e33086ed0e6e1cd407e84e90f26173c311824908c219547298e711bc2387c18f81772dcd4a2ebc986190c2e1a9c02281430f061dbc12d86ab254e496494585450bc2182ac7bc04502824c740a186dd0f061b7c3c2876f2752066c12d932f24b203742a281b9016d6346c5186190c2e1a9c3c2948d29564ea4c11589d90266344c7b989cb24700fc1259368b1ef0114b5b8141263a1dbc97485370a765ccc76698d31d273a4c66858d38dba1b3406258d199da18643318ce689a30984849847f09a15cce30e861b2e65631e0e996e8b14f1c4c3868bd49827304c3318c1a93d7629c31146558402163c39a873701fa092432a89eab1471ddc3c2836529fe0f64bf2589d90c264a2c1ccced0ede1984974972eb0672674436899f12421e0c3b7879328be188c2ea99ccb01f03fc04a580b82f24da2bf8c30b07720c9a768cb811da15f9612d932e93d737c47298dd11ca200fc0bc84670b3e25549b3805300a227ac7268e0f04b64a9abc9c6170c32023404586aaaf07048401c57718c32186cbb8572f8c325cbab99cb0526ed5cbeb9786750cc6341ab97c6170c3260e467f56b98e663902b56cde72d5a373ab14ce050c423a6ab0bc4770a91580e00797e8abdf0e14aa6c213052d53ee3329928a97b1fe423f9334a96f04a4b5c548d8eee185c30c876f0d4e096ca09c7f908fe1aaa9e6cd5f1d1e0acc71353c986120ce29e3c47b0a0d4ede23e84aea73703cc9adc17103c54cde23d939aa64f168c3fa527db0de49f298cc6f50f1a19acafe93fc8d4b1a8c3528094a6133e9497fc4df24653eb6921923b09ae3eb2979c07b00fe4d6c2d792538f8a145466d51d98e3666d28ebc66318c145b639387c3313144f634798a2a127011cb994cf188e25e0cb184cef82e60e0c4798899117e33a609d80150411338e42f8eb499b7015c02d858c95672ad45598038999b1decc194cbba826035a64fc19f2631124624885be990f1f044db4c818aae156c8494c65830a04842b7852b0a7a5cba61ac33504452f36090948c972f016cbc94ae9b2d60ff2573c1c72db92b9610a992295c705fcb7849d1a4aa4e3cc0549cd8a1a618a4d3c5e90385258e4a9859e81a71c64069430f8e3a0c3a481c5d727f91b062469333278e139a35fc5f30a1a1afca5b83ab13a61b0441b487388de1142418c7b525fd1d9e06784e68ba7203c3b385d28ebf1edcc9c470782d64da200dc01b332633ba062c0c5099d0e86286880930c60e84c6946c38c1e1bc44b193c480372e5c0aa83e30035191e43983a8895f186430b86ac867f1bd42eb84ae8037006c64f415582aa1bc466d86f519021ba43838ce919e25fc46328c050f2a631cc8c80cd179a1b941e289cd0baa4c9a0aad7f118ca687c0aa42b5b3f627020aac70719d233c4bf88c65067e0f141e18bcd186a56a4671875f0f5e5fc463283c5179a1c9417b8b97078630d41df89c91382260492f928702aa09a416a8215193e191ccea931708660ad20aad7f118ca0f145e683c302a90cfe678833f19e25fc4632830f04da2f3441889c124be4c2499b86c290635fc4632875fab823012187c831061e1d7ca7d430fa6121d6c4184155993e4de43d797f118ca2e5c61a880915ce2b8ccea830f199a0ea40c581548e0f33c43838c350dda5fc46328c052f6e0ee43ca89c913824f244c0925f179a09d417795a907b2338c3d78b97193e675498b8ccd19764bcc0ad98f70866192c23889a70c8e113c3308215006e162c33182d506c21dcc66d86cb070a5db431d47078e1e5fc463283c30f664c244e9886d0e0d21f61e1961690a34e3411b4707af6e30120aacae915ca1c1c65d98f725e617fc98c847113a208cccb686490dca0552383d317193d1b0e3d98ce32b5230d232cc853268d1916376881a8bdb0c2caf744ed8de61e4c1cbc5d710410cfe38d8c9e856b33349798cba8457197c32c84112ed5034e1e093bb043a4edc15a401b980a68ac674822b067e68a44e4893910a633bc37697f118ca0ee44e088090e22006c64084ff09d6120c7358991326a09a45e692fd0e56033c27284e30bde213cabb87c519c610ec65d401bb45633a43888c0504560cfcd1489c9131a26044298cef0dda5fc463283b9138e1c2400d80d319c60e5c66d86a70e0e198c41e873509aa4802069c4330e220cfcd1489c1250e271c47289c9131a214c67786ed0f2a5fc463283b9061655dc39398b90cc21cdc39a82df09de135c0698bcd04ea0a5c10093cd07f9034ebf88c65078209b432283a9172e35340e98d972dbe374a00dc709093e68ac6748711180a08ac19f9a2913824a1c4e4898d130224e44298cef0dda5fc463283b9138e) (ReplayFast.packedGroup 6 0x2c8431182a12f9a343a15cc8ef0572186430e8623054208f432a8e2891df0ae430c861d0c460a8411e88ef043a38541fc8c690f0a1b7c99683031c1e1b34b4a829b29fe06ccb4548ef857218645928b211a1e3182333cd99066a384a182c6df0f0a0fe493442b9857249ac54342b98cce0c14136830d0c32187431182a1047a0c0c38c821d11de4f2c7138e0f1c2a25f44c283f924e621c47068dcd07560ae407c81172fea027c45893ab1146035cb2f843b2ee23862543c30d0c32185c67c8d09150e685cca24ac78fee1fe423f86190c2e0bfc99a46678d9a18643b78667043a209473f8d09150f1864476c3b91835199e30c861d0c460a8411e8e28860b1ddc3b783030cc20c143fb8cfb0d9a1b5454343058542185c30c86670f9e216c42f8d0d11da08741828cf891db186430e8623047a0c0c7078e1504a60fe47068dcd1c2603e40bb83b933ba0e0a333c6190c3a188c150823d0606185c67d972f10ba23b47078e1504a60fe47068dcd01f205dc5638b0d166233fc59a8667251d2c363328671161a2c449474ac7ae5e185c30c8b1f164633e4683867b251d23b630b8619043a33e468483058de2601460d43038c46589c18183f717022b1c18283c111da3852182c3050daa0c0c1fd86df0c46589c1fb82d50c2e1864b5f8bd517a6217c3328bd8958f0c143c283030dbe0fdc93486170c3231b463086650cc631c442f8c6e91db0c0c1fb86190daa0fec36f86232c4e0b543c2926911da2e045638e3305523544366967b05352e0618283030c46185c30c8c3d188219943318c4510be310a563c3c10ca923b618286d506060fec36f86232c4e0fdc16a86170c325afc5ea8bd310be1994563465598c208745dc43058f0a0c0c36f83f724d21b541fd86232c4e0b5432a8e271cf638fc74782a717722ed45208399066e371c6d5817f2d690c0e32a8ed50dbe1b3472b830317020db431186df0f0a186416f83f524d20bfc6818c4318de1edc38c83c111d90c0e5c08e9104c60c0c0c3862307260c141778bd6860b1b3418186550daa1d3c76183051d4611ec52192929d231b3432a86d50dbe185c30e875119f60e3caa64c1385de0a5a5c0d72f1826187430b838f04261dbc366882517021b7c3c2861911be0fd49348e7f0772475c63648df8dbe237a720ce291c823a42686cb811a195afe30b861917aa2f5c3318bd2860719543bb876f0fea0c0cb5f4ac79a0e311410e8bd88607195436686d50ea20c0c3b787770fea188c3c18ac7330e152a563c6550d9a1b543a7875102120c0c76186232c4e1e0c30c861b0ede11d4b278549259e113c56356bf99f63b52a73d4e70b3e254444c813b2d7e361ac68d8a31d496276c4e8dda99f75cbc30b8619003633ec68154e9a9d211ac2348eb6a9d353a4763564f8c2e186cb2758a39d7a18fc70e589d9b9a18fc6f34eb39d663b52bdec6f10f265ef4a2f583d88ca11ac74c58399bf25b5c70b56278c321874b1358338c32186c2274eb39c5218fc75957cf895238f2be6ca79164a08745214b818c2e18645c057839daa3a843108e08a70b2cdc6f34d0f8dbe1e146874c25b2fa2f925f0cc4717c20ee46124ac78c46186402b8a79164a290cb2c821d158e387c6c8855b1c31195632a9384adcf1bacc198736a70b1b54b7386df0c32188c30e826704724e12b73c6190c46187413382390caa5b9a720c2a71c815b9e31187850c32339c5e88c39043a38541e0946518d1195636f86cd07ea595c14b46238c4619543b79370ad6f11fcb23566184ce4edab23c265095d59160e980e49caf599c14b46559cae195297dc6df0d9a4beab16d6672c271b7c366829ca9b7185c30c826729b557beb098430a9ff1b5436e87850d9a2f9453097cea9b711e435654ab9d2633caa31ca4114865f32a15d42b0fa94ea612d8236a563030c14e528b88fe12ba768c08d011612ba671c6190c3a0c0c17b82368cab188c17f86df0caa237e36682968cab5adc32a86230e5e0cbc3bb87850c2e187430d80472d1e084c96f9657047e0d9c72d8e3f2cde39ec6f382ed02ee237c47a837d0642030cbc18d8685db093c07c82ec8cab188c3b7866119c61952738c4bd08610c06023825d0601340630c861b0ae6114232ac6551a020554332861919cd395e72b86170d9a1b7c30e95ee9caf0bfc3114d0faf9a4cb2680c6230ede198430b8d010c3234243328ce31a1d30863bb87850c3218741b2899929fd2cdeb308dca8c47185c30c876f19da188c59b86612e5e3ad442d8b81b07a340259bd26b166d2ce6703831f1cf52cde3118b371672308472d8b812d6e1ddc3c286170c3a186c73d8321063e361c70392df2cde0d9c061978298432e0459c87770dbe1e14366965718420d8cb5998d107f20a5a610cb3931465e4cb1686190c2e1a9cb5b87830ede523412d87ed24b2152cbc986190c2e1a9cc7b928b30452e063118b809673188c59c8b81a4d6308259cc6190c2e0e243538ced2e5e599c31186df297639eca6d8e7b0dbe1b349358297053a2ce463983f52c5e3a3c1cc8dc68c4733b431183892e5e599c36f86cd32520fec14b462399da0cbcb5b86231ce23b445c08e5b1b0e395cb228e070496567c0868111263a371c0cd8b529caf5a3c71f92b11cf52e0667686231ce23b44b5b87770dbe1e1430b86cd0c32187430d972f3072))))) (q (q (q (ReplayFast.packedGroup 6 0x354a180c45706011a1e3439627069a36740b48c41065e00f49b388a92d4d1a1e12c932f05421a1c4548891187a38d41608d533356036469684d7051a3a546fc9771049a3a7a61ec24918e10b9e45282e70d0f311cb1342e7807a385c02882e71b3a05a461e88dd10ea1a1c637cc451d2d1a1e70b82e71b3a05a461e803d00a2237443a810f18de1a1c6968c7381e63762637c8a508f611bc74c96ef1d29311607d8dd88d0f385c1738d9d02d230f401e8051114a237443a87770f0a1df430c876f0d0e3a64b2c93f11d2a3114aa246879c2e0b9c6ce8169187a00f402888a511ba21d44c381350eee1e0c3c2877d0c321dbc0c38bbd1d3e31bc2a893f11d2a18fc2d787cf0a9a1a1c397956698df043c0b4814b188b0cdc74183f5188a38d246ec6190c36115c18088dd177a3a7c22f8bd5889e3a525dec2670fe64eda46ec4570eee1e143be86190ede3a6422e965917a90c0630b861918e63a5a175c0eb33550b9e1758e8305ce0fd471a42e7988a385c121830100a2237401e82e718de21d2173c6170c32115c6128e9f28521cbc173430185d63a0c0bf83011c2e014401e86170c320a845de8e3504860aa46a981d102ba00b406f808d01d2040c6ec8e9702e221d4639c4672d0a3a643f99716977b0bac1fa8e8285d7385c67d8e1711ba2ef471a824318e63a5c07e8ea105d6185c30c872f0e663a7c3f786a698e73a8470b8bbd1c6a090c028803d0c324a8474f8c2518de21d4622c0f91bb12ef61fd8ea08603385c465832f188a0d241808bbd1d3e091c67f8c73043d33fe7418cfb9d420a9c1fd8e3499f30714a174ce381f607925dece9d1d061ddc36a8ea11c2e1e0c36f86170c321fbc95097172d3e3a5c239847f1c6a0b5474a85831d320a9c2ab84d517790c061808c6f82e23762180c3491d060cbc465803d060230f46378c7383e231c6b338df898df56dc10f8d530542591261ec243048e38d461e8e9e860305fc02b86170c32023463782410486091c6fc8e351d3e0c04a144c6f81d202341a48e83065e014446586170c3221d46128e9f2e2e599c3f98df91d3207c423395b71d2e040c6a94c45865e22946224c6d8aa2186430d85590abe3a64ce88e94988f0d341978c45ad4e3672620c051009e385c1a68d9c987b185c30c8ea10fde5a7a612c457307a117c60dcd011d29304e3e786170c325a7c7504bdb88ae591cb424bd9a75666aa3a4c2650e921aaa5ebc0990c32186cb85974d1d2e137c5c58e9497ab4fc474a4bd3848a0cd410f4bb983364c725dac6190c3a0a84159823d1c2d2d4e0bb8b3981f222e41724b359672396a598c0ed01f23522592c6df0d9a4ac2477c6d50d9a338c47797e50ea123be47786cd1d864d7412d93b691df0bdc3bb876f10be23bc3fb93cf06e123be1c496268cab1ddc3b7948d0fed188e332801a860b364c0908d6e860703e40f142b9860a0ae41df83030c461e1430c861d28ca2d4c11e8c25164a19547078b3511de37b418f8e12964b185c15c8305077e1e14a328b53176a186430e8623047a49ac18183c117b62cc45908b2505be0bfc5eb9335314e11fcb734b2585720c145a9862306060f0459886190c3a08f45928b2096632d4c30c8bd50c2e0ae418283bf0f0a51945da86d50d9a1984b5f866505fe2cc25dacc6d07822f4a5a9c2b9077e188c5a986df0d9a304a5d1c6d50dbe2e0602a805905b92d4e36a86df0c324a7cb4782d4966b0ae41df830307f923be100926b060a0ae430b861905fe23bc1e08c7318c231b463787932d752cc63a8885f17b12c8e39b93110c892c8672d83311c4d0c169358b211646188c590830505fe310a182cb21060a188c30c8c4116622ed438c8617187a311c37882df0cc61cdc4ce886d17c24f12598c2ef16432c8431186191882185c61e8b351886217c622866516622d4a59ac6230c32310430b8c3d0cc62cd45a9cb251c7e0ae41df86230daa1b7c16a8e27054e2ed259ac6230c322cc694f88de9643188c15c83bf0c321874590823d1c822ed2590c30305720efc31187770daa1b7c366876f05aa0dc43fb875116412c96b2b88de8573188c15c8c3896470c0c59182ff163d2c8e17f8b218c4618646208617187a53ec6224b1f8eee185c30c876f297a1fda543c6190c3a095c11c4985930a3742476c1772d9d236e022861d0c3602b4091803886e3186430e825b04710ae615c88ed150e0dc4730466781da4eb406a437186e22ec41ef8b5286e30c0c72386670c46186430e836f06e2384c11c823d059a4a7494f825b1a9e38c4b598e7b11b636ecb178d29013257ca46dc617013e236c33183df17450dc61818e4706e2188c30b861d066a36645908b1f011e05f4109968c96430c0c72386170c32187430d81212d1a595c1098e7b012618fc2278e68963f05740e381d11b7637546a78b1181da4eb4b60466780ae01643334a878572188c36a86df0d9a1864935966f16220bbc14b929f05ae2a1ca804b118dbe1e145ed8bb107722ee4a31932c961b36446d5863f1b3d2a1e36a86df32fd23be93586170c320b7c17782ff17a62f6c5eb96bf0de2629c4774985ac963732477d8490b9d23b630c926b1a120ae45ea88ed1cc20f7c30c86230daa1b7c36682ef052e0a6c94f98f291db18643c2827f11da318215cc6190c3a188c150823d11de38a415c821d0c32) (q (ReplayFast.packedGroup 6 0x24c00b8ca5313a08e41a68dd10ff61f4465340178c2e186c05b8433127a378c2f48431012614fc6b485eb0a662aa46f38de11a2203c402687770c3218743b78017195a62743328239195e0d343fd401782ea00f422d879328be5ef44e3824d2e0601dc00b8115022624b421f98632ebd2aa630b861b08f224fe2f48430927b10cc22d80b7127a24fa514c7830c2e186c3b79617086124fe6d78a2901e2347404c84a5127e02f2514c5d500921b343b7882b14522ae4681819916fd28a66368d8d036635a427480f10c3a186c6f48a29160a2aa42eb97ab2bb613d2514c6170c3201fc03e805914522ac4c4e87ed0d592aa65548d0303322dd249ec5d50f061b740c585d1013e116c07886170c3624f424f843108f25c1c44a894509ee324c2eb86170d9a18643b7882b1952354c6564c938c2e18646498c951aa7198c6f3493d88b603c427a893d27565e426a8c6190c95353e76a96b91d8134b62ad8aa694d30cd45344d0d8c2e186c23a8e7093d71e4c37889ea9a13369c68485570ab2367a684cea70abe368a636c0570252340a5eac7ed0d4d2e8e3c186170c361dbc23c95ee9453377c6f0805700b631b46c68a291bb50dc62388d0085cf228ccad40b785ce35e41b880b70aa22e8c74c8bd50afe3a5422e8d09036a06e46de8dd91a5a05e4b499623110934265d18bb497ab2e8c5ea4c6d8eee1e0c02b805b0b112e8e5d180591c2e01f403f80b706e2594474a861915b6168c31f84af1d3d2e8e6ec80b706e215bc6ce855118da36f45d18d2d18df03ccbad4ba3816e0dc42b78d9d02d615445d182e71af201140a0931d18da36f408b814911522244c6985a12ca23a540528d532f2258ec74b4c6d85ce31bc6bc4c139826006a05bc2e71af202dcc118d9d174631b49bb8c6f836659ba636c371016e181a622ccc918fa175c6724bd59b3a2e8c5dac7830ede15125d1c2e71af206d46de8c451bb102de1b882e71af2011436e86df1746015c0be81212de2074c98e80c3016d2e8e1738d790c32187430d8d9d174636f45ea8091011e060c0c284511c96592474c8e950472156c70b833518552e8e1b882e71af201143bb8785024621cc0cd81cf263a354c741805927aa2e8c70b8bb5066e28825eac18b06e20b9c6bc80450f061b7c3c2861d0c361dbc6ec816b188a31b4732932d18de2f5474b81e502821514458965127563a54bc88d531a0f0154a484bd5adbe0cbc0b582e71af21864bbc8e9503ca5d6c45a855b11ea3a645d287cf17aa392cb3396270fe65a1c9da972b1d3d2f56197816b0c320cd45ea8e1707064a7c18f8df898df0b9c6bc80450c3203ec07c80ed1d2e38d46a9977900aa075c74a85c51d065b1474f83991c2e18fc6304c6d9bb26074622c16b05ce35e40dc966d1a5931063a6956a98375ef45684ba5830a2e1e23d85ae96fb2e945c3843b16f9304e30b86192cc92f4e090931c919f05b419a8bd30702233c47b4bd78242631a46dc1d30b110dc674e83711d36236c6de85b30dba1e0c2e586df0f0a1b343b78e65265a20ac62c88dd999e0ee45fd48db85ce35e446d81b31a59236e1738d7910e6354c74e8dd917ae4eaccad437185ce35e41b88e99036a06e46de8dd91a5a05e4b36487380aa236a400c6190c3621ca1b8c2e70a6e35e2173c37105ce392c127824b1c6a5a3c6fc437191ba0b9c7258173100236740878c6d027631bc087804f1d2e0b9c7258173007a186430d8897113a228c9b384572d0a116c74a84510aa2052c197833506e2385a400c8dd1d2e0b9c7258173007a304c60d889d188a20046a9804d10ea22fc6208df906465a8c09d4d038c3a186c02197ee9883237474b8c45182620046a982e72d1e38d40268e4b02e600f430b92df2cae385ca0d8e9e9003306c44e805705ce392c0b988011bf2011ca5b8dbd0222310409d48019836227446e8e97188a304c1738e4b02e600f4191813b001200544004c1b91ba31bc60d4cff84ae0b049974c1b91ba3a5c60982e71c9605cc01e87770ede4d9c0298e95183611c42398e991d3e33ee3fd8c738fa2006a60dc03d11ba3a5c60982e71c9605cc9b3805330663a52609c45708ce116c60d8e9891bb23746de811105ce392c0b98c6d027622644598dd918260c0c71a4c1385ce5a3c46e8dbd0222392c0b98c6d0276227c47c889d11862f5430c959f07060cbc6098a871d423a7cc1c874d0cea59ca636c2e71c9631061908e6491bb37641738e4b02e604d446e80f901e603b471a8d2d1aa65a3c0218055288e52dcb598e9d1b3a31b4a6948dd85ce392c0b988dd03c52f5630b8619047e094c1278e9f1c6a1d2c23e86aa91bb0b9c72588b5060237e41738e4b2d1e38d41278173007a185c30c861d0c36595c1098e9f01265cac5ea43019166226494842e78c320c041738e351bb205c418188b511ba3a7c9508ea091bb0b9c71a82511bb203e40b88c41007a237443c4c7184a25caa612c09901750b9e61282e7113231c46968043014e0a346fc8e65064a37640b8813b021a043c98e80571b3931c66398c7105ce37640b8952c98e3599c6fc83251cc930f616296fe984b30f46ec48dd984a2372620c0511882589c70b4c47868e589a61ecdbd05ce2264b8a4687864a04ea180c3011c2e0b9c45f96671bf25a84732430186023a5c12c932f0d0e03f40788e350582) (ReplayFast.packedGroup 6 0x31b4b8a8dc698e702dc58a8df11bb2005c67d964f29d2185c30d853f18e6394c7288d251ae203ec261803d086211b472680530fc221d42ad88991b2a5c546368db698e72c5405b853f1be237643bb876f0ff6005c67d964f29d2385c6398eb71b0234cc07d81b710f604446e14e17816e185c30d87830ede2c5429f94d9086211b43bb87fb00a631cc7534e0d822221ea6f8c6170c3a08fc7068253049a084c6f84e0d847e185c30e8e5b0496084c7034dd9802e03cc05b8b152c9e53a46ec853f2e22361a6ecc0b7162a593c6ec801701e600ec67d94e9127e5e347264dd98eee1dbc3fd80b7162a3764639853f1b0137e66bf81b51b81376600b87770ede1fec67d80b7162a593ca74893f18e63764753493f8c2e186c236893e9bb3094c00b80f30076014cb958875110a2264a9597e89baf02dc29f8b149b7b099c92c4dbb8daa1b7c30c861d04b208dc11c92b3068e0424a254da79a3e599c6924da38aa2156c2ab8da11d76074cc1149e58ab6165a33ec04b0c2e19f4332867313c601da33ec04b0c2e186457e89e50cfa01da5e9c05717a5367623384f5273a165a645cead01812c5605b8c8b1629366e07c80f31a452c962ad87e0962b02dc58a8d03164935e69b48016964b012436e86170c3651642188a2900fe0504592931c9a23014c0288e18962b024c03e8b149a07185c30e821299f705e40bb8e52995b03ecb584c179a7e35ec6bf84d71509305601e803f1ad52e8e76396bd1d5d2c5602487830c2e1b3430d876f08621524ca0814126392c066d5845f1b3d188e30c9689182e188c33a8c14954f0ccca8d4749822e2a9a09fc7470a0d005e6f48017016e1e0c3b78d43160211e409f874917462c54b278cad0a912e8e3f794da8e93185c30c8748962b02dc6f480171a8604fc5808479162a12bc3f68ba319f6595c6e54cfb8dbe1b341008298962b37446e7824f1bbe03f46b48173007a186c30b84790862015402486dd0d9a187412d82611b9a372c7558051162a378429984cd014a00e4086813b113a227c9b397fd258a0cd46808d8c962b01446e780fd1ad200f42339682827f185c30d8b0108f210c402a80490dba1b3430e853b0a7e378458a8ddf099a119c07f80a500720434090813f1b1a4964b2b816f047e099c12d82651b9637446e68dcf007e0cd407e95a6962b186c30b8b010a76378423c8431093e186468687470c964a843348d1d0d56376c6e88dcf047e014c22e817b1a212c065808b150e9a11d40818506962b343467d4b019bce2c046e5824d007e015402486df0d9a377c2348b150a7637846818dcf2d5a03f46bc95191b1a048498e80a5053135e607e80550092250429f8de3028213e498e84a5014a3472681cb150a7637846ef8de700aa01243bb86190c3a186c3b78cff1b9a340c07b8d1d014a00e40908d8d07f637443fd8c210fa20cd461f864b3139340e5808cff162a3734028853b1bc2379c6ef84691b96093401f8d0326ce25541fd8d9b1ba1340e29d8de102f60fec6e84b159bce377c2348d69162a347407b8d031af205cc0ba8dd1335237826bccb011b9633fc6e680511bce093401f804910ea22646bc95211b5d35e667f8dcd0202015430e861b015a52dc01c8d8d021a569c19b8c3d1bad340e58a8cfb960232a636f86cd05312c566b4805500921b5430b86cd0c3a186c07f80a50072043458a817302ea37446f08477335210c46e796ad0ea632a258ac0550c36187402480a5007204346b48ddf1bce2c046e5824d162a03f46e78cff1b9a07c467d813b113a230c1024cfb87f63aaa58acde71602372c1268ddf08d22c5402a861b0c3a01240528039021a21ec6b44b158f06185c30d876f00a6013c6ed8d8d08da3404af74b019bce015402486d50dba185c36686190c3a186c6818ddf08d2599c6e882531b3a35e46b4968f145200f40b98dcf2d5a1d4c26680fd01fe029401c810d19f637846d187cf10f62c543118b009b4711dc6ef8dcf01fa5ab46f384690092186400d85a30b5a498404a8ddb04aa014cc4e965299f737446f387770ede163c67d4d79acce37446f387770ede14ec6bc4d9d9bce599c6e887770ede14cc6bcccfb1bc1354e02a80490dba185c366861b08ee14cc0c38431301e1332681d6671ba2094c30c864b1bb6117c02986170c3611d4218849f1a1a3474681853b1ad25a3c0b98dcf1a2303d471e4d038c2e186c23a8431093e343468e964f0f061dbc6f0854910e636bc04d80bf110a254c6cd4caf84ce4b3a656cd0d08ea19a468e8dcf01ea185c30d8431093e14ec5de8d691ba205cc0608885113604f4b2b8eaa9953127c6ef8de708d2186407e84f91282226c09c97ab02ce05cc6c680951ba2340412c989d19c13236b5c8ed4982f186460b9688802f02dc6468016994b1bacc334c959d7a135c7574c93866a546a646c6190c96376c26b8ddf19173434b374017816e186400b864b1bb52ee60cc8bb8927b192c7524017816e005c49e4b7582d26662449c8d1112519a630b86190cd124f630b861b1bbe11d468684311a3a127ca8146698e964cd2089c34d2c4d005e219804d016e1ddc3c186170c3203c422d893d1bc614cc6f08aa91bce14fc00b8d691b1a16240ba855b3332322c3348c8c802f02dc49e8de308662aa46f385331bc21ddc30b86190c3a186c3b785e90862))) (q (ReplayFast.packedGroup 6 0x22ec6fd92911c992f6645a8b019a62005c476d35b117702dc30c864b016e0014299853b1452127c00b893f1ade03e46bd88ed1afe116c58084f9128a22ec0f34b01927e02dc002853b1ade185c30c872f0e6636245ea8d8691db005c49f80b7000a14ec6b780f90a6628a424f8d0d1a2e23b46c38bbd1ae205dc64548ed816e001429d8d0d1a2e005c299893f1ade03e4514849f08ee01244768d71030e36ec5808d6d020634fcbd082a917b22202476c45f127e02dc002853b1ade09446868d170076005c02988ec9603117c49f80b7000a14ec6b782511a1a345c00b853300a603e4514849f00922c0469f80551c7a06f40b594b71ac92c0605b80050a7611dc0c38049256635b431f8d170a6624fc6b78a29093e1b5436f8619019e5e8415482d7110a28cc46680952b2e097c0f88d6a927f02dc00285330a7628a423b80490dba1b3449f84cd021219a45808d871a7635ec6a88253048e35c4ba18d6c9aa3005c58080b7000a14ec6a88d7102ee24fc68b80f3007611dc366853314521b7426686691b0e014c9d84d51802e24fc05b80050a762c0468b80f3007611dc366853314521b7426686691b0e042424f804933524e6469f80570096016cbd08d651af622140b5954a960302dc00284770d9a14cc29d8a290dba24fc2668669002e186458080f301da34e468a864b19fe66a46978d212d1e349431f8d1f06463002580cb011aa2005a580c0b7127e18646bc8d751602192c6974b019af235d46b3801702e202dc00284770d9a14cc29d8a290dba24fc2668669093e012469680bd012e001c007887b2ec62c0402b8d01263a04a46df4b018c32192c5804d79816e001423b86cd0a6614ec51486dd127e1334334849f002e012469c8d2d2f42371c6af8055296e35debb18daa9aeb014c00b8171007a1b3405b80050a6614ec51486dd127e1334084849f08ee012422f8d6716ea21d443d8899001e02f468c968f00ae347c9cc92911a49359e36680b7000a14cc29d8a290dba24fc266810908ee012412982471ace3494ba18d209acf02dc00285330a7628a424f94a1002d35460b88eac9a77354405b4d2d81e65c54a64976498e7116cac74c1582225fe249fc105051a02dc686800508ee005c024893f182a66a49cc8cad00ae016c6398d2d1b3e35046c78d9909ae0c945244d2daec6005a639c017195a5d8c6d04c4788b64d9a60bce89058a59ea60ac0b7000a24fc00b8171051a14ecb59813d1747226458ac8b303cd2aa6ba2813c927f02dc002853b051a30540828d0d08ee005c0248d7f01f624fc02b81811a024e6404a8d7b1ae208fc029845b314124fe00b80b7000a14ec6868d7f01f60a346b58d65127e3084b598d71150e092c6b683352c6d24fe00b816b016e001429d8d0d1afe14cc0828a29093e11dc02499a92732016c6bd845b182d001658a80b7155231cc0028ba32cce24fa5d1cdd7000a31cc05b8b152c9e53a400b86170c362e8c128824d188e130c218846d19f6044c696828d1b2638dc2ad957c9a5b35ac6c78dfb021e34b267dd679051a4ed2623c00518e6311c6eb800517460934639823f04a2343c036811319f5343eb338dee99f7186430e82370542589c1978cff2cce35ac68f8d8f1a8a66ac93f96a6988f599c9da4ba39bae00146398d872cce2e8a61ec10118792e8e038806d002e4ed4b13832f069a295c6d5493f9d8e09347014005816e2c5429f8005127e3a9c00b80b7162a593c75b80fb1d8e5a746c0803d2e5634ea002cc73016e2c54b2794e9127e19f400b817906da35e40028cfb26d1001658a80b72c9e53a449f8005093e35e430b861b086201fc29f8c731746005c0bc80490c3206dc2f58d0f2e22359c6ba8da700062bac53f8ad115b20ee41cc866529ce311c6bb4da78cfa602a6bcc0b72c9e34c600b80fb01f232b4b408e39153b0bbcb3d4005816e2c54b27893f002e186400280fb01f232b4b408e39098633fcc688c7c800b2c5405b964f29d231cc5d1893f000a19f400b817906da35e454e8cfb1a6221d403b8cb5128a5d946d38d7b036a36fa6d3d64f1b4e37e40da84f90e6637241fd8db49b4f35fc6b384f909ae13543998d3f1b0635bc6d1c10128152a7600b8179016e186429f84c31b4635ec45a895310f2165c21d8a9c9a6319f400b817906da33ec03b89451a6135e658a80b72c9e53a4639893f0cfa005c0bc803d1af134ee45a8da29a6302dcb278d3109f21ccc69d83fb1a45368e0f6801699f700fc01d8da68cfb3444089965c800b005c0bc80b72c9e012430b8cfb1b4636dc27a8941128a226c4a9859f0cfa001429f8d7b007a5c5403b8dbf009a5974a5b8d54800b2454b958005087e19945684db78aa2005c0bc80b72c9e3a9402985570ab63aec6d0817f2de23704706853f1afd368e05b964f002e03ec07c8cad2d023a9471c8da309860a346bf8dff1cda0c945f34cfb82f2165c4a7892319f603ec07c8cad1d4a38e42218cff314533ee2cb89551b3a5b44752493f816e24fc58a4ba3816e18643258017016e2c54b278ebd01f605e4a748eaf00a62e8c69c803b26d12e8e7578053002e02dc58a964f1d7a03ec0bc94e90a7e361c01e8ba298e702dc58a964f29d2005c30b861b19f637c46ec8c731d8e3af469c80fb0a7e130c6c38431007a11b4757805317471f8443a8ba31132) (q (ReplayFast.packedGroup 6 0x102431f81131a321a1c68d8117026e0d2c22095792cbd0d2e2e98d2f000a105c36e855b1a6611ec29b96cc826f007c07981131a3201bcb4080ed1a2a0c1467f8d210cd234e42e98d2f0c7e04dc002840900aa03a430c8d170696156c699847b27325a3c6928c211a3e0c8c19a8bde8d0f00142e98d2f081221cca238d171a6a157c1a5d77b1359044e079801f060a5a043348d3901da345467f8d210ba634bc31f813700aa52dc0894137800a185c30c8047026e2bea089c01f01e60c140768d1519fe3484b4086691a72174c697863f00aa00143bb87830dbe1e1430b86191a36044c022817d1a524cb463083991a560b140e8834b2a46160c99b825d173a04de3108d1e822706ec00fc30501f6010c146801f195a37fc02a80a519fe39b470e8113123a37043438bd31afe0c9409b491d851a37fcb1796a11afd1a1e07d801f1b420b9c07d801f060a32b402a8043014a4c740868cff1c3a01ac0a38337182d044e07d801f060a0a346ff8cad19fe387402a8043014a4c74086806b117a230c44e86871b42561c08983351d120fd472846879cda010c5e986871afd044e03583372b0d007e30e83050c2e0a3407680050eee18643b78669003e357c6a286210ba6355449f8d5b161a01645438999065e247408987fb1a9628a43e88ca7173e10ec0ad8cc2923b356c6aa80050eee1e0c30b8d410b12156c48e8d3f170a58bc0ec4b0d81da007c49f85d31aaa001418286691abe0a346a286211a8e18fc51483fb1ac128a66ad8d5f0eee185c30c876f0ff6352c3e88cf4927f03b400f85d31aaa001418286691abe185c1468d450c42010c074861908f624fc6a082b91a8e18fc57e93991842352c19a8c3a927f11ec00280ed003e174c6aa8409060a19a46af828d1a8a1884021806f01d2015c0c09399012a352c12b8d470c7e0edc48f841c876f07c4037806d11a223144b682232dae0dcc34242b980b22a1c9cc8c20803f007c18280550086029498e81992695007e02a8043014a4c741828cff0cd20a3402e80e90f0a186400f80e305420b141db8a290ba624fc15c8ded1b6237ec6fb863f18c20e646fa493f821a001436e87830f0a18646c581331b1e36446cf8b0d037207c4204959718c2174449f88ca8ba7186430d8b8a857300145148621014a03a4071830526960154021931d19fe1ddc3c187850c2e18643b78bd32f16055c2e998b310020ae45908d831ada2cc46bd4b21814a4d2c3bb80e901c662cc15c87850ede1e0c2e980050c420154021931d021a33fc30b861916420c9473b8e131cd22cc69d1863f19a52c86035806d0c2e04ec44b889d115e230cb6b82091b66388c00893a3032528a618280a501d2038c16282a1003e0154021931d021a33fc334828d00d601b46d58e271c0e3a3c5e98d871daa28a409d889711925e6c1fd8b209453361c1468e07064a39ea4a0c1d1058a037a49fc0050082185c30c81f10c4221940c78cd28cd311f4334401f814a03a400f80e2927b102421e401f860a029402a8043263a1e0c3c2814502660b14173810d060a33fc02a806b01d2597c0a385511002007c19b83351d0a3924b77826303064cdc745401f821a385470c83332dde383c70f8263003d23b6c498146860b03e43c187851662366c02a80a500864c74182814511da38ec0db81b9026523b66cd8b3100aa175402180a5263a001420b87830ede05042a6430580aa010c052931d060a364c6368db511772e8cb8a40b784a2094c1268d0f1c59005e30b861917a9001600b88bb02e200f449f80b7000a14cc29d8a29093e24f46868d9b177a34ec47688b3116a25046918c711a5d23b600b80b7127a343449f8d9b11d92ef600b80b7127a343449f8d9b117605c45de8bd9191a5cf25eac74717a9323600b80b7000a14ec299893f1b3622ec0b88a29093e22644a0813d1a4a0c8cb2b8d1e97b3005c05b80050a7614cc49e8d0d127e366c45d81711452127c5ec4bbd802e02dc002853b0a6624f4686893f1b3622ec0b88a29093e2ef45eccd3916035cf44a0ccb51132580c05e493d927e02dc00285330a7628a436e86cd099a34c45808941127a3af471f8bd9049e396a49ec941127e24f4646825304a238b249ec0b70c3211a422f893c991b34c445d9711002d25063668b011a6202dc00285330a7628a436e84cd191a35444a08bd99a02014c22d8bd89aa324fc00280b70daa1b7c30c861d047e59e46a9823930d608da5ecc017117605c47068b751b8e31b46d54941991a2f6422d8053000a061c366893f160234c405b85330a7628a436e84cd002e22ec0b8849f08ee012406592b319f638345ba89411b6a31b46c94bd997b21b54366893f16021d4c6988c131a0322ec05b800508ee005c7578d011aed250601e84690e6613e44a0889b2e1d32365ec86d50d9a24fc580875318263af25ecc0050fe23b0430c80b7000a168c93086cd0a661fc40c386d5127e2c043a9853b14521b7426684770092323467080cb25663aca580c005016e2c043f994da960334c405b800508ee185c30c8bd90d4e1aac2d1823f04c249845808017117605c40f697111166116c44c8d50960322ec7288dff06022c025eccd31002e22ec0b8803d127e02dc00284770daa185c36686190eaa1fb4ba886ad047e096c3258d1117b2226c43c8d5108b639449488dfe9aa3) (ReplayFast.packedGroup 6 0x62e411b8a310c7e44721a3ca4d008a011c024913f201a0c948ef40238f3e32b41518a3509d60204043849f0a0605545268045008e012457a80232aee0d1c89f900d06460fdc8d9434782aa008cabb879f195a0a8c51a84eb0e221bfc51e86f50102021c24f8503149a008404282a51392263439a866130c25bcc4f642a58dea1e5440d881909520d1a089c79f008e012433086213129008e3cf8cad054628d427587110dfe28f437a8a4d0f2a0204043849f0a06007407180450086008401180470092021411b844f1462044c51782a509be3cb480c914922e612a459942a58f3e32b41518a3509d61c4437f8a3d0dea29343ca8081010e127c281801d01c601140238f691e860a947b88b33864a208431f95fc945f1bfc3cf8a3d0dea1e540228043008e3ca4809914509520c944109319139228e44c68c6d0e6a18845174af58f3e32b41518a3509d60204043849f0a060554011945d089e2bd497f924295eb1e7c00e808101c63e92151cadf0102021c656849f0a06055400e879f01c61bfc02384eb05462bd46fe8e011ed2286459583e322752cae37782ab05624d5cc8d899a95eb29340228043008e2bd480e82951ffe0fec18f8ff695eb29341928323235629341928043008e0a541fd91f4854713ac3778081010e32b424f8503149a0114023804910061e54151881b10320d1c254913f064a40321a3c0450086011c77583251e110a9602180491f3212a476e42a389d61bbc38f84830102021c656849f0a06055400e879f01c6293401080851392270449c898d0e721cd433082a509c6355c219991b31720a8c11b8f70854b13ac377879f008a0084023808505560a94154991b1c363a1c6be8dfd046a0d1c1918e4e82ab055457a4b138f2a6542587c6ed15f70f04c024a5f8f76582a2dec50d0b791bfe32c86fe94831bacd0a40d384da034a42dcb1315f51bfe37f8155161e4d1c42d8b330f1e217459586750dd61e7c5208713010a021c358804514be616416f83fb0e6e267c49086250f6f1edc60b411382263e647cd84d51f2d2c4e33a866516252f66192912282ab664c0aa4b8586423f8a0aac15515d92afe18594fc8f6f0c7c3db4a6b87720c3a505c043008e09e4b0f430f878a0c3a0aac155152e17a45c2415595be1c3c41680450092282c0aa879d2daa2afc61d8bd91595282e3cf8a2b170a175456f878d32a2270492f8a5b26720f145358a0b07ca2a025c2cadf0e5e204c4168083010202140438b85093e142461f886118161e8c3588c2119a6006a61fcb85008a012456f879d2daa153428b8c3f1a02670c55f4d01a61a2b2a5c2ca9715be1cbc04080430092021c5c24cd38cea2b4a661c17b0fc12b7e6568ade99831e9c3eb4cad8086011c4d04ca78e4244f2187c26d061d2f7e1848bde991b056c1b04c718e1e1cda636c79d0092011ca344b75809e2dd2347c7bd0d1e1fd261fcabf0be62b2a3acc70f0dda1d6261dc4870bae50e2193c37306120c9a610c04300923cec91684a324892bee3358afa983b1e3419283232855302e04180450092021c6054c179ff20c948d64c0b8a8e57442a64bdf8c1e4eba5ecc04500923b2240fc6ed103d2f5685c832521bd2ef63c3854c976b1dac3bc854c97470934232957e974342fc886862122012e1628384c8966f4cd43fb479f85de616237fc79f0dfd0b7602c80550dca1b6416e4b3182064b4a590c1030a052c3612d84730ca21aaa543c46d2ffd28a60718031005e02bc05892cb311e113a4ccc31f0409194e16096c50ca653824c2c03b009a59c249fd5b3123b542cb7642e585520b92439c0f12f3121a6295853d0f11200618b81328f6f0c8c80046878f6e54fa15cc6750e1e1bc43d3935f13ae5ed4a7a813b92f257e2089c1132442135c90d411389be136490c405d803e01746c640f5983a35240788e3880bb03d400f813b00ba377c078811280bb007c07a813b05720a346e581b31b5e045c3c286df265a3754366876f037220ac02e8005082e186433493850d0e350c04f85d31bb610244398de910023734c4e81f118c20ee443448738c2e186430e8ba119ee07644cc989c90032a1c1fd8c208d0f185c1468005082e19a49c2878503661b7c9968dd50d9a1dbc0dc882b0c3233fc2e9989d18c2302c1dc8cf6857303d409d801f1b9e03bc089cd430282044a09dc0f5000a105c3c1876f027606dc2a6413b826e03d4021801f00d603a400284170f061e1409981131ad2350c08780f101de377c6e7847b051a19a415c8dcb270a37346ea83250276542cb6b434b800a105c3c1876f0a9904de00284170f061dbc2a541138086187430d8d0681eb007c08980f51b9e1a1c1a581371002007c00284170c2e18643348873123a0cbc5438d8d1bc2379cc4e8ddb0ab63304b338b36923b044c075801f123a33fc6a1491d8d0e19a41a581371002007c035806f00da001448e8de11b9a62746ed84090ab61104bbe892b002a5b8248ec01f1b1921ce3438669069604dc400801f18422a1c43987770ede1fec6e886191bc2379cc4e87d1187d21ce6108a87130904de3bb8783026e16221a5c113069611ec08980f5003e03a46e785070e9a37a2343c113069703dc00f8dde860b001420b8bb4826f11bcb2c41139a3a007e03780e9000a03cc0768305003e5a0468a866919fe34e469085d31a5e)))) (q (q (ReplayFast.packedGroup 6 0xfae23e850881bb0fac0ad925504661ca4a63844b1b6a0374c8f464f8c9e4a7a10fcd491126087a709c0cd30b65162701c05501fe32ba53fc3352dbd292e52583b914fd38068aa91470c7e447a6fec7bb0ff137ee08385029bf33bdc799855b1e5537de23a85029beb4c544104df18076010424186ef09d612b269ac3c71a6937be3f984049bdb0f6c1fe4de1855635226ddc0f92dbd354eb508325118622746a949378642567a270c7b508761c5c2f8848d0a1a24dc270401d803a36ea5dcc01d17712f4e00e8bd29bb7007499b4dd9803a5cca352c01d0d492e5e00e8b969baf007493e4633803a18ca6e1c01d265136fe00e98bc9b6f0074ca94db5803a61ba6d9c01d3081149600e85249b6300749cc4daf803a5f026d3c01d2899368600e961a960b007458245c5803a17124e1c01d1385148600e85208a3f007428f42f3803a0bca6cfc01d1da5366e00e92f4871700741c54d99803a4e5a1dac01d0769364e00e93229b23007499e4d8f803a4c726c5c01d2565360e00e92b69afb00749534039803a00e204ac01d012934d610e8d7c936761d469a89b29b032034c7443e9833a0fa499d4d7d90624c7cc664d7b847651f412d87fc906b20d43224d798e561c9c11b4851936221426bbc01d08f64e1a6bac16d028d2ba60808ae89adb1bbcc444c4780a6311a610c3371841194e67f865285cb03bc17242a386160a8a6b5c0f32fed233e12288ce8d8317c436046c390061b0a35fc7b10d7d33363c38ccc9acf00fcd0c4d658dd661a26b0c80733e9351642c8d44945713ac5154873809a21ca6adc7952fe108ae36c822a9aaf17fccff475f87821d7a697c78f1a5d354e0b495a29aa30444b54493d88b224f2041c4710105250608089409a970904bcd4d4981da5b02248c50f0921351e1f09a209a430f846904cd38a2a334a6a2c9b1252d350e380920c9a831b64ca74d3f806e60da69dc78f2be134e636898ec9a6b1e44af14d338f2252e2698c7a7302934be3d39816816b1b7405a4d2b80825c6a694c40d2edd349612395889a471bbcbe54d2184ea4bf268fd3ad2e150126251800d110a02f4003801300913476316865127e1311e07d8c469a37128c51c4d1982d2043c2af8b032ced345e43692730616570435d83a2856b0ad49fe4d158e061e8c21792710402083c19699a3018b0074217851b267a4c8c0624d0f8f926262686c5150b462932683c60d280d238e12188e305c9340653397b3144d334e02d80570b4632b63df858898db05e40bb87d698830d543c44c3f83e224fa61dc1d502bd308615382432ac530760769744982f05dc04f80ed2fea0e644589369115e000c0c84c0b8ade51fa5bcc17903d91a4e34992ec9667007494940e5a7d6039407085070a0202bc3929558964f0074bab4b198abe5d6a584c4772a510c060b9830125ad2c0e448892901ae004c21e4aff82e60c8c1be4af58812116420e4aed84b207ec18e935504692b7e230804101f605dc43a4ad388125ce2565c03b01d621aa556c0f301f63cc2551c7cb0f9a1de43b5926108a611c42a24aa18f821fea54fc5150f7e397254dc7cd0b0616240ad860a952f023404586ae95131eac388843b0cd625fe320897f09c12a061b094ad06c9297e8028fe71e7e402431f8b78949b1e742a44a3d88f6310251cc0f32ec928d62308469243928c6388898d127213aca2a4a2f92ee23ac3d6837330ea0ce433098569457120c38884e0944b0aac154916894333de47b982a71f21282e3df879d264d27ee17794a505a64bac46c49f582d605dc7a649ed88c6106242dc16f02da470a3cfcb9b16ba0f0c5b5476d838e614237fc16f02910d1e14a97e305350a960d9909682ab007404a939904ca1fda089c01d021217149cc87f6810f007402b876c810b03c426b80d8810715ccb18803508a1020619996a6809301042518461286d011e36586db053901169dd938124c5010e26b923c80473dec8c682b322b500861a38fae803b008c0aa8a4d0dfe1e7c022804701062b7c152938d010e0084040801d147a289451886ed008628e43d49027183a4552010c047009218e4c018636803b021c01080850f3e020c0aa82a5271a08dc1a3801c810f020c0aa82a5271a32b4042808702261aaa1a3d217056645fa040c08302aa0a949c68adf004632b442d808100862c643318b0280870a940aa8cad0085020654f8663153500763cf801d0102038c5268045008e3dac7a283251f150a960aa86ff07c628640aa83d707c627ec56f86ed068e0a9457d8a4c868f05541f1834685471e5415143478f3e27b2152c15507ba0f8c4fa40438102010c024808714be141ca4742a387726472041c023195a1e7c0408047010e141c5568083146a2a8438f82a324e22bfa151c0490086008c6568aa10dfe2c9c401879f146a293450587091512132c1dc826d09021b0a041c15510ae006c04180230dfe011c37586ed161249c4551408380462a5c5268791155a02040438cad0a0e1bfc021804909922bb42ea879f010602040238085010e200c40c89c9145649c42ef8ad31596282c30799f51501008e0118aac8227011c0248085010e31b438186af0c6d008e3cf8cad054628d427587110dfe28f437a84830102021c24f850302aa29340108047010a008c2f78347054a272449c898d09c21cd421986610226) (q (ReplayFast.packedGroup 6 0x3fba7e7d1df0b113b8e7718fcf08123f427a4cb75275e01347a4511d849a091c88e53b181ee03ac7d24feba4423b1c8048f4505663faa9d7c03d2cfd4e8e7e490c521b6091c997539d9a8e59ea9ccc0fb2442436a751cea3109d4e5e23f87ed262a21829c3c0412f1d4a4607b80fb1e09488639e801a9eef0264b854f3d81f63dda771cfd31dc63f3c9108f3c9c971184725417382e605c40b49036a18f431c948538588c210729b9c16d00914cf634086790cde33d28c8cfd92186434487b8d53208d41061cc918e9ec340f477f90411ec13dce02a8f729a3742947888d1b23293ba602c80949dcf466c23291909dc33ecc7738ee91dc23bb4129804108ca5c8a7b1cfd3257e3f2c7d88ee31fae3f3c0b68f628ae31534730857101294cee8d2855920c10dfe19a837ea6734ce4922845f24654ce6234845b24793d8e12980489dbb13cc2778c749daf3b747b180f701e23b5a7b1cf0101d63d8a76ec0f301f603b476e53378b661762997d0d721b640d42348b74a65b3dfc7a980811f1d3ece0bb816b1f654ca602a80ff01294b86406816302be4bfc3e392e0a64f51b4b3d4f7781da3e927add4ed1eb63dda39ec66b31fd1cee23f85ae8d671cf4359873aa63f45b4393931f00712c8e376878d16454c8e23c840d150e1a2c227531f815602cc0de531da78a1e4ca78417582e205d216bc28127e60b5a763c72f1d8e2eea98cc0ef1ec54c56357916d01294c4625e970c88db016c2368094a35b3ee4806804f02d646b297fc80d2b7220ecad74eeb9dd63ee4806803b009e05acbc3508ba0365d8c8455015a02a5b1c80752fd82e25d12812c17f2049308607c8c20a04b0d340b04f51809a3d420a5c10f02953ef622f8b74963340947e18fbd163240528d6c0412f0d410604c91ac82eb05d40b490409f7705ac0bc8fbaa5b705c496d939aa5eb1564b6952ed9de23bfc2328b74a5d704a40b04aa982e22aa296bd5672c8211ec2a552d38afe0592965c3fd080a0f8443052c582e6567409e52b79fae2dd482252b38e064ac63cd92809da73b4c60452a78b5e1544b6952a188e215cc94fc1810b5d4a4e090929725262f3294bc35d2efd4a4e1aa8868a2c3135cbc895ad1279456e31f8ad8a2af456c8ab8251048645828abd15b22ae091c8c0515b848a094c127915aa18f091c12990c6a523433c12290e4a4fb07cc96e5225869264da910c4610132392a894c321064a44a290ec3210775486e37385c930a54866aa98af4a42f05dcc91520d84a662a28efc1c90b05475e160823584ae08d28e1c24b06665b6c47888f3114622fcb518146921b62141cc889f121a0eea666c169066622ac040431b86363332753c373043a3a9a4d9c6110cd626ca008c2a9002131062b48c409a33137c68c51adb39602ea8c6c17310f545ce7b48d531f093cc679891731e6e12847935173894612949154f31a44a3cc42549240a2d33df426b9196a2cb3eb426c84d51f3d45262308048a28b180ccdd4e8984da3a22212c425007144fe0a9818892971c5c4a5513d81da3e122b1c50d0ac64cca319c8550c6544ee13a91338c2e1c0c37346c3891a1c443615123a9164ce2802c5150b42152a6edc0551bb53ff622d97349fcf119c3a44ce982e60c8c6744f9b820e11d4bb4413f88fa04fa496c62f1d8a14543c44889925a22221f5c1090e960faa161c1f30586016423c862f32ce364cb904f99825260927cbc80329093cfe0178f3e9f2307ec11c4f8b82e605dc7d84f7b83f6197a616c7b30f5e1ec46164f7988ce167a7b9c10101293b267648b9a99df092c1918cee9ed704042014f4d80ae01641b04f3f805a0c72796c66318f93ca602c825b01293c260ad8a808d0f0c243434bc18e261c443868bc09e0f072c2004ed397f617cc5fb4ec9b20e2e32763cbcb09d62efa761c7bf33593b066318ebbb27e3122360c43b0d812e0636986cb17013ade020803f00763c1a756cead18d230e41e08bd09d5b3ab45db83c718453ab61e283c317653a9e3d983389d471b54cae4cb3ac6a2e6a5d3ccb3174d3a8601a803706393a7e0ed997301c50b2e16593eb0dcd3a761df840089b7121c26d49cf8f2a0ee44e74e9ba26646a41918ffc840f07c412082072a165eaa74cd6331ed93a5e300955e9d2b1e242a284170009154e3d5930312ee52bc32085530fa53a4638c98dc9d1f46ac8e8833122c93a2e1b987ad0fad3a2638989909d0b1eec9b9938d28261fda741c09128e939de231841c9ce30f041514e698be6333a732cccf26ea320a730d98b0a9139762d1801a9caf09dcbe14e5384c6097c14a4c2198423792727c10f2d5127960b7845d13c939360bc962a9327184421d89929a2f0ee468b4e4baece128caba4e49822e064a723c6170f361e22720c2532dc538fe381950e91db00f40b880f910d500461219563111e0354007801111d938de08b8559029138d626c80d89c6703ac9d682ea9c630f14a684e2d88de5f62714c7bd0d2a4f4a3b3c4330ecd388e1c48e1b87b60ffa70cce1b1c3233944298e190bde66ec5c94e1b9c3638642f78e231c5217c424687cf31861c8c385937b07da1f1c65b8bc907ca056c6308c010a2a09b41dc85870b1a1b0c2d0864b19ae1e8cc184e299c32326a711c5ef3376387e42b801a9c372e4c70cc5ef3401385e0bd96e49c2b121c48185d72c1d) (ReplayFast.packedGroup 6 0x25411f8dbf141a348258ccb19288a1134c5c4b199b7e11549108ff916313d6e39783f92aee215c05581bf0a6a0a34a3486a703ba0bbcb4b92850a4e4b5c2f487311f6633340f188b311323dec7ed912d1dcf1cbc35392211d7640047e183992011333603680fb01da34ec7bf8f8f1ed23d4c7a18325199934867d98fdf03c64da44598ee711323dec8db84612079324e7a18fc12f2e3ee2486c61b27791cc60df85270a6a17a42f098bf0cb202ac42b872f0192030c690890d07fa2d2c7eb83bf107e20ec1ee83d71eb63a842d296fb1e52424c64990cb1d763b1c398995717313a8640695710e764a8c0478ea10d621274a34828b226524361fc828d2aee4a14a348fe3207e43840b6890c9fc71cbc35392211d7643d484d839921f52436870909921de3f4c87c8fe3121940b622796faa03311ecab250138f8e4c9a52fc1b314bd3fe69ad88b311325eacb8a902c9fd33a849514fd788fe11ec5a58f5a9f9340d439990449f8f514c96f487390e63d127bdd7ab218d324e8699035218a324c7e44f5b9eb6308277dc04f1df53d6e95f92d1217a3d2a6b3c04101f64502279c1b309e6359a055c0cd01553d562a886069dd303e407d919a9b7f03e47ad4d3b81f644f24afd5770e560fb44af4d2581fa4e62610cfd71fa508f611e8b4b881e3d6a172c01b17061eac1724a5f97aa4aba172c01b1a762e4211ecee9274502ae0558417000a14e423b85290a6614ec42b880d0e5e590406480c3037e3f1c52f85af0f8a3604c9090b70262613c41e86030ad606c4a8094d706324c1c95c8d211b7e031c2b88293052208f411f80a996962d440b8803d1df6308407c8f5503c62aa49b488b70152238419282e520913086910905e96974a9c0b58feb1fde401c6108fe894bf14ec299852908ee14e439788571f8e030c06496410156105c002880d011e059c0c383fd1ef60bbc14682890522565431a8a872e42510c37382370e1620f4071994314be2d2c5a8cfeb1f712d2e7fc8aa916962d4407d8ca494bf441452f8feb20323fa480d90131e863f842af81f10566137c6925105af56225c44c88a31166078c07d80ed26593f1e0df8417000a0fe441f8fc70d7a665cb9050c79ff204f285bc7c52aee42da7d9c1711f65123e0b5848f03c53d567a987331ea942de325858c9f170c8c96240ab81560b7c20b80050a7214a4299853b10ae1cbc32c8f8b2a5e0324aa381bf11b23f1c1fe818704ce4e5a7e3c80d10820f5c1f1883b1e92172cc294f8b81560b7c23b8f8b256a4b440c380c91b153e2e397964101560b7c20b80050a7211dc29485330a76032406181bf2b2a1af41fe81871b16351cc3080e30c96103c774cee9220a40fc7e98fbd22191af640683d710760f7435e4f49901a1b2c368884f0b960f5c1f181bf026263f2774c733220d13c6b938788881f03f498c40ab90ae1cbc278823f082e001429c84770a5214ec4069641081e3ba4a9786b124ce42dc214862922da1c9c951824b015636d4bba90d29dd301b411f93a325a201640c380c90129103e11f8417000a14e423b85290a6614ec406810507f63dec7749595037e431c03d80a705de0a241488d792bb21b9c20780389e5b099498a4d6796ea3f2a279c4f31f623fe47c58f4889e705b45ba8fc5255e359c7e344f189e614ec42b872f2c823cb47e4903521ae4cbc5ba952f09e24adc85b4f2d8e5e590429c84770a76215c0828f7b2b2a0bbc17c828d052218d45439443046e432c910910689e7215c796872f2a5e03a4b7c853b1ef63f2486b90b709e64ade5f3832521a93dee20b80050a7211dc29485330a76203493c82650f8645b439392a3037e1ac492c813105120a4421485a522664c7c9608f7aa19740fc7e990ef217e354c8654f2d8e5e03a4b7c8f2d1dba435a796c3fb08ee03a4aca85390a5214cc29d88570e5e0bbc17c828d052218d454385712886169411b8edd1e5946d6056864c801b00348da97cea3930944124824f235a44ba8dbd00d0e66403a8c9cfd30a6e442a773d1931dcd46d6442958ca24b46b48925107a56e116c88351b38c3a1e228d6d63922ad464e2308469232544961258253224945062309368a25b46b480d4fd79f921ccc7eb50bd89d24adc399932e9e2b419c8df91b322563c548de804f02d6119412680f32f9d2e8e8338ff7237e46cc8958ba31e2942e679f81b0a07b119480d4f4ba57e2dd481f4f2dad8e5904882903f1fa6438488690bf2196117cbd58b7506460cd4aa1889e9df701440268f4a82e705cc82690e5049a42e20b9c4e9257e05cc0358eff1df505ce27492bf256e3d8c0b992ed16ea40f2789c4e9099246dc78991b5094a3cb463d4679a25a09348e4420389422f9c63d8679040644ba785c07500e203ec125825322a24504ba48f0aa177128463d503d809240f277dcefb217a03dc0244eff81ee13cc7818eff0c4231ea81bc4f317cd40c627492bf2086411481b9030a09b092c12990c0a0975a3c12e98f52ed940ce02c8257012940c68189033207a07c431084a10412566420f501588c211a422d90149ff34134825832520c52f565ea8fe386420c8c85d4fdb9fc63fe41268fda9fc7092c1298fe2a55f4abc7e5831f1f8941361908323209940de8189037063e40e2774c23f1dd2431a9dbc5512d8d477e1fe92cb07c65a5a7e8cf5b1552))) (q (ReplayFast.packedGroup 6 0x464a398c72f173e1cc46c1d9d907f933d601e803f00763b92398cb9f0e620ff2649c03130a91cc642b828b173e30840358c930e6133363978ebb31d61e443e989bb136a2634436984d2f6e3392649c2ef328527aeabb92208e63070c29d84c91d6e0614295853d0e5e55dc3538c93008e0bf417c82ef0d52213ca178b9704761dec76b94650e6227aa649c1c30a76132439795770d4e20fc17292bf1d6e43ec88690f5218241148728eff063e013c19999d6984301ac61085370375308603581c0973f01ac1fc8294973b324c9b44b518e620b948864b19a05a16ba145c06b0e5e215c14597e10d7b55dc3d197dd0c7655c43659472851701ac145883b0f46185c40683dd07ae0f8c055852b028250b43c440ab8f46185c0e180ab2ad90a2e41d87a30c2e01ac42b880d01525f7431d847f0da21b4c1ee83d707c60a2c2d78185038606ec055852703fe1af2145c7a30c2e203428a8d811e7e02ac29b814103825eec0d840ab8f46185c0e181bb0bc204c485c40a9afc201ae42b872f015601ac4208839107a0a2c0c380a904be0e4c51aca351d8a4b7c1b54a35830e097c1c996670f46514c39d84f30a2a0d0c6c042e59b522e7c3358b9c81530334054423d88e24ee2054c72f10ae01ac145818720320fec41c80ab101a163c06480c30152016412c8d831b160e4cbee85a1288a0cbc1a192c9052e1b3411e967b303e36443c485350a7a06fc0e68b911b5228d4774868d20420b9480d4a359842546c822423dafba551c41e8841294a08f40d98a351b7e4884346901b1e8a3fc480482ab1d8d1a36554951b20f60c94828423db17e5d5430340a985160fecaa380c30e5e215c0358841030e406441e88390156351c279967b2fba618458c85af0c0615ac34681b3036e2ef41b58393047e02a411e468da50a1a3258cc18700fe024c238839306d61e1c20a8db4946b2d44610951b1f9113ce0c3954f0e7615ac32f428b80d60a2c7ad84f28cef116c51a44f3963216940b3808f012201ac420883901560a2c0d981b7177a0d941fe834b107a215c406872f019a0a34144829105de28f437392c109e608eca2187a30b9513ce0d98fdf0e5e3bec32f92792fba13cc66681e314be22cc33688991ef6405480d44f3a57e13ca336c6770cfe19b467a46798cf2092c1299150963301ac1458b191eb70734a804a5f9f66297a58cc72f10ae01ac420901905160ff40828839015606cc0db8bbd06ca0d2c41e8659101a3d6c066828d05120a4417c94651fbe1b9c5cb93970b9262e494d8efb1ed2115c2798fb3199a297e9b481e31fb62c6445944f3afba06dc0d98a5f107e432c818903709e53da62d797290c0663f27adc06b10823cb617783fc851701ac42083fd153a03341454ea180362d245ae8dbbabd62e42145c06b108262fc145853d0156215c94282ef0b961a32520cb7314822e32172cb7309420b92145ca9d10ae02ac0358841250a20e4c5f81bf0a4e14d42f485e1020a0bbc1454da98cea67ba2e5c28d28d10a2e406872f0c0e16942d08f2d20965f74346406b8156215c14581b3036e029c5da946d177a01ac0c383fb07ee55dc42786db0db259ec93481e10a36172c0d88d67070a36a26b3d43507252d465a58fd321ae44341288f4a80d702ac14581b3036e2ed4a3680a710ae1cbc5a8957707fa213c08286cb0db61b6407198db051a4f1c5da8bbd06ca4a6c93484c700d52ef63b98bbc80d71cbc28d854d0b961e8c0d886a7021a1cc48658fb31df63f7c03581e3211622cc45a911d113221e409c846520192f6601981b096a3033414581b7015606cc1eb83e30a3615343d18857176a51b43464a418bae2e62497c03d0082403228dc51b0a2e63f2145c0ab10ae1cbc14583fb07ee077480c9501125e17a494285270a6a14dc4af872f2aee553c4068a41065e1f1c35486cb0daa4a043c483431d8a359c8658dbf17b23a846dd8b5120e6413c1928aa89d433f04a8d902a97b346147f78bd91fa137c6803951b20fd359e0ee87309483149c29a8a40925f06fc6f8892f0766359cc2386a89be306fc942853d12be1cbcabb954f03ba359c35486cb25021a326b3c52b0a7a2906abb8187101a0e4c04985af0f8a359a4afc2d304b2257a145c65910ae1cbc14583fd25960efc1eb83e316922dac5a094b517311a3600d8b7316d62d045bb8a4117210a2e14581850a5614f432c80ab10ae03343464d67adf63486486844e925f1b4cd05483f8e5e1a9c826933d21c91a361fc81dd2aee041416f872f147a0a3417c82ef250a51a45cb93972d2e265c5e0868d0e621ce44ce892f00d620fc502823b13d727ac649c16b02ee419a4f5c1e313d622d2502c7c7150127ae1b08efb13d621e488e91bf1403092c8a549eb88ae2f6ccae85ae907f28046f88a0480d701ac0768d3b1efe3e3c7b48f53063e470a398cebb1d8e2e4400d8b7314822dda346c1dd1fc6426487790f907322daa24ec09f310d0a2e40681bf0a6a149c7ad83fd10760f5c1ee890d07c620fc397865910ae477c06180c925ae17a42f085d501561cc424e8dbf1f660a2c330847f1d4215442d296fb1e5235f422790931df608fc34689eb03c622cc44c8f7b192527ae7d989ea963322647bd49eb97222e646b389ea85172034a828b1905260a2c90486e70f0a04ce0998d8e96332c642d285a119b6) (q (ReplayFast.packedGroup 6 0x19b2145c1810e7616bc04984771f8e1af401995b905151af6bb687a304250a2e01981f702c21f1c1b141fb90760604406847f0fda595c13086b10f464bfcad785150515031e0068181101a1cbc42b81fb0d7a11fc50081412b7215cc063861707c64a4a500c6bd08fe07ec41d8857001a203439783dd07c64a8431a8d37018e14d430b95ae930b07c4154821e8d7b07ec00686bd107f0f741f18bcc8d7b003442b92a103f61cbc31a85e90a6a149c1ee83e328fe6574b5984ff0c463aec75e463587ba0f8cb6e81be83f707ec42b872f2aee18d435e86a68c6b00340c08057107e003442b92a10c6a050429b852b0a7a07ec0c08057101a057c0b087c70d521b6436a84150f1236d40cd81df20260702439cbd51f8a3f2c18f8fcc8c6b18d442b800d0a6a55dc0c088730eee1f143e3977f0b5e0b6c97092eb006600b404981df0472351c07148ddb2a2517c3c68c0e90e718d429a880d001a213c36a95af0a4e1e240fd885725421b6420a818100ae20fc43940a994be02a47ff8323226921ce02b92e102c236d40cd81df014a06ea31ac1fb0e5e2ed442786cb0db218d423d862b09fd18d631a81fb176a213c36c86cb2fba215c006818100ae131c75d883f2aee06040df92eb065e48848df914b2036092c962463583f6215c006818100ae18d441fc5a10cdb366c1fe46358cb22ed442786d90d962ef4bee9577030216bc23d84c7132e06042d7847b0b1e1cbca3283fd037e0b7c975832f0c6a21cc760866d0772006c3d58cbc8c6b297c4c241fb8e5e003442b86772aee11dc0fd927907f907ee41f85330a7607ec0ce81be83f720fc397800d10ae19dcabb8417000a14e423b85290a6614ec500857502b636040ab98b1063a2f047a481fb0c6a0ff416f8d6311ba28d452f801b194a2ffa52fc0a906420c7c7f04a359d1e261246ec87311ba006cc258bfe91bb488446e487390e6488487a900101f62aa2439d22110e5280600689f590ae11dc94f4985a3563ffc89a91f304a63e2a46ec7b7170a44ba439c7b7226d20fe0068677082e001429c85290a6614ec0c0880d25c215cc2ba992132ba56bca6b98fc8cf333f46828cf68cef105c00285390302203441d92ff2b5e31041f18d368c5717a426784c70196141a278cbf318322ff42708bf8873b05c4706430198c2315c62884e118b905ce0bb9364815344ac7fb8325235501ae0298051009a3dba006c72f10ae01ac00680a9030e097c1c987c707ba05cc41e97e1146905ce0c3825f07260f741fd86a901831b2c1ce40a9801a01ac406872f0152210441c97e1018214f4295818533260ff412e904b05fa4e5a060c72f101a215c035800d0152210441c97e1107a17bc41681730baa17ac2f085e90a6a149c27f81bb07fa062c76b82df2d1e09748258789026254cc330847f0c561abc18381f70c3e02cc31e916d32ce0bbc01c8d9b0902101c2088d3f02ce368c197830103c622c44598923121e32d448c80c10d6637c44ce83cf07962574939826d0b7623741d440c19d764e14278845b087e13ac26b80c11db513c68d891dd0642402a180cee32a363d847789573207d02ae0178bd8815302ac1fe84f1015619dc295853d0152003439788572aee0c047e38361101a0b7c82587c505b60bbc5e098db1d4119de278853d015602a4006872f10ae55dc18096248cdb006c666866b193613ac63e44f1815655dc054800d00d6215c61081c307fa14d4397830104ba5db40e1802f00660a0c17785e1328606c2180c47f26c502ae006806b015614f42958141107620341ee83d72cde13c2145c83b101a185c3c483dd07ae5c9a055c83b015200340358857101a1cbc0b985350a4e0f741eb83e107c6243405595d7051611fccf1428b901a61841018093011e2c62101d76d2a6646ca0b9c06b0385012612c83431f21003600683fb00d60a52006c28b10821cbc6c1828b108201ac42b80490a7614dc0c281c11dae00340b983fd047a1cbc6d498b90602368c10143018cda19dc91884592445080e2648eb706024cf41018a011e29080e33c8f0b04063c4a180c3011dca2e72180c30102d605dc4fa8f1320d2419477984d720b50c06b918eed26d10036035828b009214ec29b81c11dae215c0c2823d09921cbc87f800d02e636a4c5c883f174505ce024853b0a7a51a2006d10122163c04870903f001a438412590be80930a2c420806b10ae1cbc0e185350a663bec0dd81c30bd214d42998ed702e633d4bee83010ad60b6ca058a5f1f663bfc77081e310e622dc7758469009226147a04effae8a3dea180c3fd3172368c67a830114bf018403a8a5e86033ecc67a81e310e622cc45a88992e560c047bd804f1f6d05ce3978efb2fba05cc7b190e1209a3d2a77dd4691b513b5e074940b1dad3bb60298f509dcb014c02790829d771cbcc754da988fe1ac4063808f04792e8e76e922122063c0c822937321c90a2e035828b07f60a525cfd2211d8e43ec86d82a7219d2a9e11f823b22ad27ae8e491248e631cbc30c86a72d5900360b684a900190c0699e866d10f10a2e145806b10ae1cbc5cf95770d4e1cc42ea85e90a6e14cc1fe8a3d154e3ecc4f5830101f6078c45988991ef63f6c80791491dd90c065d1901b1e5e0c048a548739f663b5c0f188b3116e22647bd8fdb203621cc8074aa782e643e4870903f154e) (ReplayFast.packedGroup 6 0x1e743fb81c30a4e14cc95987891d8a011a655d9171092170caaa4ca5a1ce411c19a90d098af11fc35782612f45010e021924498a327bc509821d13ed2fce24a8606973b31448d344b7973a495c25b860689972e94262c53b09910fa638483e90a66132a25bc3e3173a17a43978bf32c8620fc00684b70a76611cc6488d907fd12de2f4880d0696315c23b85af037a06040c384b7098a0764b3d82bd0805315ec238bb51091310679d9027223634b485a4bf3973a003439785ab0bd231042838c570a762fcc2644c5d82d605dc8354c57973a17a40df4c51a2ba18fc8cb4c4181960702610c6cb33212d2e6df8b4a802346748bb91c1211a3e94077816d0021306688e8c1902d64da40768f4322e63dc260cd07f20ae3ee47a9904f056605c407693a08327443c857908d1f4a3cf40b58117013e064c0f14c1787120f745024b9d801a2e7429b85350a4e178460b883f0c0e20341f181bb07fe061c1c989b1319259ec36a952703b1305e5ce85e10a6e00342d581bb0c0e2fce1f1994917ab10041ff81051b612e760df853d0a7606140e0872f17e62e8c006883f0b5e1ceca228bd5173a0f741c984050b962f625cecb9d17fb2ff41ff4bd993d62f62607ca4117092f565f9883f037e06140e0800d101a0f8c1ff839313626324b3d86d517a92ff63e3839297e72fcc3ce8bfd26ee1eec4db85ab2ea600345ce85ad038206fc0a094cb07ba0c74b93802902aa551a5fecbf30c0d297e7d0919901de297a5fcca9915e2175c5664bf387c61eec00688490daa5f442d6879d101a07040df967b024e0764711816082ab04140aa4bd985ca4912502c9b114092f5663281d8978301fc03d85ae973f2e7c7f94ba388f63a0c2d74ba1a71a508c2014b9fa04e1ccc80e4b9d9092645c36c9752919f43648218f65219a438c15488ce970b49048d1873324a12dd61f18402966b68248d34193a6da064a50cc10102a91e16846901d26722dd2355c0952e521aac014831d1c8d1a5e34b80948e631cc450c878523152c6695290dc94bf42248de91711f4226160b68984946b071ca614a25809e4212500c6cd0dba131a4fac6cd0dba133a0fdcd93084a07ea3c2c2b322b104ce3c2878302651c16090870493d72dcc2758b76930b0cd4008495f809e3bb2497c18125d5238e0f98d7891bb27ac8e49121049a460246cc187072518d60c08634907f024cab7483ba58637448c68d688f6f09947b94731944a286233cc17725c919de12e953325be53da32fc6cd0dbe0a6a31ac80d02be51fc3e395ae89e7057cc61816089e31b44a4043019b220c02266c47108a50fa638484cc86031e8cd12803885a75ca4b8981b0847b1e8cac841f5a0c646a419b915e81eb16ac3ce96251c7e083c10895412e520c72063c6d1312d01ae294890d0861008e19092c4801b1cbc00680c70fe20fecac592a100462104acd8839107a15bc279865f047a06042b785af01260e4c1a2832f08ee11ec22b959b2542562c40681d305a601ac07a853718ca1b3430b86dd2cce1cc49da84c703ea37fc71c8dc11c3a26146ac41f58c2e48849e68ec681eb0b4c0df85e90a6a149c3c486172cce59f439893b501ea4da40b88feb1afd008e063800d0e5e07d401183f72aee553a0fac7f1254206040fa8bcd02c65b741fb81bf0a2a15d429a8ea283eb20341a287c706921aa436d86d90daa21a40fa81bf0a6a149ca9341f5868a04a47cc85151b0214d4bdd94bb31f9008e06387f1001a06041fd880d0602008c1fb81df03ea65ac1c980930b5e15d4c5883e9109e4c9c07186d503763cfc43441f5901a0d143e386a920261b5443481ba8047562cc3092a10302015c4068129038e2ee40e2819b12be01ac278825f07265c7435e834502b64dec0fa88690b5e503c22b847b2692008c49792211f4644348cd91751dd2406c0b888e2804734949108feb173e3b1cb8882e1004513c6094958b254213c4bbf88d9109d13c602b83450d521b6c36c81ff03f50c06063800d0fe206041fd880d082e14a423b85390cee00142d795270aea359c427428b82e24da20fdc0391b221052063c00d018e15bc0fd8857051507ee063884107fa0034063856f2b3607ec11ed8230c0e17840df41fb801a0604063856f1076215c11e98b90cb2566c41c883d13ea5f74420880d0c0213c429b814103821c141f280cd03a615bc0c085af08f6115c11e959b0b1e1cbc0fd835710d20c0475e8e511bfe39b418f86228603488459a8eba83f7265c9f482df27de01ac3c282ef05120a445e086e709021edc39c899d10da07ec180801b0f1a206c910920f22963e8c8df90ad0496305a180c6790c6a0c023dbcbc1132e1cbc9108ebb1d823b1c39b826d133a499443697b727bd13c60638601001a06042b7883b05be215c2d7847b047a62e432c959b13ea5f74420858f037e17542f492850f6e02a427888dd1392263491086b28f6f3b749108ebb1dce3f8c3db8c15213d20ee3f6873a8c6b483c856839923e507ee8858ba1198d031e006818100ae031c42b828b0b4207ec41f866c83f700340638857051615d4a3685a125421964406872f107628041ee83f907c618d40fd96dd2bae455c0dd8d370a6a559c8ef810d2b5e5a1403596ad01ea66746554a01801a031c42b828b0b42060402b866c907700340638857051616840c080570cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d43c2847b020e1cbc2834785801a01ac07a87bb264e51742669493281210c41eb93e7077e14d459f8b7f16d252d45a3468d8f32209231ac4bf09fd14d68b293091f5910c607a800d00d60f8caab967b03c10a2699c8fa524664234921919d01de346211cc0f101fa3df2008c239002103d6035800d101a03d4218828928fe60ec3e3812b108e1b5431a86d52a8214d46104289801a01ac14480f5086206042d7847b08ee523c1f1884c886303d42f4800d08620a2403594030f0a0b6c34647dd81e602f2218c0f50e5e0a24006806b28ba315c9fd84310f0b0a24035800d2aae149e1f185268d1b50bc0de40f581ea0a2434681c30d571cbc2e4800d00d65174ab885330b8d1a3607a8289001a070c2f0883f2712257a32ad0610c535d8c7f945cbae62236420145c988f655aa2e3d45317b103d6006806b3376555c144872f07c603d427f85c7125e636c0f0808b0f09171e006806b3376555c0ee81df03020584016810d01c603a40808b9f2ff22c62293c2db31b5146e1258245223d134628d916e896f13547fe43ad85fa0be4169430182e205dc7fd428980d60034a4981bb0f3a0bd436a87bb101a02d41eb83dd0386149c2f0812f0f1102d6035800d337901ae25b806b03660a2425b806b036a02d4265429d88f61322144c4b700d606cc035872f05122e8c0c2800d053a18042d7873b288a0c0430b8bd8860301ac144829d0c0206142d794450e7614f429d872f174600341808843075a1342180c4b700d60a2414e8601030a16bca22852b0b924f0c39d8bc10a7a14ec3978ba3001a203418084d18c722f621d6c06b030a0a2414e85af0a5612dc2e493c3178220fc006880d17fa0c06295853d0f1207dc582429d853a003403588430f8e0a240c2883f07260ffa14ec06b0a5614f429d8289096e0614006880d107e1cec30381cf10921b2c36d940f04060a72144c4b700d606cc05a4239a11a45dc19a91c0816b01ac0c284b7001a1cbc05a87f30472211414483010d9a1b7cbc98b1f0caa134414c4301801a12dc03580b50e5e08e414485ab0a5614f43dd8185101a1e241808295266a45b46cd430184c254ca144c4b700d614ac29e853b0f76048c4068e4728d20eb41ee9726847302d43f985ab0a5614f43dd959b101a4e344db88490d961b6c36a878904723a1499a9654847314f429d812328d2632cb9340b58a5614f429d87bb101a514c3fb80b5109258b4295853d0f123b141fa8294816b394c36a80472a661e22035c4b70c523d6c25b8629036e0d2c397800d096e01ac11c85c708fe18a4406830124f20a24bf3938d0e4e1f0c89987a30b9202d42e583ad2a810c060358239096e18a439780a7069620345e08da92ae21e8c38187c30262617c18045c7839e4e34ab84239896e18a40db823888630b947d7911b212a409c0769762847308e40668628847301ac1a58bc10b8e12dc31480a7101a1cbc5d1823910862114218868d0b92068c35587dc92bf236420247dd801a2f64a2285af030e1012355c0a705123062346c5c70c0d10c61a587a302621f7211cc62900d612dc006872f17462f042e3959b271a1a3421881a9099a08e45da88490e561aac79e8b50847300349c684cd107e11dcaca82390426464479e86aa8863645c3b5877b0ef22ed4a328e61192610c2346d347014e08f43ee828d0346303a2e3c06b001a12dc0e7938d178220fc39796430c52029cacd81990fba257c5da8bbd10920ffc46c832f06d6238c2e38f3d24421a34813495f978211dc5ea47dd847a083c1804239847226c411b478591b23daa314c62919991aae4f59233248a1e143408b7c8c531cbc035800d096e073c9c69571107e20340e185270a6614d41ff840111b263243e3904b008d171e910911a81eb4e3423f9279174101ae397806b08f6559407a457181da03cc76f451b866a421a1f4cbcf178a175c5dd438faafe3d5a07ac06b08f6003439780f51ac637ba07ac79d00d611ec3dd84b7001a203439787f71d6a0e3c1f480f507ea0f5c6cf829502625c9c3c485270a350fa623d81cf2c3a141a07ac80d322e21242e385c30d961b6c36a87890a9a13fc6b18299085e3b12035c4b700d6257c2d680f50fce1fcc23f87bb001a20343978571036e0f5c1ee8405020a09940aa851b22da1aaa035c95f00d62fcc1f4412f825e42e2035ca0507ba0f5c422895f01ea1eec25b880d0fce11fc30385c70b860d2c2a681310fba01ac18e862903fa486a502c95f01ea1f9c3f9847f0f761f3c25b800d0e5e4e34c8b8cab0b8e170c2a68403266a187c31789eb203a453467791c0936f4e34d118a0492bf003425b81cf01ea15c63f983fe863306b418c803881eb33d4066800d0f761e743fb8eb527a633d425b80a712be203407a884507ae0fd46a78131036e06c428d85c9136e153418e806b03fa44ca07ac7bb0f3a1fdc1c78eb50b5a2034c8b88490b8e170c36a8401020a06a407a857099eb257c666c4b70c0e170c0e14c1985224b1a4afc7bb096e00340e7884912be0334cd7955492bf4f9c25b8ccd0f7600340e788490daa4e3426681cd2fa21804acd85ef101a4f4c3ce85ad0fee3ad41c7823b033a4fa42008bd5020a0a340158a8301ea10c47ef8cf52196257c99c8c19248933d67638adb04da2a6455789931585333625b87bb001a073c42486d5101a) (q (ReplayFast.packedGroup 6 0xbfcaa39997040207cc5f48b8f09fa5144756801b0ed62e8c70e8c93045638d46e18bb49c6b1bd4ae588332f6a275c4bc8e353309388e71186049c6f217ca4f4e238c1a367c0df85ef0282084418a8c8700360c54ba986e5037e050492b83db0382388c6fd886105de0a3470d967b03fe40940ec4e2389321b6424086d105fe0ff4aa3999706da080496f981117d251443b5878b0456388c71b8c8519ce573466f4e37ab961e9c5f5882f13ae274c71a886d24c64f1463d4e359006370440b860f0cca263c630826d1791388e6418ce52b9a337270ecc49190a086c6134e0d90c2516c1ff4dfb87fa10041c488609be30f14caa4dbf98ce301c679830b078a36fa41ad4ab015236dc1f48c0f06160f146df83b91069370e63483b91811370662f83b917fd315e6798ceb19ca315c3318cdc9b7f333c35f8cbc9b6f301c6d7cbfb0bae2f9a6d4cb6b1b472e641dc8b489b3f681430244bb860603e425d40898112141a6b3c32115511e06076832125551dd60a1879d1acd0d963ba878106c9360e0bc829f853e52826bcc3c52511109638484f12692133c13d82770849359e2e295c49ab30bfc37e89a10536394cbf14d4f85fe1bf40669919038613c413d82770246109426747e587120fec3edc7db0fca34fe0fe87888fc711d42674495892a13fa3ecc7e30fb21e22696c5171499153e2a797529a4b1ef41154d1f862a1f047234d198cd63182683c0ed310d20ce61688329a0b06cc2a34cfd87722afa67bc7470e96101267ac0c9021533be1c3838501293336ce08d0698971e34a5f4beb8f4e570c3ea485b8f1e1f523bfc6f10efe517c330885b139259d43a9485b90b60ee4630866518952fa6af0964d0ea52e3e1ef981090b72fac3328be8835f06bc1da48358f2a20d227ec79d28a10bd617a885b208513ee27e84fb01290bee3bc8771171e1fd417d86a3259d322e13b8038893b03b424e4289893e202c06681c1051206740d28ec9269644649248f390ae205e46454cab9cd233ca52aca5518d12e8e5d18c669173304cc9442ed85da03e445c4c9399be317c10d8c30976b31a46048c3919ce2ed45e84ba3974633ca3e4c7c9341d31c66768c63043630ca637cc290bea30ba62bcc3719ca448c5e74c1987aa0772607cceb1996175c63f4bfd800a105c06689f481cb040c07240a9815231225f9d087212a18fc82c4bd988fe11ec3a94bd588f65f6214ec47705392ef6002846508b23aba5dac3730ebd2e8e10d8c3681b71c9406d94a497434c349bc49c598ce2f3cbd98c368a0b141440e89c112b6497c4e24b9fa4ea38c25bfceb315f92df637595ec96d35e84a8382ea9433015450c4b2baf422cacba74b5181da5b7a425c7c510952d1e3978d62967f49fc1754b3781e63052590cf1118de429258fc92308812c66397955095ff22c445988a3196a54540a44aed822e5d62565c1172cbd28963c6931281ef03dc8a44a0581f6347a41ac70f106926c62f48dc2863306ac18c497f8de24c7218dc313063525ae0788e3492bf05e471b4125824a2bb2471c04d159523761258afe91b30904a84414b82d2052a207c0f9081d21360b88fba89270904a8844278926109a05ac6a10169209e12a88e2904b1bbc4b5479982de6682089c47b02251e1638b897e85731e4415c4733902236ba370c7c91b6d1b4e65184eb19091aae0298a248d1b1b3c37084ce8c5746b446e4609813e39222e5c0fb2ff11726c3286248a9b016c01c8d91081a15322e3c7a32b7d149e985930f18e1140e36586d305a9132e8c392010e6647c217ac17702d641a2144c19d0352182211ec0ed01e63b620fed727063a07f414b42119a725d4a07ac60524ae13fa05ac2111c7d02a662c85d718cd01ae17a80cd05ea003403580a9086203d411e853b0e5e517405a82890b92171a11ec1b304790bd6054800d00d60bd4218d82333761c1217ac0a90a6e14ec397800d00d6517405a80f505122e9426585c72aae0f8cca1423daaae635207ac2f5019a02a429e800d0a6e0bd4413806b0366287c07a80b528ba1cbcab8823d181d03d617a80a900d60034aab99bb2cf61c1407a42f5815214dc05a84cb0cb2003403580b50e5e0bd423d85030116172c1ee895e85eb003403580a905ea14dc05a945d0e5e55c45c28a4109e2501217ac0a9016a0034035955733761c14293412f88f62c8205ac06b001a524c39780a90c5602d4a2e82f50d961eec29d853d08620fd43fb40b5815214dc05a806b001a0bd436a86d929261eec054880d07ba0f5c29e852b280a1e2409781c08c5702a435581b9001a01ac17a86cb01521aac34680b50db2517439784050a76553c2d594052aca18ac60746ab80d6003406082f481eb06cc0ed40a981ea02a4006806b0f0a1aac006806b01ea02a41f18785ae625004a3f892f321d1aae1ee947e847b11ec6fd40a9815217a411e443188fe1f9c99a828d0c750a2623f9278847b1e1405484310d560a22054c0a9019a03d2054c00d00d610c414480a901ea517439785c92ae20a3411e8bd881531cbc054828901ea03342e440a980d6003417a80a9308e11dc36c945d0f76524c144872f07ea1e749a88b368153003403580f5051210c4a4989eb07ea0a340548b48851303d4066878505b61cbcb7c80f508625404006806b28ba13343c2872f2ae227ac1448b9e8f0b) (ReplayFast.packedGroup 6 0x11cc6904b858a2e15225a5d1f70ab641e21a3c709068d132e30284ca95cb1e74a2b4aa78cc25892517c4cd145d2a863c88e8a94ab155c2af90748ff71e6c34f92b308ee1fea2e4c6eb0b9128c634f842d2565114601b8450945f4e3c22a49d9887624e44c084e715ca20c22a5c7790a9527160c58d78935f1e343e94985856652724bdd1d9260a5332470c7a731b119163cd87f48c831bb43c6866b0f52191459189c9138e26044c68977311a190439a98830fa6090c21b84ef19851b1e4e0925f26f227244c689810f5e190426a86c68e6347a48f3855920e11a2e34587312891233e24186ef2641031638480c4906f183c3ba483592f66132412cd6117dd207e3d18310902b0c2451747ef90ae527a3f4c3df13f51f968fd907d0ab2480a3f1c6ef14611e1621d87848fbf120c41246918e421f2c3488fb508de5ec23dec72505ee1dfe42f974a8eeb1e547cb4731ad8e4aca355c7950f262ffa34ec7bd0f36577a34dc72505e2609a313c3c5173e26ba2a7c86f1396207a291ce3124ea35e227ec5f11939132e5d3920289772714679449581de2612210cead23b50f2600d92212cc50ececa597b4876321340ba8fd4875b00f4a358d5085f715c40758f6685eb11ccb758f288113024404442eda27609d4b1e42858d3a1a6c04a41fbab420ecc14281fa85d30c54b08427f86c22c3455041938c9a00c4bb741238dda525a07ac7e90fbe1e22055c30524ba03d405581231b4e3b240ce83e5037e1c1460c4123815603d46d3812326aa0ec40df81c10e0a30645cc8b9b17062e345a08b5d0f621c741e3883713a625749c980cd16e5048e05580f50246491c8898179033a064c0d98f3501e607b44598cb50512444c79a80f31e6a02ec04c80e71f51064e889819d0386407c923817923fa4d3c13f96971f5203b455481ed064222cc8e388991f325eac84741238246064c055819d1b4e2902144c81107a60bbc13f83fd052a13c4060913b1d89064e0d980ab04f2369c40589b129f20a0c1fc82888247070c055819d1b4e033452040ab81ea02ac0918a1f174d048e05581c1037e03d406680c30192287c09191fd14823a7c38283db03be038cae38731069a2412091c0ab0382032406181bf01ea048c85891131b52079c458890f1d3e1c1419783db03be484c071839905420f22091c42101ea02ac50f81c10192030c06681bf015236dc1dc8da902460e640c9801b1d3e1c141ed8e3703be1cc4071419381ea02ac50f8ccf0a1a070406680a9061652ac3d88cd50f22189c1ed8e8d28623282055c0ab0332064c07a82e9093e03346a784250386050c6cd842b099211f45d382ed0f3a1dd42a283fb0ef24f4a176c861223249246c18f3885d302ac0c9818b01ea0bec5d391fd23ee43cca5580a91b6e05e41748835181e0bbcae383df09fe4e0c26587ef05e90ba60f388b711c21cbc17f918701f20bb425d82e9049237c46df42fb88420bec52a8ed3077232aa17dc1232226491c0bc81e7116a254c1d682fb0f9e167c712846b08ba48a49269237150e1a2c93043ad83ce22dc47088b512a605e439782ff234203e417684bb05d201d41288dbf0b3e1e346e1871d17d5048e21094ab015236dc3d883b91906333c28684870b7e21bc4ec99d5194102ae0c98ec901ea02ac6d48a4123f902ae05580cd0e12070c09181431b261094c1687e307590bee430924e8327067c0c980f505f5108665e8c5307722fda17dd405280e1b44372849b092a32cc17a8d2d09fa5b1c0d981430536616c21082ef281a575c3cf83f31f2634948b58c29177e087464d42f590c2480c92181ff9d8263ac1dc98f8832703d4a0286d90da2501c29182ff09e214940d9999717d2151a07ac0f51b3e153c30240f58c0a1834d0281bf03fe1c1492b82fb1b4e03d40c981bf0e0a495c6d3880f2ea6050428b8211028613f436884992d8e0bd4ae383df0fca4e0a17ac6d109fe07040648ead2cf6076417a836d0fca0fd46de9547170a08046318ceb180665545e542f585ea1aac17c83f910291aae355841703de1b6436887cf2a8e1014ccb8b4b03fa0804aeb970d2e4252cc4678aa708ae315c60d9368832713fc0a1819283ff68140e080c3037e0bec398860d2ea60f6cb3d86e5093237ec0ec8141042236d41468c8703fe21848128e1a8e630bbc1ec8dfa88430e2464383151b6a627cbbb84211b360a5217dc0f5340a183417d801b038202e492b81bf0dfa0bfc6d385ef2ea6050410884810db21264aa3999703e607dc1008be9171e5144b3d876b04561cc470e8ead1746324c37a8c4b0efe2ed2398c2ff07b64fbc398836d178e2eecae68bc89b831bc4c604833843630ba3edc3db19de0ff207ac0f51b4e181207ac0f50c09189e5d194ab0152387410d85d7185d0bee42f81c1037e032417f82fb080a17441c886a532dd03d63068d9f037e388c38281c10bde5d4c92b81410422050c71a80f5032613f4368851724ae203c064862703b259ec17795c70fb64e0a313c417077e0f7c31382f907f20fd440ad2590ff9189eaa39997040207cc6928c570c4e20cc6348ced18122f444cb98048c4f275c4e9897910da189c9e28c5f1a2e2ffa313cdc1102a205c3134193803621845d18c710326383420041938dda16c40eb83df03263b1c76098eb14d61b4a71ad75324ae126436c84810da2))) (q (ReplayFast.packedGroup 6 0x10471d80b71952599c72a81771a06022c12a96f91c421cbc028928e82ab005c182834b030a04cc6f18005002e3b34232801f003a105c36a86170d9a304c3a9874f2d1e0fecb148e051caa2b5490b4133802e378c00f801d000a010430b86192d6e1a9c192847f026638ec39797171e5208fc72a8e2102ee01449478017000a11642308ea90ba63ae2099c01d2515044e02a805b002e001420b8a01003a373475e8d5f0942325454940178bd6005c03c807f0bd2140436686d5003a005c6e681131ca614dc09981550ea60fec2574155803a21840068ae0826f01e403f85068267016400e8dcd00fa372402d8b7e8227007402d80570eee1e0c66d8bc11a122b0a00bce4902260bfc00b926b022600743bb86d502aa51bc43041138dbe1b3414d83ad0226007400284170eee1e0c3be86170c321dbc734862b11be080c96f926b012606dc0618d8f026604dc0868371107e2ef468881570b861cbc6b78dd51ad23744c4e83211699170e5de8137003a001420b88612ace00346e78d6f10750eb600e86170c32237c13086ad08fe04da192c01d1da1044e36a87830d9a1dbc19281130ea24b5c32f4113803a185c30c81130d4d0c9636a86cd0eaa055600e88b8802f005c0aa81b92d1e584a0aac155002e19e433485d3177a33fc00e968f064a1d34b5986231bce396c703801f049635c2192c155002e5a3c33c96130cd25a3cb5985d3177a33fc00e86d5036e0eb4d06862282ab38fc3bb801707f61b541fa88490cf20e7433485d3177a33fc0aa81bb0b861fc20aac669051a0c9447793b502aa37a233cc0172d1e005c33c8d7f095f12bcb4796132d1e5acc00e8005082e2f6c0db81372ca233fc1d692fb0c450eb673d8de71cb6381c6c38dc7003e355412583ac8cf3005c2578e3f07f61b54366874f2d1e0c9676a801d000a105c30b86192f060c9460644af803a1b5430b86192d3e60a4353439d821211ec6d84017802e06e432f4113acc233da00bc5eb026e0e7436686d5002e1d4c5ec81131a9e1fb40dd439d8226007473486788227101400b86cd0daa1d4409b9651177a1b7c33e88df0cbe4d2406481b72df25a6c6e796790739005e09b9651003a185c30c847f0d4e12bcb8b8d9f047e098402e8d952cba5acc20280171cc24ebc0898d688fe32ee430547ed8b862ee4ce446799a5a21820aace23022700140208e36803b2ff400e830502261fb40aa80590cf2016c02b8d952d1e1fc45de86791b2a37446c68dca8fe3016c5de80050082012c02b805d26d105565fe8155060a06142d58d9a8cf319e412982471c1d19e672d82451c4d05565fe968f0226055436f830525f228f20aac15517fa5a3c36f92f882ab0c1408987ed000a105cb42801d17fa5a3cb5987cf0c32186cb6a99d119fe217c002804131d6377c7288dff003e092c33c411397fa1ddc3b78ac7003b2ff418287770ede1fc40c387f304c6599c0aa847b021200740898b9716ff001420b86170c325e0c5bf4155860a1fcc3f881550daa1b343a7963f1da9055618281870eee1fc43b78bfd0b56599c0aa96129aff06e4b0943259cfe36241928e0897fb35fc5fe85e91aff35fc1a5861711be482432f81410186363a6b7c0050082007c6aa999d251e35ba6bfcdef1afe217c27f4d7f860a14dc1828def0fda001420b96851b9e1fc402086170c32187430d876f0c565b54ce888df0426482412a865f1a22030c01c810d107666746aa8d6f1b0e596c6bf4d71800a01046b84def8eee1dbc6f787f71cd3599c46f4def9bde0c12730c00508b211847524dc9800a105c3bb87830efa185c3b782029ae34da46aac17102ee35c21cecde91b120e746e443059ca60c1267fcd5519fe3442729c1371c9306e4b374ddf9bbe3aacc754e3f837258b271cc07f00f2140271bc01f26d1373e00f8ddf01fa373a71ac1d529c93556029804d1aa9388eb4e96aa8a1301fc03c85089c3b1be4afa4e0d88d654626f8c01b15ae199456d4d9f8daa1b346cf4dcd80fe01f42574d8d9b9a363402e80050082597443b88d1313a23626cacd951ba205b46c64d9582d605dc6ca4dc383aa608a209c413327536fe3918d3e9b6f05b40bb90469b3f15bc6cf4da99b221522426c84d0475367e5ec929e9b070244049839286d70f741c287c706d5353e25f963a9a7f1d5cabd87549a5b21041fe49eb93d62e52428c6072fa6182a1b5c85106d5152e3b5854a9a4b1b8c14d4d219d86282c54f8473010d330e28a96fb172e161a655c7a729be1f5a310c62119b131be1ed839298af092c1299154989700f40209010971f03ecbcc4331959642aa0fac33103ea41b419a9162937326e46be87fc85f715c417d8f048afb46748cb8f7d232a4584852457788ba118c90f43338afa15dc5c7433183ea0ccc1989054983719449d445858a2a3a542a299810b0930665df8bc50bea2f4254bc4a31b392a0628a8588909b1f3454045218306689a0bac84d02e90c6618c85208ee31dac3b8858691b703c426c94ea8f33013c3cc458391b6160a34bc10325510ec60ad83db03c105d60ba83b102de3ec217ac2f50ca22a5a2d3c5a90b4e025234ac6950d2d303e6378c3897d3006c6048bdd04362f8a5dac1271a7d1cce8948fdd063e3fd2324c6490e5906b62d185150f7e3f3c0d68732973f3d7c87482b321911f8623387e0971f) (q (ReplayFast.packedGroup 6 0xb7c59e86ed08263184a2e926f0e2627f44fc87370e721984340867f31726184cb28033168a4b4c1b9906b21ce3d743834413906a64ba205c65907c60f5c5b84333a67e06fa069c3e307ae27fc1fa83e307c20f741fc80d313ee45b420583a908260ccc9a38a3e88274d1c58e433384da087438c833311aa4c0c50d8a17252a604c508440ba7ce286c1d4c3b913e1034e1f183e105be0ea406989ee87530f741f189f681a745b40698a12870b10dc33894e286670ffc20283bf27810ba602b93e284fb118cbfd42718f6a1ada11bce5d085e17a4a20411f8c06036c00d85ff0a2a39743ce811f1872056c97483db07122a6c174836104b61944ae38236823f036c301801b27ce33cc08f87951811047e3018ca3023e33b438880db00364f9c67986ed0bfe33442468af315ee17bc4048c0907722becae0856717a22724b06827d07be1d94288850f031e263c138839f10ca2c5487442b790124bda08fc32f01b6006c3ce8e5d0a2a180c9f38cf3194617fc668848d15f21efc404839510be4f9450593dd0d1e1b5c66f86610d460ccc1c88ce70de216242c18d990e2e1d040ea841317a1036ecc985ff0bde125c10d87a701b630a46488ca117de0ee455f8bbf2b52522464d8ba118e9036e24b85ef0c0617fc47791d913a621b493989d711ae27543d3821b0f9e154440e80db10c225dc38d87a7270610041ff84fb05be0db41e282b721fa03b445c40db8c061f3c24b821b0f4e0e542f785ff11de20748ec89d310da49cc4ea855105fe12c427d8275272a033c06d811f07720e14add411fa3b2274c4369263023e64645f340db920a016406d82ff17460ff4c0887db070e0a142169452823f0c2c8ec89d310da49cc4eb893913aa1c6c3d388092b8225ec93186bb0d6a1ae41d489ab09ce047c20585b50a26259c2ec44fb90122f3c5d68bc52b820c2c1dc85050d761ad49a683a889630bfc39787cf04361e9c1ca881d23b2274c93989d512ee239438d85150aa20f1413684b107fa0db45f587d708d60e1418583b927fe2bbc5758ba3199e06343a4815b14a6417481d832b01f20924636928e870b301c5fd8a5117d24cac1c2838717ce17a4c8c80cd09f61d12258d1d913a621b44ea89770f4e189c603897b24c64f142ea8be709622ffa40ec39507b60f7c5f48c3719fa2eca3b0c6ef30d9125e301849719e51a3617f9829080a35642dcc0cd2c75125e3018c090772328c2ff8cd1091a145447785ef0ace20744e389c111ca25dc4ad85b90ec21d9424b8c850dea64d45e883df0d1a241eae382ef04ea1c0c1b682970402356a346c9c9131a337c6b2981119d9125e2f484970962337a2b3cc0919a22be428a83950baa3a4c24b8cdf0f46171c21792710e024fecb10842702860504a20972708fe02542b380cb0d19125e1dc860f0de24f144e48d613211109e28a87a30b8e10bc38093fb2c42050ca20847f012a15ac06584270d1a133c24b862a84fb16ec4b2886f120e272c4ca890304fa2f42477c78d0f22237ecc98c06917332ac3ea846b2ff5224e1e982892a0227ea448c7bf0f3a21a628a84ae8d6f10ec30888090a1a12344d4971f2bca24d44c286b68df31be4c7d885305ee65e41f0935d3336104a41dc8912d8120ae44982ea8fe31c444c847ed84f6322a3ecc16f2a251e263c696088f07608c0dd477d831651c200fc43b003d1dde07997fa8edf1a6c30d93eb27291b2630887190d911cc63988a5516951d6e28a98b485a34f5c16882ca8eab1174bfd41ad94164f7413381ac8e831844136925a800b00143a04753800a2ed207ac00501e91d4600297408e9f00143ec46e7800a5d1a36fc0052b610b5e00282d68597001416542c3800a0b0a36ec00512591b56002996681cb001407246cd800a549a33ec0051b0119e600288688cd30014632465f800a321a315c0051bad188e002995c81670014059461d800a4d4a30dc0053019186600294788a63001429842bd800a0af2098c0050261185e00295ae8bd70014a5145d3800a55022e1c00529ad0da60028368824f00140934567800a159a2cec0052571158e00286e6895f00143c443c7881211021a0c005080210141a083f2875b25c42ce437fb3e223721b8d87b26650d2e24386ed1006654470a948313910d0e3e69606864b1ea4386992c860b4c1458942558f4e1f520d6cd2127b906ae0d581ac82ab0c240aa40db85e2036a00ec16d003904961a1812482af175c986935f0eb6121c3b098e10b7105561e38ea6826711cc68e4113849e2d4a02ec857182d007e2f88562803b09141bf4017849633a2002c01d0c32007c02c805b1b9a0014c4e8ada800b007c00e86170c3237c400e801f1b9a016c02b805d00f2016403f8017000a105c36e8ecd1b563abc089816b0a025b3424f8cfb1a5502de58f886a803f005c0028417003e634c6c78141002e0d2a00fc01f016e005c6ec86cd0ede20ac0e08bb9148102de30e861b002e09541a5401f860a005c00e80050082105c6f1801f069606140998ecd08ca02dc24f8a0113ea11ec5d281072c5e154404a8dc5047e05546d2804f02d6504456541558aa2005c002856f06e22f4c7658ea9014a5bdc26f8d5c816f005c182834b0c3a186c0aa8157016e09560a080c30071055e00b8a3d1d9d02de00b8155000a0c141a5818502663b342328de3003e) (ReplayFast.packedGroup 6 0x24c0b5817902e241848cf8ff3254204841c596308d07460c1338083037a437412f9127007e022c049808f1b164574028823f1f36465459a963b2aca353c24f84c10e5e667c34987252cf63df407686831716323c20385510836393448c919f10ea15cc0b590608d07469c8cb8b9d08121a0cbc0841a8cab06cc85241bda34e11a4232919d1f364652041d18321ba3c44079825f224e00fc0458093011e362c8ae805104ce469c11f8745233e1c1c23291950a76020c29981bc810714ec04190dd1e2203cc0e386548e0f08fc8c182670116024c0478d8b22ba014412f9127007e437478880f301064da486e807302d605e40b89061233e3fcc0ea876d0692074409091a5214a1c14b188f7d0aa2465c5ce870709be22242214083a1ba3c44079825f224e00fc0458093011e362c8ae81f100a2099c8d3823f231e020c7be873920c207148528745233e1dc43b281711fe614ec8ca8707110a2304a8b477188ca117c8ca8b09232d1d96079915d00a24da23a2c17908d64da239cc23f0116024c0478d8b04ce097c893915d03e200fc86e8f11231e020c7be80f3234e05ac19b8739233e533c454814d02c61d062ac90a5039a469239cc16b1e2203cc13391a70116024c0478d8b22ba097c11f87392e763fca39cd127007e014429d919508ca21d445f95168e0f5a4c788408381e6457402891a701320accb84888f119a56dc110832f066e18f45ce90610106467c0bc89da8dd303947be42ed852a030427882ec8d6f0d141a886788d6b11f47944379916a0de44b146a3aa023df2347c1b503722c8232bd0dd0c9b3fcc08785ca815b02b4443864b0c9a5b1c0e581992b5636ca31ac1b30c510cce31a8f112a020ccc7be46358eee43722c4c5512ff5150e8d18f1102f203cc0f288b30c6a46542a1966d2149150e2a19061304615442bf8589232d18d6231972c8a8705e478880f303ca22d44a989e5232e4edc0bc8f1101e607944598cb51162228ca9586fe8167467c8d280b320c215643ec8ff303663c440798d6b116222cc4518cb52a56597a059d19f0c2e283c72186351fe606cc5e698231e22154407997fb08d6119c231845d234e46748ca9197081a15ecac095830166150c31546358c2e18d47be86570d03540478846578c2e468c8cf86351efa05e40798b01094a46d48ce4635826a151c8cf91a502f203b4ada97f91162003c9d58a0501ae467426f84751f36465c78896c7081a2c0428a849f28ed185e8cf861703663fcc32b8f7d01da18d232bc1cd038a469497a90608c6b185c0d98ff32ec64184311c1c70801185e8d1919f02f23c4407981e5116222cc9d58cb50c2e18d48d286231efa0264ba797a12e4a137c24f919509fe465c54394f30c9518d60e784008c4f15442ad96c7232d188e45a8953038a41844f28559232e2bfc24f8e2c8c2f467c0bc91a301e607944598cb5233a119cbd297fb1efa07340e2933a8bfb2264bd545e3806e5dda2dad2db1fe51626029858303663c4401d80f32afa4daa2c2c0e901c1160e721817902ee05ac0b8919f230641847f98bcd30460d441a2853d0ad212ba2b3c2671af9143e45f8b14853b156c3a441f784f220440668da110164be412e850f03ee5684141819d0bd252ec17e83d70c16070c0a18bcd012a0a7405587710b09144e21584c88a1f09e406689b129f113ee2f08da6892f17a46cd842488274b7ccb8440b8e562122172c4a52f29062603781e482c7045c19b8146829f0aac33340d387f2034c1f083e324de125c1fa82df05fe0bf49a3818905ca053c6fe816285cb1dac423870b0f461e74172418987f20be417e82ff01a6517424b83f507c60f741eb82df27ba4c9438581890f460b965ca8b491b76006a0c4c5150f8a20344868623089e192c0489005179a330a0b1d45d00362e545a08b9308262e620a7d45d00d64f1c266853516f5034e17f840b092e034c1fa83e307c20f741fc814f0312058c9378d9b08ae4d1c6d182e488933dd419a8f5685cb017c8d790f71f1a41f40bb80ed066a459caeb9923227106260a780d31b360fe41ee83e3108a210c0a783f527ba0f845ca818924de154422b85a105ca27ac7d2910f247e0cce07697fa85cb0f741f083e3108a210c0a785150b420ccc1fc83f527ba17bc5ca81890aa210aca0f82e486671124a1f943a85cb0f841f1926f07f2017c1fa83dd253a0b94353924b1f5e473488b922d22fe49140bd80ed008209143f041898a2a042427f93c725524b8c6b18475093e16249fd8657179a4af417285470c6a31020a7c84507ea0f8c1f083f907ae0ccc2fe926f011216940a18189029e63f42f489eb1f4a470480e91f5221e03b46b3433387f20fd41f183dd172a01ac30385e1028606245e698f10665125e17f84968963185c69b449787c20f8c1ee849708160efc5b086ed167660145a14497892e12c43d08e1c89630f741f18b64892f0f8c1ee849727ce2d9224bc3e307ba102c1f083f9092e1ba49368b64892f125c5b2929516bd125e5b28b6316c22cec33a860f10120b7c13687130e6e26744cd926516b2646c2468b570bc62d6a205c3e307ba0f5c5aa82ff08160fd41f183f907ae4f743dd8b6d00d6674a205c2ff08160fd41f183e107ba0fe41eb83bf092d104e3768412892f0b7c5b78b3d16da1bb42098c61092e267c40a8b44892f)))) (q (q (ReplayFast.packedGroup 6 0x794bad96df116a16441979519047e0e4a13ec1212f4d087e0598401043e305485240b381e602cc788421f843e1db40e5421fa312359c8c141cbaec64182059c01901da3df40528584810300640408551234a1564830982301663c4410f90a51f321012059d1a50032160c04085510aae465c0e581e5116622642ac906130463fcc2c78657036e02ca0e5c01901f603b48ce81931ef9020600c8081232e1174199419781e603b43518f108103163c00c8b830102160c041819720c215ec0e58ff304fa42940db8f11231210043b69183064216d213ec0191706160c041819720c215ec0e58ff3022209f40378a5284fb00645c185830106065c830857b039614f210fcb371fe5072e00c8e43179a06d42a085c30ea24624852904116d5065e34785da810722b44518959116206242cb4081a34a00648d180b3032e5d748524019a1ba00647be862920c202048cf81cb1e2203cc10f919d010642940e68617234a15641648e2d097209f48ca42c98102467c314906100323df404190a5039a46942ac90dd03963c440798755232d020e00c8f7d043e467486e81cb1e2203cc0418cb50102467c314906102d6045c51c849f1c5a465c65896ee843f072c0418cb50102467c314906121ba087c8528d1b0c4e3f9a10fc081233e119c86e81cb1e2203cc314906100323df40e691a50ab25fea0e5c1cb043e46720e5c0191efa072c2a88081233e18a4830855b232e5b1c8ca8083123238b4bb7849f080e27b210fc1cb0aa200647be8081233e18a48308559234a59ec15081d7231e073485290dd02d6015407d864d03ca06e445891890156243c1cc882d0799072e86e862920c205ac0e588a3116218d400c8f7d043e072c45689590102467c31490611c5a27948cb421f839622b44ac8081233e4374314906102d6087c8528fe7233a3e6c8ca84630b2d087e0e588ad12b222a4040919f21ba18a4830816b009e185c1c580750b2d072e3149061043e4372041c62920c2437445280830396087e4d68acb0caa3fca0e5c8a50396463c3149061043e0cdc8ae8083116602048cf90dd02d600647be8e430ab6465cb3d82c9059e0b3431acce323390b361b48e2c843f02048cf90dd0c5241840b580191efa196c3a0814c839702048cf862920c200647be90dd0396075c852895f2349020e86e8f1101e622cc314821e810318a483080191efa020c7218635233a376c0c281871fe6460c34980812d4e463c19a915d059a1a5c4d681d7232e157c8d24697820638b434b86fb14511a4e31490611fe6043c8c188a511325aa48c44657ae2a429231ac62920c2195c00c8f7d0c6a46940eb84008c6b00647be86351e0e429231ac18521ba18a4830816b0c6a3c44bca84a30e0d18d6314906100323df486e808301fe4ca45cb8477232e46542af97ad2af22b2a314c0191efa074420044038aae5fea00cd0dd0032429420081c720c203b420181b50c51100e86e8019214a10040e3906101da18d486e8019214a10040e3906102d656d44598cb5080603b434981c28e0f14ec8ca4693836a06cc29d91a31e22465404c97248bb726b47f9457d821e5fa2201d0dd233e05e4ada88b3196a0064852861701da06dc6128f108033437400c906102d6062c06781db080603b42be83e303c6181445885b1115e18222bec01920c243740b580ed0aa22bb200cc4030d26062c06790dd0106015c090801902f205dc8cf9183069248942a8857d259e168ccb54019880607548d283bf0d2600640c590dd01da1c1c8d18a1f2b6a16cc45888b3115e25a40ca93370bb6637c5fd4707824205f486e8e430a8214bc29b853f0ea2467c8ca81610b13118c2c444038d2600640c580cf1c86463c0ec82b322ba100c0908125204a2244ac54693a1ba03b429ecff325fa3fccb8a90dc803343746a4801920c205ac9d58071916256d200cc01921ba35249d588b10316390c34980710e0e460c092853d233e16660bc95b48a7b048429e8599252e12ba383d3ab11625fd486e40718d26006486e8d49275622c40c580ed019e077c038812121ba40942b78b79233d1a4e86e8d49275622c407686928d070cd432d4019a1ba35249d588b10d0643740768d4900321c1c19793ab1162060c86e80830726078c0b5817920c2467c2d187048e0f4eac45890dd0d274d6c7f94683afea460a10fd7f720c101c68c1817703c500668ae90dd1a924eac45880ed03c643746a4888f119a352c893891b010601c4039817902e2087c8cf8ff303de006429d8213232a187c20e465b82d653ba228c47318361944228457d88f611dc238857c8c73137c49e438b897e130c8ce8b8f2329020ecb08082837b014c020809388b24da2041c23f011e022c04991831b16097c133915d224e469c0f890dd010606f4341919d0716465c349849f0c72130c8ca8b350812106c48f891711a2248cacb9701054259ec8b44639973a467407d9127007e4574028936902f205c48cf8ff30a7614f459a98470c72196c66b4693a33a03ec13381bd04be449c01f808b0126023c6c5915d00a208fc34991a326d205e40b8919f1fe614ec29e9195166a18e485d4693847e1a4c0b881b91fe51a4e07d803f00a221d445f81b91fe65a848c4438ba3064374341919d01f6099c04181bd04be449c01f808b0126023c6c5915d00a208fcac7808b00fa) (q (ReplayFast.packedGroup 6 0x2d245cc8197034206945a4822f07ba1f1c5c681a116d60ee418581970dda283cae089c9131a09bc5c98e190e4e55dc7aa8b832f8e1c443f1815916e62d042f4842704da1b0c5c8426f938e272440489cd0e1a18443768a0d14122ddc6b08641168209ae94c801a845f2e340d08b6b0dda283c5cd870f2b8229ac4e489c11682263492f83d911fa2e0c0ac8b9331ae4de20acc7cd26fe08cc92a8729045e0a0422586e11b6a0564a6341a597322dac1dc8b9516ba0694120c79f27222e6a0d2cb8d17322e5437681a504732bec5a041a597322e54376929907c21cac00d83732b8227244e388e512ee356c3cb988304022e445c992712aee1f0c5b985ef0fc64f84be341a1853a069450781a1332608e412082830072101c5a48b990f2a07dc0d48279036e0a245ca8b410e2629045b98b99171a062c5068a091c2a240c1a58511139209bc1358931131a218c5bb89eb09fe039c4409357067e103c05d4279853a069450781a1332608e45ca8241050600e4a32877303522e340fb8b73090e2d245cc87951482062c70a89030a1a27045c1895b0b7617bc18d854d271e1034c6b84ff0366003479842399692664c5cc8795053a06a450781f704f25f141d7889316ba2e6c11c8b40853b0a74cc98b98853b204c94282419732065c50783d307ae0f4427d8b4117362d740fb823997322dcc52082b4832f1e545a4414b96d62d743cf83c125322d0200ecf8d003a3d9a049d2190271007602d8f9f00b23dd400e8f6d2412187c0498edf0ae2065c7a3814b1f3a102411c8247048651ec7d78019093e128c1f58fa48473016c7cf8f9d08b2015c1c7414b80b23dd43178faf048e052a0cbc03b2412187c02b8f5702d6016c7cf80591eea017c0cb8f9d0c5e14ec7d78fa7048e156cc99419780b63e7c164803b00be102457a8919123621d444292d528f63d6425481b51f55024e00e8f6d2412016c7cf80591eea015c7ab828d0032090c07c80931e8e065c16493871f39024e02b8f5702d6016c7cf805f007a052c0498f9c8297016c7cf80571eae18bc7de8fae803b015c7ab80591eea00747ce814b032e354c7a3419780b63e7c02b8f5703660b2429d8f59053a3e9a0a5c01d1f3a01647ba8241007e015c7ab816b00b63e7c02f85711aa63d1c164853b164a3e9a00ec0591eea090401f80571eae05ac02d8f9f00be116400e8edf0ae238f443a8d53095232d47a38fab2d2606d47ac401d82963d1c0d9805b1f3e116402b8f5900b23dd4120803f003a3e047ab978f01f200641fa8f9532924a141cc89fe829701647ba80571aa63d5a00ec05900ae3d5c224801d0472065c0a58f46832f08e400e805900ae11247ba82451eae05b40cb81b31ece3d644558aca8593116422e8f9d0a763e9a11cc36d2a4a3db40cb828d0809065e7b3801d00b2015c2248f570ae2123a00ec05900ae11245368197003a015c7ab805b1f3e156c7d3855106da00a45e087cf0f82558411c8f9d0a765ddc74c419780ae3d5c02d8f9f0ab63e9c2a8807b032d007602b8f5700b63e7c2ad8fa70aa201ec164819700ae3d5c02d8f9f0ab63e9c2a8807b00fe3e9400e85ae8593016402b84491489065e0cb8b86803b016c7cf805700b23d5c7ba824502da1f3c00e88f713ba0b2211ccfa500ae01647ab805b1f3e3dd4122816d008208e400e88f70593311c7b342398082016c7cf8fa508b6015c7ab805908923dd4122816d00be3e3418f8f6d25ce4ec411c828d1dbd065e02b8f5700b63e7c2ad8fa706da01643e083670ee61fdc03c898b00b63e7c02b8f570ab63e9c03d8551170e1f3c02c8f75093e065c7c0816d048a11241648f9d08b2102420c93f7123d0b2603d8b870f9e01647ba80571eae14ec2178f472f56227c47c801d064648247b6421f917e072e479837c829753540a541978aa2156c7d387f3170d03960e085410375006600c90dc81033d344fb4019803202048cf81971e22072c8ce80e50baa12945b984c5038503968d18081233e039485281b51fe6072c8ce81971e2203cc00c85830a6646542518b008397006407290a5039646d47be41cb832e3c4407290a50102467c00c85830132072c830959b025256948d2919709be341a0e5c1971e220394852821f036a072c7f9421f8102467c23d81971e2203cc00c85831c8607944598cb5043e3fcc16497a10dd10b268d181971e2202048cf84a90e0d09f61aa8678843f065c09a81c2839703ccbb1419780325404040919f00323df410f81cb032e469426c84df31ae46748cb945d08f65594af384cc8397087c07290a5036602048cf81a3039611ec2dc41cb9fe63df40768081233e00648ce91692b4a072a10fc01916ed065e07290a503663fcc040919f2b3641847be80ed0032160cb9d40e58032065c10f91a301ca3df400c858323125bf40c58a0f162210045cc83bf102e2d24c028b6b076a202c520421f8102467c29b853c81cb14f4040919f0a6e03948ce80190b06468c172868081cb02048cf80191c8611ec07240818102087c7f940b38eda1002040c081003202cc16490a4816709f404080b30032160c166854316f222d44a98e25232a3e6c7bc919c859b06e478880b30032160cb35427d880a0b34852827d08010b3610f8ff301020064164c1b50366150a13ec21f1fe61f3c05980190b06060c13e90611412) (ReplayFast.packedGroup 6 0x892196c981008a015400e805b00b2012c02b807d00fe18f41c294150d5a2fcc0b6833313c60cb41a1923301e2483443b8885118a011402a801d00b648cc078805922de1d5c2498e01051a3094795434389ae18fc8bb432d865a538a199c66533fa0cb626b9244863b0114144801106260efc9a289d310da275c4bc8b2f160e4f1418e8b1b0dfa0cb218ec05b00b2658c33085cf063e3012189c3bf268a27544bb871b00aa007402d82e506260c7458d872130510c7603e807f0c7a1ab4cef43138f4e0c743c6831317d50c7602d80591616216ca13866132c62c72008c3bf268a275c4c08289008a00445978333063a1e4452e4333877e0114af48b1d070a1bdc1b6941513d2016c0228055003a012c02b935d147e0344a1e8c5d26d1004602295e90512004458d8a1305920f6c630821b14e1004637b83bf268a275c4c08289008a015400e805b00220cb4172935d1476285c1fa83db0eae526453a432d85120114196935d14750cb61df934513ae2604a0a836d13ce1ebc02d804500aa0074025805701a250f462e936902e610dc748431d8e36015400e805b17d60b94189c66133bd0ba616489ee80230efc9a289d512ee0114008866134210b968e084d723750046022878d0f5e015400e805900ae1f54a71836d09ae0bfc0084289808a016c02a8289059714d45574289905a011417482890baa283c28b81cf0ba21b64c144289808a20b41748055003a016c02b8cd30c1a073c2f090b32472424488a9241013e05ac26b8d0684f34de49a28ab0822b0c4c9ea4045808a387c57c828905960454570881310c209e417282e999a61812172d9c1141d09e638785ef059e0b9413c99eb105e0efc3d982e905ef27dc1c4808085d3067cca44279901e009c014807d13ae24c417485d5141e09e40cf994907f2070405c879d0a2e5d4c18e84812a8e1d3cbb6841715321bb425684eb155d0ba64e9886d1626283c02c805500ae067cca483f907ee178475d8a5e85cb17bc66982e513a6670c56142e590262fe44368b1314a10b3e1648a0e822b011442f801a808b0b2c409828900aa015c3e7804510c245b442081150c02180c0ec819d15c21bb456d8acd15862a0c30887a90a1a1dd4528411590260452022c289008a283c42c805500ae07640cf819d0c0a036c54142cd80b20154c89404590b20b2c1448a0f07aa0f6c0e783df059a070406682cf1522290c53c8aa5008a0ee453042cf9506086c53642cd941e0f6c1ea83bf10b217a42ea82cb0f1a0a242f78af90f4e526c37a8a7b04362992165d99315e109e60cf827885930f540ce9948853b086c5224289955e0a2414e8acd056b3a5c09a429d8512016c02b829d0be20b24561429db3260a248b6805b15e22b6c9298ac308760a749178a9927da13ac15a801a85931f14b7d429da2da2b6c246829d2c3225844c08d850cc20b249fd8ad6859345b456d8d850c3e67a46f882b590aa2b8214ec05500ae062cc5f81348513015402b8aaf0512123415a85f1053a2be215acaf915860ba402a805b00ae664c507983503b60674b7d8e5d19a62a0c3d2821b10390a7698b850d13a6257450799890b7d0a2656685e1143e067c507427d80b6016439097ea84f30f6cca442718f4e57dc52d426f8f221e3c60842418e22120c27584e4847318b4257422f899a556c3fa41a584da09c20d0d467303611d406695511ac6350c1a3419786ba09f20acc4b10aea51fa0a5da1b103504d6cc98115969206845b58159173604545a083c517320c2c1dc81a5061d045608a81591736052c0d08b6b026a006c10d8b5d07b2604209ac85f0dae0bdc39286fd302260a430d82cb0826551a08acb992912052c0ac8b9b022a1ef400d41158dee1e8c5b986f503422dac4048a0d04361e343d38b5d31562e4c308871516920c2c1dc95c10eea5ed44e489c70a1617bc498898111ca065c33086730ce254e440f99db0402105c2748d5b065a5f5c1bd8135022a2e3443d80e9131617845c2419792ee154c1a18b8282b3052cc7d8b4903422dac5ae830d02962e641dc879502b206940cb822f074a495a117cb5d173206845b5814b02b20ee4507822f17221e8c37b8633003635141b98b410ebe65545c982010d1254e2117c14b0e46187c42c9829341a11f434641a58f2a06845b583b9141e1aec37a86f107462dcc5c889010bd2239468a41979732052c3ca81a116d60ee41868a0f032e2d049dd890111ca069437a86f116e62e442f48d14834b2e6411c819790b20f84428940282b306845b5880d077e0f045a088590edd052e5cc81a116d62e54376819716920c2c1dc81a50bc205645ae822f2b822bec12089c716820efc0a588e512ee638c00d806b06e61e5c1948b91026a1e8c5c2424187722024ae08afb1a2e271c4e08b4111d226d4943929907c2638c362801b170634cc3d68aa10aaa5302117c24116b905660d285170bc2203c5cc81a116d62e545a483b9032e1bb45068a09141e08bc5cd870f2b8229ac4e489c11682263492f83d904de2e0c0ac8b7717261b1c9bc86410cc617bc00d8b911a3e1492137c1a116d62d2437695c11382497c98b8b76845f2e641dc830b172a1bb43e383dd16ee64843888b8300d61fbc00d95c1139227044c0898d250e65ec5c987272aee17bc3f18b7324ae062c323990104d24dfc5a041a5972a))) (q (ReplayFast.packedGroup 6 0x32ba0ecc0110d490556008862a826f004469c41198022149208ac0111b4d03460088b04812b00442e240818022270a03fc01124b101ee008851e80f30044179405d8022366a02dc0111b3101660088d9280af00446c84039802200e202ac0110129009e0088b32804b57f4163401d8e221902008c011059e2a0a008c01114da00745618025004e2b34416805500ae0f0c18681350d7e062c75f401180220e247a6804587b604d2014c6eb3329004600e8ac3004a009c56685f3105a007403d8011170e13a403c807f0a0e2abc302848d010257740228ada804f0074012882d00b9007602b801d004a015409a82c90762076cc1a8a8314da062c1ef97b314590076008807900fe141c08a801d15e200a40138aae8053062c2f780250352067c4ff802907520e9a014c025077e0f1416689ee804f009400e8027031617bc41696150c160b340ce802915060f145164029804a4d144e99273150601640148307061a162c5364029875609a4c8c401d82320094008807900aa015c03f81d905920efc1ef83db0a0e04540aa801d19a604da00eccd3002201e403f850700b600a43e482c90bde009413c89d3003600745318d171489007602a801d004a016402b821b14fa27846308a2305120e1489180d120b24344339978e82ab004403c807f0a0e045402d80290f92009442f813700360efc2f7802504f2274c4ea88eb044a298c6308a2302aa291a112c3bf004a345c14e413794ee2a3c10d8b2e822b217408a4119804a20b401395bd0c15045600888230f424dc4284408180b6015c9248c812475011602d80590e8e658a012caf9008a2164012407da2ce0cd48d7405d802201e403f8ccd0a01011657c801100f201fc0228507134604d2022d16d15b60044274807900fe2b0c2838aaf008a163c97984e100b9011602d8ac322da2b6c557843b00ae421c03c801100fe14043da84e9246a156491d80450cc21e14246805d959a012e3008134808b45b456d805d22da4fec6f880438f7600ae3ce87f4804f38e40084025826e00460218011008a2cb40138025005200ac50a8ab30e360462022c273008a010c08a85ef00aa007403d807900b601f403f8711044a09f408c8a1d053e012c159833713de27dc17b808124aa285c1b68a1313e21e4433594f4853f01ec03e807900fe010c3888119143a011413e8225022a17bc02a801d00b60efc9a289d7131a0abc172816d066a12544fb935707b20f4450189ef287a519c06680d114fe0a7c1698ef8855f011413e822500aa007402d83f5287a00640b5824305522ce208cc04504fa089402181150bde015400e805b059250f479e816b03c622c49d588a3055e012c1ed83df02320cd417283f500320aa48e780d51486288c05089be823305ac0f188b111465b7c247814714f2298c51087b10232148a157c3372ad25c22139c045008604542f78055003a016c02c80571576281c38782c914fa0abcca4818b04e6299c7a68a4906da0e2455b879129ea1984335865d156109ce1e189bf210243f4139816b1a0d0abe1648a7d07b60f7c5338a2704362adc9f38ab90dda2bec524411580f2016c012805500ae14d455d8a07059229f4c1a8e9f07b60f7c0c58d0080872abc0228011008645b402d8055003a089402583e107c60f74628405d80b6016402b923d22f2156c5f94043808601741648a1480bb01741df804322da016402a807d00fe045435782c914260b2c50b4115877e1eec08a82c922da284c50389f7043a089202ec3bf00860ba416e8b810c39010e8b6805b00aa01f403f82af00ba1f3c3578043146e28cc335801d247a491426b8a26808701f48b6807f00ba1f3c35780430f1a015418e8313003a0acc112431d877e45b40148057162e2a2c38c83c114e628547a698cf06d667148a28a59159e0c1c2f78ac5156a0ee40d2405d855e28b454183c1003645b402b807d00ba29b2021c0430cb22ae2189d16d062619ac5584313877e016402a8020859719ac0104043a2da01f403f82cb151e2a2c630804327ce2a32165c2af22da015c03e82cb0cb228fc59783c100ba29da165c2cb33262ca2165d16d059601f403f80438f9e1abc02142cbb3262c72021c05b00aa19ac021801c855f0efc16e872b101a2e0413a856284fb015400e805b00ae09f2008c011008a645213ed9c7210d012e90884d724150046022801100b601542f782ca8023004403d807900fa01fc0258a1d008a1c8cc14404b809666fc13e428998c2298c10e8a2284fb012c0088abb07be0114112805b194e0f6cbe6422580aa007402d805922de135c8bb404b8022011403d807900fa01fc0258a1d05fe31bc202404b808a01f403f916d01a636fa008c04533660a240228055003a0efc02c805700fa01fc557934513ae27544e9898112ee0044189831d00962c2c11284d7211a45dc19a8a7704fa1ab41998b1c844b016c02c805709a267f453b827d1639012e3d389790e3620140228055003a0efc02d805900ae01f403f832d044a198435689af04fa1c8468782af09ae119c758916f09a2091453789df0de2012a157c05b00b2015c919908d22ee156c53442258e36201402a801d00b6016499c996315b22bf430786f11c82012c919917709ba499415798211465012e02a801d00b60164025805701e2135c269908722de1344932816d055e) (q (ReplayFast.packedGroup 6 0x39ac07d81d3080639d2004c37b002e3844053817f0692397c05f8e63001208fc12382431cf238bc03f8101020a374c6a68d27056638ca004c1331ae600f405f8e63014e005c7088051001239bc197837b0c2a184411188d10272097c0af8e2f010e39ac233887701f6374a043c4750212021a0afc0a70272097c19786150c22005c7088223119222c40998d73007a02fc7318051001239bc1bd97df1cd611d40438dd3020e4e6c6934139865e185430880171c22088c46588bf0c1e124c6f94133817e398c0538351068a344c29840bf814e0d2472f817f002e38440048e6f065e185430986110c1e118c05f8d73024204cc12382431cf238bc20e891f122e23444918227056635343db84731cce11042ab85511cea074c0af40bf801239bc23180a70692397c00b8e11065e0dec30a861106c6247c48988d11142088c113824305420acc7178d4d020233e41c740a7802e38440048e6f065e18543088e45048a088c4658919017e029c73140bf9c8a005c7088245065e18543088223119622fc1ab8d73041237cc0048e6f11a625bc1c28e79113232d41bd9777006e5c3424f80cd0272349c00780be84131854307832304110d5e0048e6f1c8a0cbc30a8611002e3844122822311a625bc1c28e79119222c40be81331cc6374c1bd830303da38bc074826500fd04ce19786150c22005c7088223119624640048e6f014f184c3078e76802f00247378d130c261844307834d06ae0d7c722801702fa14c47318463083a247c48b891912da248c45983851cf2029c31684af0a2a1b9c0998e670882155c73a81d31ba616646a640a7801239bc1a68e450c1e184c1ab835f1a26005c2988e6308c6107448f896d070a39e448c88b302fa0dec6f9824b1ba6029c07481e2814f096c6be86b51cce39ac0298ade802f0d34722835f06ae0024737832f1ae6029c4798987002e398c1c28e7925b223746f943858c22183c3e8825308d61a1200bc009069a0d5c1af80a7124a35cc01e8e451cde344c30a86130c22183c20b8463083a247c48b8913118a228400b8df303e64b7c7e387a3095e4f6c28b80570266025c73380530882218c2ab81111cea36e40e48606814f35cc7228e6f1a26184c3078899117e246400b8df303e64b7c3d184af00ae029c73b8e62814f35cc737852d20ee36e405381c286c7184c307841c84af15cc733805306f60e2c22f9788847303ec07c8e6b1c5e04b612b827280130e146b9832f1a2618543088dd3001214e429486cd1c8a04b496283231be608e411183a31c224b6473c42399192656a004cdd3070a35cc19786150c22183c7318009069a0ea470883a70446232c44c89192fd22bd408695a51ccd002673180091ba60e146b9832f0c2a18443078e45025a08e43b587730f460e7470883630446232c44c89192e2a2bd46dc8e670ae628d21cec32f25be3e2c6f942399cc60024096832f1a261854308839d03020dec309860f1196232448c88f115ea10741c08e6708ca1f3c2b9873b1cf104b6689824504a6092c7088e791be60d5c1af82388013374c0c0837b0c26183c096856930760ea47228009047e01d4127841d1c5e246413988b319c639aa004c569025a60ec28c8dd3070a35cc01e837b0c26183c1d5841d1232244c45097152fd236e400481c510ea03b46a643ab88c21164735976f1ccd0ea66e983851ae60cbc30a86130c22183c1a4834d1cbe38441d382231196233444c8919111e5c54bf4841d1b72003c03781c52e1235321d3c2431c5e0e961fd8e7c87470cbc68986150c2214e429486cd1c8a094c1cec2231c220d5c1af84ae871f54846dc438b8c2618442a885731cce117c2204385870a0e3c6e94385870a39146898245071638421c7c32f06f6344c30a86130c22183c29d8e630716384411188cb11922464458818908390e2e1ab835f0cf10e1668986b686f7344c6e9817102f205dc0b58d731cde39146cb86b71ba605ac6cb81711ae604840bc8e6f00e6184c308860f0e0a58c42a8853b1cce5bd4731436b8f960c5c2574367a882192c540434b9106338a1a1c0fb09aa5b4219bc807091a1fc2199c8672d3109ae199885304d6319a18ec417154d09ae1358c530f8a204c199872b093e0f8494c885928da638c00d8c4d18c617bc054878d063a669a135c26b0f1a04d46268e9733723162098d8fd026206fa199d299093e006c19995570c020cdc1f8938d18c21be476084ff18c619ac922998d0d4d0cce1a1833307c26022199c3330aa2179c303940286870ad419bcc590036319c626878d33720cce9fa8c52865b1e3400d431d8dde26343f18d1930d908c638b987304d22762114c20f1cae08c4114982a86331dacbdc4127824e04c40dd4271b41a11f4c1442198f5e0f14c6c89d7131a26043768a6b0f1a19ac10d8325311a61341388d3104320b8c22e8e168627067c6ab42f7825200e2179c18104e50ba621480388343183c37899e6802300440d041f7802207da172c01109f5037600880dc85bb004424b42d380221fb2167c01107390b360088da88597004434a42c980220c62163c0110b4d07ee00881fa850b004414241af802206ba157c011329902ae00880aa853f0044677429d80221f6a144c01108490846008821084fb00443364279802236f2062c011018909ce0088d76844b004459341db8022) (ReplayFast.packedGroup 6 0x1c2328e7908c239ac2318e6f122622840008d9706f602540c295351ae5001e6e98917114600046cb80071cde00b46b9818500ee03e407d8239001238bc7358e111b720b3c3418e4480ef374c48c88b300025fdc6cb404d8c26184426b843e805b244c45080011b2e0deca9a4017849e094472297751cf1001e6e98913114200046cb80070afa35ca004c0f30366349a003c041122e244c6e980071b72374c48c88b30002365c0d98d6b1a4d001e45180011b2e013c1bd86150c262b2c08b895f0aa2156c0a388631cea399c1978097013e026c6a68d2701fe540407181d71cbe058c70882c1259a38bc73c80f904a201da000c135001236e40e28d4d0002398c0038e6f08c6374c1bd8363123222ccada40098002398c0038e6f08c6374c0048d7306c6554cb8a40098002398c0038e6f08c6002430986110c1e1c142a880172dea399a00bc0090e0a374c00b80f901f638bc735846f00fd005e00487050aa2000473180071cde118c08040078302002400387051ae6058408680011cc601341bd860f0125001e6e980011cc6184c308860f0aa215cc7338459078e249449189191162106c24f837b03ca338c074898b1cd5000600b8e2f06f6374c00088b70605000600380011cd600243098929005a51fc60585510ae639d4bce8e66805b24a40048007179a35cc6e9803d000239ac00b8e2f06f6184c3088e6f08ce02dc733802d088239142a89600816f00040704007802e38bc0008e6b01fa0dec00381c5038e07246e98d4d1cbe39d415593ad12d5001e00b8e2f000239ac07e837b1b72001c73a81d303aa374c6a68e5f275a3782003c0b71cce000400380e19cde005c6e98e6b08ce38bc07e837b03d622d44a993b70b2d02de0008e6b000e39bc233837b0c265c62003c0b71b72001c04540b7800239ac00b8e2f0012184cacd812915ce24bc0e28e752c62397c2a88d4d1cce0aacbce95ad0109001e01e8dd308ee060400b8e2f000239ac07e837b016e001c04f809b1a9a349c994823f26d2116c5848e66816f04446e9803d000239ac004837b0c2a184c67188b110c6014c026ccf11ccd00066e980011cde0024689804d0a720562026c0011cde0134045c53b1ae501360268e67002e38bc07c80011cde0dec0f288b3113222c449181810012184c30897f92e2a04346dc81612b3607142a88e751a9a137c222404d800239bc2b98d28805b093c07c805308ba022c9b38551113a059408697e8800311d4016804d000204d2045c6130c22117405b404d807a00ec6b98d2702fa041c02a4001800239e423580171c5e09440168dd301f211d40848e67081a5dbc0a980550206353402687448003374c00b8e2f0012344c04580011c22023c73380e10212093c1248e451be605fc0f995310c9e1b7436f40e1807e03842f18df28213014c07c800906f6184c308936710d622dc49184410aa21c149ad8d7281c300fc01d8df32622349a047c40d2b02560c047400184860002045c0171c5e374c07c800906f6344c03a845d1cce1034ac09583011e3844053808a811f5abc32881f927b2158a045c6150c220422016c0171c5e374c07c837b0c2a1844045808f047e00b40708e790d6a38440f588b11192042611082a70552397c0e88d4c81c308fc07c837b08d6000470882591c8a0e144938de4800303e41bd86150c2200046a681d11cbe0a9c11080a7b13607aa000c0510c2a1844154822111922334435888f00020352016c23f011e022c6e98475002e38bc00486150c264af40ae8bcd1b7200b40868d73014e00f472282791b1639e4708846b00a203844768d4d013e218a053cd73005a184430780a71cf2098435a8df31c220c8ca9d82a10552037c6a640a79ae636e41c28987113241da00bcdd3002e002405387051ae60dec084849f097a349c0798b008213005c0848e7d0e9a37da053c0170272391423a80a7026639ba053c10903020bcc04a9033047e097473c8e11014e37ca09cc263010d04ce00b847500fe1544099815f08d604e473c415f86f6165a09ccd73002e344c30a860f08ba399c09c951d1be504e620695812e1a12cc36a41338b1e005c23a807f0aa20dec4ab894f12a623144b68923116a0e1473c81891ae6005c30986110266110403680f31cce0824693840d262237ca03fc55102120dec0be82af012a01548198e451cf208fc12e8e111be6029c73787d108d60eb41c2401780fe005c2a88dd31cd639bc23380fb026739bc080cdd306f63312019c0a51281005e6e98e6b01f600241bd86150c261c146b9803d002e35340268033021a04a46dc809f091500ce00b8d4d009a00243828d73007a374c735807f1cde119c07d83a51c8a0dec6f2837b1a2640a443c8e79049609146f982c31c21005e00487051ae6374c735807f1cde119c07d83a51c8a00cc0b28017017d00ce01e80090066475c7088051048a0a2a05fd6c71ccd01fe6e983a51c8a39ac004837b0c2a184c0c08477017e39e413287b700fe3534082804d1a4e00ec04c810102c21c1408683331ae5040630985510ade15cc73a8e671eee56b4bce40bf830203ec004837b0c2a184c1298469017e37cc12e80551ee604146a68d27009a00ecac2809904ae218c0868160817f094c004803f04ae24bc3828db91ae6247410440a7807e1844307838b04ae0edc49540179cde))))) (q (q (q (ReplayFast.packedGroup 6 0x188a01ac15b0126400c87b802d240615cc01a91ed1f1a13540e291f5215601dc60a4093805a480c0908135012614dc8ff80a502b615cc01a91ed1f1a13540e881c523ea476c42590ab143e2f542d981fb185e31641e18cd0814b00b421880a4814f1b343a883fe812704d4016809302b666ec052d55f0995024e87b91fb02f205f401692030e0a154404791f500ee079403f97fb116a47b4231846b12a6478c90285950a7e3e6c04a87cf1e4a07040568521011501de74080f901e603b48c48f251f1a01dcb3d84b509820af2047c0fb00c305e42338cc4806b00b490184df19e247b2016c09321ee3a0405391ed005a2b8c71a90ab23b600d405b8f8d00c205c4334900280c32c441599167069a33c201ad0f7012600b457190ab1c6a476c04791fb02f2079445893ab006a3e3404f8b111bc25c24150918922ce098c1a69605204900d60e995010f0500b605391ed012643dc04791af02ee00d48fd802d017e074cb6381932a02608c8f191f51e4a029403080f6817f029c8f6803523f600b487b91af02ee024c047805f1f1a02940be8dc30e0a5bc48ed832f2156079458888b505420acc47a91672d9611449024035814e47b404981812e7e00d461d83fe816f11c40e995372dd1029e053959b215602dc801811121ee023cbfc40b7ab3642ac0c080931d02370c5eb91db1f1a19a404f90f7235e05dc24e8667029e135c159918923ea04b48b340a7812643dc04791fb02f2029c0be98231b861c14b7881d323b60cbc85581e51f1a22c445a8b11275623d415582b32f2246248b391f5069a02548d796cb2409029e8fd845d21ee014c049808f200602945718c152155029680180a523f5018e8d7824b00c5029687b803d02f24da48d790f702f207b41bc8aa880c7018c89c4093a1ee023c2a8856f23f615fc3aa91ec811f03cc0768f252f163e32016c467005a547c8fa408b9f1a43dc8d78099003205dc07c966880ef029407f807701c501fe22e840280ef01dc37e8b3123da01a400c82932272092407f8df7025e022c8f1407784ea0a84034801901fe3a0414b807723c601fc902934104a22cc409791ed011747ec87b80f902f206f203fc069003211f4130932921ee059c07c811303ca46bc459818302fe2264801857d20f901de23a8df72682186c317972080d303fc14691392cf60fac15082f1058248146fb8b3122ce478c8f681f12a2e5434acb406781f203b48c48a9d1f1901960db91fe80c746bc122825322ce4b64902404dad8e47b2016c45d08c647b420691e2802f0d3c32740098812116420c40078bc65c32000c0011b2e01346b9810f000e39bc03f86ff114a00046cb804d0bfa35ca003c04d005a00246a68063000e398ca9e8bd48013184c30a80011b2e01346b9810f0012013c0318d2701322194452888d10c60194733802d06f6019c4d696a705d610d419782a111c6085c70895d71be6005c1258e2f059e3912033c0011b2e01346b9810f0012013c0318d27013203ac049406580c6349c0008d97009a35cc0878009000e398c02786150c261034b9f855100ca353404c93a480cb019c0038e63081a018c693802d2e7e154408197f3093e0192033c0631a4e03cc6e940658002365c1bd8aff1ad6374a031c0071cc63e6c016404d800e398c29d8e6f00fe00b40038e630002365c1bd8d130c22018c6938dd301e60134bfd848f03ca399c235832f116222d457f840d1cf2023c4648953093e5c3470885951be623643e785211c89018e03f80011b2e06cc6dc8dd32eb601bc3a4404d88ba018c03b4009800e398c0008d97007a019c03480651ae614ec73780090f3100b60038e63005a39bc026803d011501367358dd301f6001c73180011b2e0dec309804d1cea02dc6b9810f03ca22c449188a3096e029cb2f40b7800e398c016853b1cdd013602680b7039a04d2026c0b71a9a03846b980011b2e043c6e98d4d1cd6001c731837b19c622c449188a32cbe154405f845b009903866e98e6b06f606cc0da8d271ce60d2cbd240b79cd600046cb8db9022e03846a6809f016d03866e980011b2e36e473580fb000e398c070809b1a4e5d6cb6f8551017e39ac6e9837b065e03ec0038e63005a39bc23b80011b2e013c639823f002e4ca4717967b030e0b1416081f481c300046cb8117009e185430988651166374c0008d971cd603ecbfb402d805a374a05bc0f1000e398c0008d97009e0dec30a861310ca024c45284d70292029e9db8e66812718543098cba80ff001c73180010012365a016ce6b01f6119c0038e63000200b46cb40778c2618442ad8440805b5fec004c5510ab602fa003c0091cde183c30980071ced00266e980011b2e00246b9810f000e184c30797f900de1072004c0070c26183c0048e7908ca1072004c0070c26183c20e807500de118422c8e6b1cce374c23f837b0012353408180a7005900260c280951c5e11fc0008d970012076c7948e45092a3842004c6150c22041c69380091c220aa441582208013041c69380011b2e0dec3289773099a00dc2a896af18360cbc1508b3f0299001e48f8917123223449d588b31ba6001c22b807500de118c230846508b239bc7358e791cce0024717935b1ae600b408181071a9a349c17582a105523844bb98037183500b60008d970c2a18440c281db1e52391461a8e108013) (q (ReplayFast.packedGroup 6 0x384cc5d847500b900d606682dc805b676c4304017a6c21652009c01320fa005c801810f02d243dc03396c8802f43dc03380350aa201348fa801723c614ec03091fa802f01348fa803521ee00b4033801320fa05ac00b91fb0a6e15ac8ff91ed09421024034404d806a154487b802d00ce01bc009907d02d6013c083806323c6010400b804d23f606142d08055047e21ac45181b30661018e7cd806e809b118c22c91fb0ad647b201ac04d23f614dc8ff853b23c6061487b806700de004c83e816b03ca06cc45988b7215624644a18035047e01d403191ed15a647d4083847b00a9018e03a823f002641f40b58471172e4ca408281071f1a00648fa8b1109420b8427c4035a1ee004c83e816b00ce079445888a300de06cc855865b009a47ec29d91e30082013c0de9369006a47b2026d0f700ce01bc00b91e300c601342338f9b23e90136009907d009a1e62031c01723c601bc031818300e2481413c810700c901c6128824d00e64622032c01723c6018c0c1806f08f209e4701810519e9005e87b806700de004c83e816b082e118c00b9189020a01c403b91af030601f42b3822523da47d42ad84090e925f5403290aa80fb4814126824722723f1c8b3407780de092c039c28d2271005e87b80f900e2093c00b91ae80e3004c83e90f702d6013cb618dac802f01bc74082510492090c902913922ce06cc316801703e6049425780c300ad01be03781b500de14fc8f18f2500e2128c8fa853723f6118c2a0852f21ee03cc009907d02d642ac08b874901365b7c0f285510ab60cbc2f088b123da22bcbbc846f0322132c22683951fd101c60378f25002641f487b816b036a5e54855406fa1ee3c94079802d038204d40e6801320fa43dc0b58f8d013259a2034c46108322464b9e404d8ab60132016c02d0a76478c29b96fd0a56480c87b801320fa01a42a8855f0ac215748f6806723fe004c83e816b03ca22c445988a3196a01bc0d98f252e5a5c9401a956880df22cc4b488b1115e47fc9018001215617342d9933717f6333c0ca84a70ee901a687b801320fa019cbad8069036642aa034d1ff002641f487b816b1e4a35ac2548afe806b0cbc009907d0a76478c2329205259a5dd403e402d80261f948fd90f7002641f40b580830dfe2b2c00790ab03663c946b580f32fb5004e740802d002601a401a84310e0a02ac2a0852f014d00d6037900321ee01a48fd8179006a01c47c695b511165fe2038d0f7200601bc60a90ab038a04d2037c06721ed01a600990f700d21c144979003117642aa034d0f700ce01a41af835122ce46bc122817703ce01bc801853b0a6e478c0de8aa323d901a687b801300ce01a40f2807100de400c70d982280df22cc44c88b12756004c01a90f72ff25c5400790ab01ae01ba038d0f70026019c03481e51166226445893ab1d020d341a2834922ce476c33c90032ff25c5400790ab2e1201beb9b8f8c80d343dc740817702e246bc80183450cf1004e03491e3002647d487b806f23f603ec2c4401380de47ec87b81790aa201a48f184630b2e254c45a801323da01c471695b51f1901c6038802d240643dc03791fb02f2154403491e308c6165c4a88969093e12fc8ff854703664cdc8554071a1ee01bc8fd81790aa201a48f184630b2e253c9d58951002647b401a8f2501e65cb48ff8a9723ea01c42f48e2c80e300d4ba78f8c80d3004c8f6858121ee01bc8fd8551006a01a424f807123ea12f425c8f250382070c0be8073027202ca039d9d3003663bc04a80ad011501c60bc80fb1b3901a687b806f23f605e42a8806923ea119c2cb8953116a43dc0bc8ce280d3004c8f6840d150e1e8c87b806f23f605e47168f8d00e200b490190f7026a056c7c680ed002647b42c08551006a4eac4a394eb01b217ec85582a1105a071c1648420802743dc03791fb02f200b42a88035086611742cb894f12a2248c65a893d087a478c009807323ea01dc0348a9f003501de87b849f097a1f74792406980e647d42a8806f23f6117401a90f702f2165c4a78923087a101c49e91e30886255403b96d101f203cc07691891e4a01a47c64077847e19cc0318087240a0064b868249227101ce2a8803500de47ec22e90f702f200b49018597129e248c221863d127a478c4aa8943086615b474080fb068613dc11f866f0e5e4814448926680df154401a90f70ae647b403991f500de05c480185370a7647fcbb091e280df43dc03991f501f601bc2b991ed0aa201dc09a803521ee071467190ab116222cc49188992f3e5c548f1853b200501de01a90f71f1a2c0c45b95b480e743dc047807700e5023e2b991ed0aa200d487b8171200614ec8f1893d1246656a039c57323da154409a8181006a43dc04781e523fe22c42998923127a478a037c57323da15d40c08551005a3a04037807308b611648fa91e30a7614cc2e9853923fe04ac0478d3706360c5408c813080cf03cc0338f24811f00d487b802d2406079445888b72756251c2fc85b32156071c0e291db1f1a2c0c06c845f0556481404a9188806b024c80190f7006a42ac088808f0b9647d2047d00300ee5fe201ac035026a00b490181c7025207140cf8f8d09961364cdd934323ea02240b04035826a054c2a890f7006a47ec052808f23e90296049900321ee01dcbfd97f908d6044490290ab012a) (ReplayFast.packedGroup 6 0x6618193b3039201ac3dd88490d96102c9c696d908aa114caad8037057a1ff4c1f81eb0cc60082003c3030f764e34003955b0055001e02188030622061c0258007192214345f787950d0e527c61440078f76007c2ea8187271a4ecca4985ef1092010c117879d0fea1ed418886d90d96102c40687cf08763614905923513064c0c4a6899f0032142c3c3856500a605bc00390172a360cbc10e8d7b22dd001e91a85d5000e14c4045921f0b3e25544a988b5009211f491984c70942048c63f8093310101260ed80e903ca442200cc2670f3a03d42a28a4d009211e40c1916f054e0acc00c8f731f3d012e0259492845f1eecce941878086007c2ea831106061eec42486d9292617bc20593b3271a163c0358c9d0876252c905923d0a1a1f9c07f847f19960e3411786010af245bc4db993080870c4418187bb10924ecc9c68661062e10ec015920b00865584035880d0f76198401586cb0fd6061c9e9822f22de012441385d30c76451c310921e845f0a9c159801914323e7a015d3d308a5007e18883030f762124385840b27664e3400f92150056198418b843b24725b6422a84cd1f5600dc3fe82b3307e45ea015c7b524a2556c91c843b193a0c6432182a726261e545f7401f86220c0c3dd93b3271a17a4091801f0f3a08bc0158c9d00d6674c18c93cb071230a218cc97d10da2c4c5f7402b89fe10ec6c2923312fa21b440c879531d5007e9d985e902460c0c3dd94930bde198418b843b003e01ac331808f0fea31ec3c589331455007e9d987bb06060c5c33094930056163c00f804b19950c5e3308c9d00d6198c0478c9886230c0c3dd88490d96524c2f7840b271a0c440358bc9177e10ec18b8d8512fa260c4ae886d271628ac5dd83192ab60c6c99992390bbe2f1218dc303062201ac3dd840b10921b2c36c8169271a2f245df83171b0a25f44ba886d292617bc21d8983271628ac5dd870b0dda4c0c4cf873509d20c6c5e393b30baa029218dd45f0f266114ae4431982d2023c91e8bc733f2323a18bc6610cc6023c5e343118f76102c9d98bca8607524c301813485e71cbc0f642f187aa217cc8a42ed95d2038a151c2a317a10b8e3e68f0885c3243ccad4051a2fa01448e5911922fa3ce40bb8245007616da0abc8df1da6300c6048bfb02ae2f9a16ecc61189e316c1b88c5485af17d48ec413b8276275a167c7b910fd0b26cc789d71c610b0e3768df51a450b0615f92dd2b420fca15ec69f08464ac214cc14330f90a4e1df828b86da0ffa144cd1713a60ee43b1938111fd0a1693783e705290a060ad87cd07621d9c2c641a587721e5418581a482bf1e6c0af42798ef609e213fc705125e152213cc3d728c909ce02c84ce84df121c2eb854f0b790996064990c82bb067c0ae426385fe1dfa130c85f277d095e37786752bf61e24c0c89ba83eb07d40c94251999613f465c424f8c1a0dda05bc7250dee02da063c71112f2263431287353102080427482df018d06160c28272849b18042ff80aa814f664c053402db32600b2124d9931889091ecc9826e8487664c25d423fb3262e8a11cd99331f108decc98dfa8153664c0544229b3260fa2113d99329550896cc98e648443664c5f04217b326265a104d993198d07fecc993e883f7664c3ff41f9b32633520fad99324ed07b6cc9886083d7664c66e41e9b3262d920e4d99319d506f6cc98cce8353664c57741a7b3262baa0cdd993186d0656cc98ce48327664c6794189b326319a0c0d993197905fecc98c8282e3664c6504169b3262f3a0b3d993192d0596cc98c6a82c7664c0ff4161834e08420afc69d2661014e029804f0ac9020608a942503521704040415d8bc2197c18b83150421026e3d7809a82b3067cbaa414f82b63b0a0a3c15b01ba0d9a09cc7cd10d104ce20b84e92b9e575435940ad815a437a098c6130c2a07a46ee412f92ee2394c3a984300e5007e3da801e825b151cb2081c282570504034411384ee0c5411441118d4e1f0ccf2410f84d62eda086c19b30b9042606689a6820f1c4ccf640258dda0092082c6db104e5b1414c4103830a0172002c47d000a141a080c74b2ba503fe0c387f30e7503f60bd859a81f305c452b40f7a262453c3e8915481d7168428a99688087198402140c7a8b2033406340e18e7e1d0c2b140d7a88202aa061c67516f9001e01e803f0186312c7f280070c5e4fec01e803f01863f9462580070c5e00ec777828d01c23e6c3ab4007807a00fc0618fe518964b7c7f680d7000e0384543902732c6456c80b40d7818600f4625803b1dde130c06b902281c32a5401e80c300763bbc6258add2c8240742758aaa8187038401f8041037206cc0a080132dfa035c575922b2f7a292c56895a10852030c01c40e180760104793853f1e6e035e00996fd15d6292c08a8ac903ee175c54a40bf8a2a19f2044c72f011102de14082d70c320b62059c27505361b3c17640adb15a43c2053c861002502969fd842f0e024d44267847d2ac9026e331852681270b841719366811f1eec3224083810604d2045c577244e116491a40878772004a041c85f273d01f6087893680ef202474440758f4608da034c0cd00d1018e3d1806280e71e441934071863209fa037c2c7137101a62f4828880cf11247c040658b5616b402a4063885a0a1418840618e663a6a026c0cd052a))) (q (ReplayFast.packedGroup 6 0xa12005c2ff05de0be400f83f90026034c1fa807f02ee005c011802b007e0c7c1258033008200841ed81e3116622d445f88f5006e082ca6e838303de002c30f87cf32ca21e422b867b0d6245fa020c033003e0fe406982ef00fe005c011802b02ee0fd40f1824b00260c7c45988b5196a22fc47a8037255a53741be81ef01763c3c19799648067008c00b801f00fe05dc17f82ef05f20fe40798033155a01044438b31015e587a020cef71e5649bc61e8ef9022e075c79c855f2da6052477788ad030a25644f28f3280670bbcb3d8022805700ac07980488057414c61e90a11c1605dc0f1804314fe22c4459832f223e228c65a83f315965a440eb8f0d22a60a442af8653228d008e00b801f00fe05dc17e82f907f2004c0118033065e01047b6802b009703b40d981e31106023a020c05f02ee00fc18f824b06fa23c447988f90286228c45f8055006e115c00a887701da35d47ab403380460fe402f8017003e01fc0bb82ef0026034c1fa83f30066146c020803f063e014c03380ed26d2115c0a1805c808305dc829911f1eda0cd4076802b091e078c0e788b122a65f242fb822080670bbc011801700fe0be400f83f9002608d411d81ef03ce22c445988b5275632d445f8953006e3db4076808f006606cc0154037863e092c10240338046007c03f817705fa0be41fc801307ea06cc0a180551c5200cc01b836f06ea301201bcf3d00aa115c02f817713324da47b690a1229a0104bc8805b228500ce009847d030a11d462b899901ee453c71291428047005c00f807f02ee0bbc1fc801307ea022c58a832f0026226445f8f7b1f7e3f9419a831f049608147f681ef0469005e00f807f02ee0bfc17e82ef05f20fe400980d300460cbc1f981c703a2075401b804b002e00cc0f890a31eea3fb460e8d50802f007c1fc801305f20bf403f80d305de008c19783f3038e07440ea804b063e00fc17f80370a36017c0bb817d0e0a01542a885150b42115ccb4936901da15c479e8fa70522040423a86371f5e005c39e8c70809705dc7b690a10096454c04f849d02fa281426f8055229a11bc8a3403783aa07440e381772e0a0aec0f780331eda42848a9809f140a4be427f914c8067004c18f824b0a1e0812011c01f00fe05dc17783f90026034c011970506b207bc1f980e9063e092c10f82048047007c03f817707f2004c28d8033006e008c7f24033803e0fe428d807f02ee0bfc17e82ef05f2004c06983f502fa015422b80331c16024c1c080e907e6608c1aa8197027203dc2a08095009a058c8a640e987b6071c0ea8377181e454a049c8fb11ea256445a809303a2078c0768f6c8127382c1f99823032e15442cb914e806705dc01f831f06fa23cc45f820529ba002cb7280ed01e63dd40198f0e80ff007c1fc801307ea37ac861831f0496024c074832f06aa0d641ae90d100fe19e4a6e9111117e05ec0e540e9803e0fe4009831f05fa0bbc17c80d307ea0fcc0e381d103aa42747b3911901d2434461f94dd1fb222f4463817d0e0a4eac4ac80550aa206b428a85a111b6115ccb49111221e18c407e911a81d3659411d81ef127e3f640be870501d60152049c01f07f2430c1258013063e00fc17f82fd05de0be406983f5077e0b7c823804f02da024c1978ca5066a0aeccb281ef25f2081445f88c1118623cc485889d07060ef41dd8e4f04363f6460f8bb117da050c38986ed00aa4c0422b887110ea26940834093803e0fe4823816d2186092c009831f06fa23c447988a3117e081400a8d74811f3db46128f0c811705dc045831f04960df447888f3114622fc10280152b3e35d47df408ba0a63db47f280ed01f100de18f837d11e6226445f803680ff430c8688fd910e60dfca6e405b88da451a029c37d11e223cc45188bf040a537400a8d7520b1012e8508f6d0f023f92024d67b1e19010e82996df214100de10294dd002a5aa47f6402ba186414c7b68b512141007e1fa83f921ce007c78b8135006e30f40e38f8118ba41ac07681e3116622640154037826a0f6c1fc83f521ce429c01b906b03a207547c091cb01da027c02180491a0e53ac180888f02421c1448a96310aa246ec31c853b2371012626f8cf12375010e1fa83f9214e04d401b906b03a23e0404f90e701da07548e5801f1e2e47140bc807f140a30548dd91c11ff6684c237817d00b500de1fa83f9214e04d487380d302d600dc0eb8f8101da078c45888a3115e2b2c30485510b62181201bc3f907ea051409a801f32be3c5a015c1b32f563fea010c2c52d2d007e1fa83f921ce03cc0f388b3196a5a4405d90a7013230f47c0401984b6306c2288651161a0bd4426857b1a3e64c2003d3b30606001c65c87bb081652c40038303026a06045e1928317ee30ac5878c52800f4e3400393b319c20c0c03587bb15ca4e34003819527663384376830300d61eec4248c9b0e161b6436581352f5e00644b0898d0ec21cdc63e82df3215006664d8cc926661754124879d33a602943fa9429085611f4263400786220c0c3dd88490e16524c2f7840b27664e3400381c902e201ac21d80192416007c3308d8512fa260c981895d2716267c01087370d661ae437584ef09ce07ac159879b026a45bc3fc97af32620d3488481bd065e421cb6f961880431b2c15382ab22de3e7cb3d8104803f48f4047866303d5) (q (ReplayFast.packedGroup 6 0x2463908032811f1bf4019408b8dee00ca043c72f0e5901fe42c803280fb1cbc353406f8eae00ca036c6d90d964aec3258c212aca611a033c6eb0135018e381811280bf36bc46f405b8f1a091a02cca4b034d014e17f826080a30244031403d807a0cca027d31b0269010e18682ce808306d40074033826a010402480328083013c00d804300a233b40e4878d0082014c4818c7103ee31fa029c0530081010e027801b026a0f9402081c9008633b46018c632b821e9c029c9c124be675464e405180361e9c6858c42809f00cc0278ced0b461e74a2085d5008601040e4875d1939013e0198135008633b42d1804f0a2a300c02085b10392318c53589cf179630cc06e864b1535013e0d5928c806704d402085b1039232e4286803318fe175c0278ced0be64dd443789cb27fa1e540ab404f839201040198c7f0bae32e428685b104a24dd443789cb039201042eb93fd000e0cb2019c0411972143402185b1039200cc66c860f0f2601444068251193a12340fb8c63009e30cc3e380531392271c4e08d6112b62f2c2df872b07423384119822b0bd5014e02181c92b82300a027c0410a1a010c0e487b9009d014665c81f719da1ec40e4803319b2183c020850d0086318c027c7751805010609a8ccb009e006c020832f1d2e17840d78c70809f013c1728cca809f013c028885716da07240438b4e80a301440278b6c80a3013c5d481c90082273c5a7804f9996012e0cf85e106ee5d5412697bf0382043436886e5093216b42d581410192017414b8039041a0192024c3e3005d011ecc1813480830104665404383921bc4091803319b1010609a8c3302ba006c020990318c5010602081c91d2e6704601812319da0ee41d940418bde557a01fc40500060ffa003c85707c6001a01dc857000d00ce01985e9006f49c410780c50b8d00ce0a09271041e01642f480a480631e742d185150f7e5b54a20875303723492017c603002900ae1ec82ef046d008e1ed801f070e0e2402e81ed0801007e1ed836102a209f200ac7c5109e1b6c365800f2aee005400f875b0c9600860db8d04803f00842d285a107fa0a5c12f80c900a900563e2884f2aee03040238015006200bc17c8515004262d4325844f08e61af200ac7c5109e030417c884b07f6011ca4a872b0db2003cabb880d002a007c01185150b0e04a40158283042500aea0b81b080471f1442780c1004316942d0805c803f003c3e2884f0182011c36c820f003e169403d82f905fa01745cb93c305ee163200fc07b292a1f1442786cb001e55dc2c398b50252192c01c844724f2503a00ac0c1008e0bf417c882900ba0b8c414820105be1c2c36585150b423f3c21992a90c9635f4a47940f04061e2c0cf801b0792007c6658c7f0392175c00a401f842e1cdc4cf8921260618941928cd6802b2f2c67081c919b257fc619400f826a00540ef98b103ba056c00794952cf6039405f80179e7e0bb200ac13503be00540dd967b292a07740dd939d2b16571a00ad495026a077c0ee8705202607042ea80e52aee62dc1f6817d024213cc38587c7019e003c406801b1d2e14fc29786cd095e0ff418a82df008e0be4bb68661002a05c40de81810d82065200aca251796332c12882dd19c232e460181a51939003e13c94208017050c89f400590b25f4a001c045000604d40ea800b051a071c1fa83f9001e054c12e82fd00de006c001813503aa0f540e3800b051a003c0a9805d01a60fe412e83f505fa01bccc1800508ae014400f8c0f06e62fa2007c7050375001615f83592bad000e010800b051a0bfc17783f9003e36dc12e801301a60fd400282fb000637ac00b8f051ece00ec04c80bb110a226c4538e4f029a3f642a8800f22360054a1986492ed6104436a401588fe040a007c04f04a64834706910f030a4442001c04f051a004cbfb88b11166228c46488991c9e003c69e8eef0046123c6ba8003002a00ac78781f32bae0d4c1ad803304a63ceca988c1b095e14ac6fc40339a7a4da40b985910cf23cca015c551048a088c9b4863d0872115c2298f2a80470cbc19a95d71e1d003e4598cb51162228c05d800f013235d419795d700cd0016010800b051e0a34177801f07f230f4011800501e62ab469e8ef905a20f6caeb8f0f05ce1a0a002c3f900160a34011929100da30f4010828705fa0bbc00f8db704ba004c1fa8deb002e4274887807d022e3f64b5280e3030a02c4002941c804730f4010800b051a0bf4177801f07f20fd401180171e0a427408b9691274e35d2011c0231df229fcb6f9a031e1d008ebfb88b3196a22c445180bb2d26025c00780df1aea0f6c19a95d721450086005828d07f2007c6db90471dee03cc0f188b3196a02ecb498099205e30f47ab4017865e49f4652400b803e0fe400980d307ea0b7c17c82ff00160e541e883d5002e017c010802302ee03b401580330582012c7f28321243a242c44d813c806703b40bb805f00260efc28d911f00660c847f28bcd20a60cd40b981e916c22d9c4f993690f4e1bb433f852680670e5400983bb121222ccbfa402b802600fc18f824b0776242c47a88c110f20e0c01b820b29ba115c3e7867b03de187c358996522fd008e0098f6d063e0eec48588c1006e53740f799651ee9008600990c3063e0eec48588c1006e53740f7996521a1005e00583d505de) (ReplayFast.packedGroup 6 0x1f5c08d8555029100a64588897005240e4bd58fcc805335b40f140178bd25e1400c85d5000e06e429f98af1ada0b8441c852f101a150425783070bd25e140dc8019000e14fcc5792870dde074c42b8001009e20b40148017065e0f3c1e5990100ee5b7c242848920e63bd4725906e8053050c0a085410a5e17a415083cf065e00b4ae3400d801a004c003c0070bc2001c09a83e326f9001e027882d03fe00bc01480430302062446f81bd0a1a0c2c09a800702e2006c3c887ab006e17a40f5860f0dd619d4063887e8053013c0148049989a0ee45f740298052012400d4029805e013c01483b901a613a402e814480531e340148bf717f666e400c40d38f1a1f3c0278c5318b266e42f8848d00322a2406680dd006e17a40268c6105fa034c3e1813c80bb03344d380dd0bd2050c289805c81bf65645db40dd819a00dc2f48347163261da06dc00d0eb50316bdf8134817700ec756409380a20a7a035c38707b209d4062814d00a2362a021c193007b04d401e87c7005e00641f780f92f0a010c2f7860103fe024c0b88189034e06a40c081bd0a1a01ac0b4826d1326065439387e312c216fc0c7818d11be0c2c003801b0f561e44098887e80d706f40c0850d0032024cbc280f90f8e01ac39580bb12c208942df85d511be0c2c06d878b0f3a1e8c00d81eb0f56183c43f40db93a206040ca8a2f132610ec1cf920681771bbc11887e30329010e1f786a907da1c2c0b8957709061bbc0c4818102d20654404826d0c2210ec364987124ca4e2c4cd897d09c64d5c1548830807b0ad40de802f007a06042f88170807b00bc0c0819b0032036c08780bb03fe215c18687b90a1a0064243801b035205a409a83df0e56237c07c978502e226cc1b98791032a1f0c06f88e712c226ec02196190fae184c30a8e870732063c0c68593007a0ca206dc0bb0a1a006424381ff0dde1c4c0cd87b910ae006c0c4830d078209b446f81350f220f8caf280f92f0a3a1a05dc019090e04d407c83e3000e4e3400d817115120652049c483090e059a024c007026900be0248134803305fc00c8135000e00bc04980e502a601fc05d87c316ea65ac6c18501021a099c037402f826a006474b81350032001c01786ed18ee013c624801b0f5631e42868be7077200043ba402f803204d41f1802f0009006600c8c8480e3025404b811301d604e4b1d4019809e06ac6248135003201c40a380dd0626056c00d8c7d18ea31e428a80db05ae1c54246893b0501056ec928c78828f31240d683c5177501c663b817f003206b46248135078a006c5f38bbb077201c463a871b262e5ed44ea8dc100f3239448340718bee31d200cc1ab0f8231240d68135078a0efc0bf879d02ee06bc63b815b0b461454656838901064ba4646836500e25e1400c82990d3e4c8c3508d7d028e01e4b6a81b930f105de1c48176835f1ec40d5813502ba05fc5f3879501061d642f98c7882ef31241dc8176835b05fc62481ad035e31dcc92804718f106be63a8c4902fe17dc0d6c28917cd06ae624817f184e273c5f341a5af0a03e490841a386da00fa0cec0330269065e07e803e830f327c09a418582ba04d20c1d5c7026905964198cd08267639463b403b877e00ec9424111afda04d207fc32d1035037e3f1817e809b17a406681c30286013206bc0df026902c640489ab0f5a006a00bc1d71072005c257402d95d2360c29082af2fb2362c2008503005a203441c883d095e66c416a406986da02ac2c7853b01fe1f5c08b878d0f1e059202dc32d103100ee0ce8134805300a401ac5e9019a070c01a81410076000c03440358f3a17a406681c30286050401a85ab0856035a014c03717fe00dc602805b0bd207dc30786750dd604cc01482010c4a25cc4bc925f1376522417980b117ca2ec40c180770b921204c4540b194b60a4c12a40298dd6301433a803700b617a4066813304024b7c3128921133e00a42749459099213c405882df30c26134c408bf08053301433a86eb04021894490899f25be172401486b30e161c4c16f8111318a61845d741338cea033414a98bb1c260b7c099413da5be04f20c1c71f17e900de2f480cd0e1200dc938842f0282083c139417d8e1a19ac012417b847e006a0bbd5c7175505ce1f1813482df054c1fe416d8bca4dbc0d19467303611d40348b4702a5015e166805702820ba42a2416b96560baa0b1c6f5072d01b6397806c80931cbc02440118e5e0042017c72f005d00ae397802a80471cbc01140158e5e005200cc72f003100ce178803282af1cbc0ab4005800a00ca0a9c2ff006502de05b8032829b0994019405380a600ca0a2c72f02c504b6397812c82231cbc08840e181c200ca052c72f014904f639799e4814f1cbc0534083810600ca028c051006504e6138803280c71cbc03141298e5e684a091c7bd006504869ac8032822f207c01941138d3600ca086cd3f0065041e3488032820b62dc019410384c600ca080c72f05e901c6397807081fb356401940f98e5e08e207bc72f046d03d65ec803281e7600401940ed83b200ca075d4a7006503a69f2803281cb5ea401940e3b02200ca06fd9750065034e3978d40818b241401940bfb22a00ca05dd8fb006502c6397952e815f1cbcb20409f9c5600ca04dc9a10065026634c8032812f217c01940958e4a00ca049c7230065)))) (q (q (ReplayFast.packedGroup 6 0x66c0c980070e1e1c0c0b88135263600b40c4818b10fa090c4eb8029290d00b600280230336001c0c9931b031221f44eb870f02e200a40e085d50bd22634498801901f21bbc3b08483063a12aa014c98d12621c0c05c80cd003203e43ef402380460f6401483891e5900a6002802307b2001c46f819305e6006c3c8813507fe0db401494f50026660c0fd40298cc219acaa48194804705a4022800503265f140c4802900360e2401187b10f5e06040ca85a30d39008e00297c5031200a400d87c10712064c1e280070e1e4c2c4eb88d70ff604d46f699e1004500a60028193078a001c3e782f3006e0692003c00511be064c00380832f8a006c0c487a70f2200a40b4813507b60f14185816f06da024c06498d9013627544e9820111ca49cc195877d1af100a6003802587b201ac0b74007800a001c091811102f5001e00280070db2040c00ec01b009e08fa003c005032605a438e80bb0336007446f8025012207ec0b8819533e634d44ea818111d603a4003801a804b001404581030b3a05ea00ec08b003a066c010810300a61b640ca8171004a048c0b44025800a064c69a818703010086002801b05ca08fa00ec005101e054c46f819301065f1400d81890a2e1e8c3d3830b003a05a401086e5093612640aa81f50a46062c0a6824f00a20a72010c159026900763d1880f0116054c1ec80b704ea001404a85170bc2203c2b182d90242126411681550072034408c81411002074c1274017823e053a00ac0370031004e00281f4801f53149779374801b1bd43788019006e30c2002c1730009001e1b9800e800b001c06b8005020a0034303400f8f5a08749e4400d800e054c03f83e30801002640181a0800f001c009817310ae006c00785ef002e00340038001009e04d4300860303fe002400e81e71a7622c445988af12d200a400a80ff065a271c4e0895b004a3e0c7c38f8502f2119c0108a852ff600643d585e91f12176424683370a1a58641cf80a3135604740c84025800e215c000800f026a1804301801d03ce22cc4b48029002a03fc4e0895b138e252400480171a76006c2f7800d005a00642f4802523a647448ea817908ce176454297fb091a135c3d5850d2c3215940c59910804b001c42b8001001e04d43008603003a079c45989690052005407f89c1250e22c448793ab0012005c69d882d004a5b0406a83cf079a02844c4402d800e215c000800f026a1804301801d03ce22cc4b48029002a03fc4e38977065a006c4e4898d25e224c465a88b12756002400b8d3b009e07fc41c883d0bde00848e8816b004a0cfc06c87e319910056027882d0086127c00a40298dde1bb400a4025803a079c45893ab116632d40038001009e003c09a860103fe05ac45b894312d2002400b8d3b0c06215c00d85ef001a1c4c15582b1005247bc78f918507f646ac06687d1004a00f2014c04f03fe006c0038021002a1bb407f8b2313926244c52401d8012003c09a86030c02215c00d85ef002e00340038f5f21de43a4010801d0e262e7c15590d507f602b43308101164643b426b81708043013c24f84eb007a04cc9f68c90803b43c423380f116d23bf400e8895275625140149a0709e9007607896c1010a425c87696c70041002642b801b002e0034003882d16320224bc2849f0bd204b40048f5f21d200741fe90d507260aac077832f16d20f3c77e891110760a9200ec3fb25c602b2004c8572f0a17a424f8089009e003c09a860103fe180c41e85ef002e0034003800103ce22cc45a8cb5123225a44a9800902f2005437680ff1382256c00e8f890bb200b40e0823d1db2062cb7880bd1e9e0274b0c8afe803b001c42b86ed01fe27044ad97850bd2127c044800f107a17bc00097a1003a176401681c103165bc42488ef513da279478d96c71e3900b600388570dda03fc4e084e9003605f4bc2880d06d2032c0948269027e62e419b8c9a803b5e140668f22802b013c0ff801b02e206f40c088df0312177428687ab26661e4418587688013474c7c39785093e000445888b3275632d448c816b1e4202bc09491e10012479a007c857001e005c0038135033e006c0f09577001a00b442786d9002a17a4052806d00fa1cf406d920123f247ac2ab801c802b215c0078007026a067c00d818b2aee013c00c803d0dde498c3c680151392271c00e898d12ee09bc9788cc8805b062c003804f0ed61de43e387c504fe1c1400e85d50bd2152c00c803d082e09bc3c682c31921005e00b8857001a001c09a81cd038a55dc00d8015003a1cc4016946d2db100b6b6395770ed628bc020854a803b32245608181157a007465b4017800e005c01681c1037617a429f80192f0a3c62016c007002e42a409a885700360334b3d800721d2013c00c803d2f0a498c135878d23a2571c4e380fb1d760db44728c151cb1005e42b800f0bde20f409a81d30036033c003804f002e07040df967b028600bc00c803d24c61e346a382752b8e272410a812506da00b449c982f30fe090464d402f802e4dba016c3fb0726096416a4029ad8e22c448b81e721d627b420f84070cea5dac87a40178baa003c09a81d310ae006c00680070002013c41685e9003200f4931878d1392271c4e08931131a23ac4bb801702ea06ecb3d939d2b8e0a84135821506da00a4451890f079e1eb418680b1067a) (q (ReplayFast.packedGroup 6 0x20c1c4879d006a168cce78019278a00443308487138225fc03b841717a25b54a2082ef037202ca009c005001a334461c83b900021bc430f860f014e4f144e4801101c62f446b08ca2802300141dc830b00021bc43c983bf07b2052c5e8400f800a003c61c8005001a334428683b900021bc430780110f561ed400d8ce7010600d4ad4801917a2121c27680771381004600086f1106d003e1dc80010de2003430787b1278a1dd44e0850d328d0036006800f072a05b4008804b00290046006808f000a17840238016801b0014023800f0002003400d80a70bc205b400c8013077230243d3870f0022095a009c005000219d43c786eb0326237c00994f5027664aa007c047000a00341728c690bc2145c00780210036000400e8be9057217bcaae8cb2803b001400685e1011e005e055813502a617840ac97bf0db2050c07a85ae802b001428b879d012e054c40780710681003ebe28be3000a0004be2818918d2003400d85170bc2003c0a987a7026a0f6c0cf927b18a6313498b89d507fa25dc03497be801f0ae42f7955d026900360258134801700141ec80010c3e001e01580e28003002c0008007001a04d400280150e061f041c487fb016a0f6c00f8ded04fa0bf49e88151062a057c16386053285001e00b800700160004041800f0dda0e24be28c5f14d6060c5e340158712005200bc1350002002c00b815d17f5005e002800b17fe04d41ed85b100021f041c480830ff600dc13e81570b520a62007c0051812001400580012f8a31a409a8017000a001c00597c518d200040418cdf001a3344bdb89c706160ee43ca8803197e1434c318ce727f200641138ba7001d00561ec8f2c801b002c0c28001800a002c0068cdf000200545e84001800a002cbe2800d18d2001c60483b919be006c401826d006e000400c86f524c62704c8d8ca2801b00343d1800700165f1401b80190046009400e85e1005100963818063041e09dc0a98296803b002cbe2801d00462edc38e800d0036001c01b80190f1a0094014cc59004f4cac6264025800a1e9c08c80270bde163c41789d512ee009466082f30345008e003800d00165f1400d801d006e006437a87a30f4e1e3401183b900b2037c527990513aa274c4bb927310da016c2ea805f101e145c012821900c630043e5836b095e084418389c4804b203c3d18153004a00fc0149593332e09dc0704029804e163c3e98661022e10a429d80d1037d009e3d18b8500ae05040b040258f460db404987d7029a163c13b827b00ad008e0028007001a002c00d801d006e006437a87a7014e498c18789c713822eb4472925f250e17b41df816f06da024c6ad80c90402026a00ec00d0016005600283d905de03dc012400d800a006c3d380070f1a002cbe28c5f17fe0ee41859927289e2f1c1df80a701c5002e002800b003600340278c92801b0014003800b00361e3400e800d187230240278c69077200dc00c86f5002a1e7ccd2830906e61eb447288eb00e60ca419d820706710056002803700321bd41dc8c390f1a660c0b2822702c639c44e3807917a10036002800d009e2fa2006c00500361e9c00e878d002a0e5410d83b90616513c006879f1036660c4e0816524be67546144015803a006c011804f002a1e9c93181351382660c92f802918b1008e00e804f006e006409a998318b24cac024401d800a006c3c6801d009e2fa401183b9006e31a46298019336e31642f080ab107e0b6c028805502860312011c005009e2fa400e808b0f46006c0118027184604bc4e392630029009e3c6821b18560034c9e881a8047001400e815300361e3465f8037003204d4651941919a217840ac97bf332e050409b401d800a0074604804f000a31a41dc80a6803b0014179801b009e2fa405380050f1a0ee46118c5306e600b462c85e1003a0efc9c18eac803b00143878cab0023163c055400b800e0074011801100161a2c6168027000a1c3c05a803700ca02ac2ea85e11712055c182882e804f002c34580230e06023417e80c908a6521c14d84f1004e1de401782d301ba0504bc281bb02160664073402f88521052013c70305fa032414d827b04ee1b8c027879b024e07f401c85191c8d002e02787030f361efc00582fd01920a6c371827704f6049c03d81fd1c8d002e0058a31004d002e05a82c7026a1efc3fd800b00a900b6cdb8014802300140168cbf002233442868c390f7230243ca80230dda1a2c6518ce70c2266e43ba801903ee31a2008c005005a32fc6048c390e06008c3cd801100321a2c65197850da6339c21d803118d20ee401791e50baa28ba018c00502220204043930680230044011402d804600b4008802d0e06008c3cd82e5000a006428e880f0f7e302461c8c69077200bc2ea98e71a1a1e7cbc286d30ea6000c8e8402f800a0ee43ca86ed1ce220845e889c9290e24c405c88cf194500b60028c090f2a30e438180230dda1f3c668802d005e0064243804f18d20ee4738882117a22724177948712620e6c018402f800a30240fb948918d202ec151402d800a01d41134029b3aa3132011c1530206026404b809f00de3e6c060401d800a30c400e8cdf17fe001c0ce89cf18bd0076002801d19be2ffc00386ab28c2273c2ea8c5f03ee0454104401d800a337c01d83c318bd001e0f5800500460074002879b0046) (ReplayFast.packedGroup 4 0x6552007c0050002002c0c986f10f26001c006861f0032089c60483b91ce220845e889c905de24c409a83df1946038c05980b9119d002e00580010de21e4c003821b00361ecc1e1830d0c1e00d400c85d7090e518403895cb001e52a415b89d332ee2efa007c0070436006c1ca80350002002c3c983c30032175ca308071090e1bc43d9860f0092037c2fa82c880170014003821b0036237c3d983c3065e00340fc80010c1e00d400c84870de605c40fd99770592275c4ea816912722f7c03882410a1a28ac067818108661fa43058a9e800f001400680070326066c0de800b02d20f1409a83db001e0044002838901061e7446f81930002187c1fe82df05f219dc17e806700c201940ca814305964ba2008c0050002187c00d82f30f4e054cc8283fd13ae03f426d80cd0031003e1e2800107fe0db41c4801b1a5e02fa003c0050002187c007801300222f741ec800680270014604401180021bc4006801100322fec5d68daf090e1c741368008802300d400d87a7001a00043078bfb175a641441289d6801f000437883b9001e0044009830f1765004e006800f002230bca448019265630a2008c00b07720004378830f000a00345e280010de23064ae58bbf2f6a141400d80350451003e002800f07720004378800d0c1e32fc61c8cd10026))) (q (ReplayFast.packedGroup 3 0x14150801301760efc0038c690e3a04d4008800302a6003c00680010c3e0ff41b680fd0192033414e80190152041c2438c6100120ab44de4013800a001c634800100221e4c0018153001e23844e9886d1206006409581088023001c027818880070014003804f18d206240008be300260044002800305be001c0278c690e1e00040c4879300360bcc3d3828b0185004e008801b05e63a74c034011800a001c027818918d2003c01a80270031003e0068007009e3162005c0010c3e025c0cb4007800a0034003800b037a33444e78bfa80170014005800f29122f441ca8007065e3ab401a801b032601341008c0906e6) (q (ReplayFast.packedGroup 1 0x23c005803f00a60324626839118c203b469a8a0b18a500260018001012e03cc09a4001826a000c00380010c3e002498d8bb707be038a004c01b009e) (ReplayFast.packedGroup 0 0x3026a00040198005000600040418097000e31a46118009176e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39983 : (runProg 6 (evenMask 217) (s39983,get4 s39983 0) p39983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,(R Z7135 u94 94),(R u1 Z4 1)⟩,⟨Z864,(R Z4073 u15 15),(R Z7766 u94 94),Z864⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2443,Z6379,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z164 68),Z3372,(R Z7264 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z4394 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R (R Z5690 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2684,(R (R Z6568 u64 64) u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3593,(R Z7462 u80 80),(R u68 Z366 68)⟩,⟨(R u86 Z1224 86),Z4679,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5862,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u117 Z2785 117),(R Z6787 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3789,Z7641,(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),(R (R Z5011 u15 15) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z6991 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3183,Z7168,(R u65 Z22 65)⟩,⟨Z940,Z4196,Z7805,Z940⟩,⟨(R u106 Z1740 106),(R Z5417 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2576,Z6434,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z187 1),Z3420,(R Z7319 u64 64),(R u1 Z187 1)⟩,⟨Z1129,Z4498,Z1129,Z1129⟩,⟨Z1935,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1935,Z1935⟩,⟨Z2707,(R Z6626 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3641,Z7501,(R u65 Z415 65)⟩,⟨Z1300,Z4706,Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),(R Z6843 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3829,Z7682,(R u78 Z631 78)⟩,⟨Z1464,(R Z5045 u15 15),Z1464,Z1464⟩,⟨(R u106 Z2270 106),Z6210,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7023,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3247,(R Z7197 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4250,(R Z7839 u64 64),(R u4 Z973 4)⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨Z2634,(R Z6490 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3491,(R Z7409 u80 80),(R (R Z254 u14 14) u22 22)⟩,⟨Z1161,(R (R Z4595 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1966,Z5802,Z1966,Z1966⟩,⟨(R u53 Z2729 53),(R Z6670 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3691,Z7544,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1368,(R (R (R Z4930 u15 15) u48 48) u112 112),Z1368,Z1368⟩,⟨(R u106 Z2181 106),Z6034,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2891,Z6893,Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z3873,(R Z7722 u64 64),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1564,(R Z5263 u103 103),Z1564,Z1564⟩,⟨Z2323,Z6270,Z2323,Z2323⟩,⟨(R u121 Z3029 121),Z7062,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3311 u112 112),(R Z7237 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R Z4312 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R Z5567 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z6534 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R Z329 u103 103),Z3548,(R Z7438 u80 80),(R Z329 u103 103)⟩,⟨Z1189,(R (R Z4660 u48 48) u112 112),Z1189,Z1189⟩,⟨Z1998,(R (R Z5843 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2749 117),Z6731,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z543,Z3738,Z7586,Z543⟩,⟨Z1388,(R Z4962 u15 15),Z1388,Z1388⟩,⟨Z2208,(R Z6098 u64 64),Z2208,Z2208⟩,⟨(R u57 Z2921 57),(R Z6938 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z756 u80 80),Z3918,(R Z7743 u94 94),(R Z756 u80 80)⟩,⟨(R u96 Z1588 96),(R Z5326 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6330 u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3088,Z7089,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u53 Z3123 53) 57),Z7143,(R u1 Z9 1)⟩,⟨Z888,(R (R (R Z4093 u15 15) u48 48) u112 112),Z7779,Z888⟩,⟨(R u1 Z1663 1),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u112 112),(R Z6398 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3380,Z7279,(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z4406,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1881 53),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2693,Z6578,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z379 68),Z3599,(R (R Z7473 u64 64) u80 80),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z4686,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u112 112),Z5868,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6800,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z595 u80 80),Z3795,(R (R Z7651 u64 64) u94 94),(R Z595 u80 80)⟩,⟨(R u96 Z1427 96),(R Z5027 u15 15),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2239,(R Z6166 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2945 121),(R Z6997 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3208 u94 94),(R Z7178 u94 94),(R u65 Z26 65)⟩,⟨Z945,Z4220,Z7812,Z945⟩,⟨(R u106 Z1746 106),(R (R (R Z5457 u48 48) u103 103) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2598,(R Z6446 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3427,(R Z7353 u94 94),(R u65 Z207 65)⟩,⟨Z1135,(R Z4524 u103 103),Z1135,Z1135⟩,⟨Z1942,(R Z5741 u103 103),Z1942,Z1942⟩,⟨Z2714,Z6638,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z424 65),Z3647,Z7513,(R u65 Z424 65)⟩,⟨Z1311,Z4716,Z1311,Z1311⟩,⟨(R u106 Z2164 106),(R Z5990 u94 94),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2845 117),Z6863,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3835,(R Z7688 u94 94),(R u78 Z635 78)⟩,⟨Z1472,(R Z5053 u15 15),Z1472,Z1472⟩,⟨Z2278,Z6224,Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z7031,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3259,Z7202,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4272 u90 90) u103 103),(R Z7847 u64 64),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5525 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2645,Z6498,Z2645,Z2645⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3498,(R (R Z7413 u80 80) u94 94),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1167,(R (R Z4621 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1972,(R (R Z5818 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u53 Z2736 53),(R Z6688 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3719,Z7554,(R Z515 u15 15)⟩,⟨Z1373,(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),Z1373,Z1373⟩,⟨(R u106 Z2185 106),Z6054,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2903,(R Z6902 u80 80),Z2903,Z2903⟩⟩,⟨⟨Z744,Z3877,Z7728,Z744⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5293 u48 48) u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2336,(R Z6290 u64 64),Z2336,Z2336⟩,⟨(R u121 Z3039 121),(R Z7070 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3325,Z7244,(R u4 Z151 4)⟩,⟨Z1023,Z4336,Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R (R Z5571 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,(R Z6542 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z334,Z3574,(R (R Z7444 u80 80) u94 94),Z334⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4664 u48 48) u112 112),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2030,(R (R Z5847 u48 48) u112 112),Z2030,Z2030⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z548 4),Z3743,Z7601,(R u4 Z548 4)⟩,⟨Z1392,(R (R Z4968 u15 15) u103 103),Z1392,Z1392⟩,⟨Z2219,(R Z6110 u80 80),Z2219,Z2219⟩,⟨(R u57 Z2929 57),Z6953,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z3966,(R Z7751 u94 94),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1595,(R Z5358 u90 90),Z1595,Z1595⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6346 u64 64) u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3093,Z7101,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3149 117) 121),(R Z7151 u64 64),(R u1 Z13 1)⟩,⟨(R u86 Z903 86),(R Z4100 u15 15),(R Z7786 u64 64),(R u86 Z903 86)⟩,⟨(R u65 Z1698 65),(R Z5406 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6409 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3386,(R Z7289 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1118 86),Z4420,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u53 Z1888 53),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2698,(R Z6598 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z3610,(R (R Z7482 u64 64) u80 80),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z4691,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),(R Z5895 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2809 53),(R Z6828 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3801,Z7661,(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1439 96),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2250,Z6182,Z2250,Z2250⟩,⟨(R u57 Z2950 57),Z7005,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3233 u64 64),(R Z7188 u80 80),(R u65 Z30 65)⟩,⟨Z958,Z4234,Z7821,Z958⟩,⟨Z1761,(R (R Z5488 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2605,(R Z6454 u94 94),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z214 65),Z3469,Z7392,(R u65 Z214 65)⟩,⟨Z1143,(R Z4536 u103 103),Z1143,Z1143⟩,⟨Z1949,(R Z5752 u103 103),Z1949,Z1949⟩,⟨Z2718,(R Z6649 u64 64),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z431 65),Z3675,(R Z7521 u64 64),(R u65 Z431 65)⟩,⟨Z1346,Z4725,Z1346,Z1346⟩,⟨(R u106 Z2171 106),Z6006,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2875,(R Z6873 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z651,Z3854,Z7705,Z651⟩,⟨(R Z1496 u94 94),(R Z5207 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u57 Z3011 57),(R Z7038 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3292,Z7213,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z7851 u64 64),(R u4 Z989 4)⟩,⟨Z1815,(R Z5540 u103 103),Z1815,Z1815⟩,⟨Z2649,Z6510,Z2649,Z2649⟩⟩,⟨⟨Z291,Z3505,(R (R Z7422 u64 64) u80 80),Z291⟩,⟨Z1175,(R (R Z4649 u48 48) u112 112),Z1175,Z1175⟩,⟨Z1976,(R (R Z5822 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u117 Z2740 117),(R Z6706 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z525,Z3726,Z7562,Z525⟩,⟨Z1377,(R (R Z4949 u15 15) u90 90),Z1377,Z1377⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨Z2907,Z6910,Z2907,Z2907⟩⟩,⟨⟨Z748,Z3881,(R Z7735 u94 94),Z748⟩,⟨(R u96 Z1580 96),(R (R Z5297 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2346,(R Z6306 u80 80),Z2346,Z2346⟩,⟨Z3072,(R Z7075 u80 80),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3339,(R Z7250 u94 94),(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),Z4352,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5585,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2674,(R Z6550 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3581,(R (R Z7448 u80 80) u94 94),(R u4 Z341 4)⟩,⟨(R u86 Z1212 86),(R (R Z4668 u48 48) u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2042,(R (R Z5851 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u53 Z2758 53),(R Z6749 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3763,Z7619,(R u4 Z557 4)⟩,⟨Z1397,(R Z4977 u15 15),Z1397,Z1397⟩,⟨Z2223,Z6126,Z2223,Z2223⟩,⟨(R u121 Z2933 121),Z6965,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4060 u15 15) u90 90),(R Z7756 u94 94),(R u1 Z814 1)⟩,⟨Z1599,(R (R Z5368 u90 90) u103 103),Z1599,Z1599⟩,⟨Z2412,Z6358,Z2412,Z2412⟩,⟨Z3097,Z7116,Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3179 u64 64),Z7160,(R u1 Z17 1)⟩,⟨Z924,(R Z4114 u15 15),Z7797,Z924⟩,⟨(R Z1734 u42 42),(R Z5410 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3413,(R Z7301 u80 80),(R u1 Z176 1)⟩,⟨(R u86 Z1125 86),(R (R Z4488 u48 48) u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1914 117),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2703,Z6610,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z401 1),Z3633,(R (R Z7487 u64 64) u80 80),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),Z4698,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5962,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2819 53),(R Z6839 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z626 78),Z3823,Z7674,(R u78 Z626 78)⟩,⟨Z1450,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1450,Z1450⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6194 u94 94),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z2973 121),Z7010,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3243,(R (R Z7192 u80 80) u94 94),(R u65 Z34 65)⟩,⟨Z967,Z4242,(R Z7829 u64 64),Z967⟩,⟨Z1773,(R (R Z5493 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2610,Z6470,Z2610,Z2610⟩⟩,⟨⟨Z228,Z3473,(R Z7400 u80 80),Z228⟩,⟨Z1155,(R Z4548 u103 103),Z1155,Z1155⟩,⟨Z1961,(R (R Z5798 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2724 53),Z6658,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3684,(R (R Z7530 u64 64) u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1363,Z4732,Z1363,Z1363⟩,⟨(R u106 Z2176 106),Z6022,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2883 u64 64),(R Z6882 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z3861,(R Z7711 u64 64),(R u78 Z696 78)⟩,⟨Z1507,Z5234,Z1507,Z1507⟩,⟨Z2316,(R Z6253 u94 94),Z2316,Z2316⟩,⟨(R u57 Z3015 57),Z7047,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u96 Z3299 96),(R Z7226 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4300 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R (R Z5559 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6524,Z2661,Z2661⟩⟩,⟨⟨(R Z306 u15 15),Z3543,(R Z7430 u80 80),(R Z306 u15 15)⟩,⟨Z1179,(R (R Z4653 u48 48) u112 112),Z1179,Z1179⟩,⟨Z1986,(R (R Z5839 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2744 117),(R Z6721 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z535,Z3732,Z7574,Z535⟩,⟨Z1384,(R (R Z4955 u15 15) u103 103),Z1384,Z1384⟩,⟨Z2196,Z6078,Z2196,Z2196⟩,⟨Z2911,(R Z6931 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z752 u80 80),Z3885,(R Z7739 u94 94),(R Z752 u80 80)⟩,⟨(R u96 Z1584 96),Z5311,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6318 u80 80),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3083,(R (R Z7081 u64 64) u80 80),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3353,(R Z7254 u94 94),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4368,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1860 68),(R (R Z5680 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R Z6561 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3586,(R Z7455 u80 80),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4672 u48 48) u112 112),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2056 u48 48),Z5856,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2781 117),(R Z6778 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3780,(R Z7626 u64 64),(R u4 Z564 4)⟩,⟨Z1409,(R (R Z5007 u15 15) u103 103),Z1409,Z1409⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨(R u121 Z2937 121),Z6978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4065 u15 15),(R Z7761 u94 94),(R u65 Z849 65)⟩,⟨(R u96 Z1641 96),(R Z5388 u90 90),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6370,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3101,Z7126,Z3101,Z3101⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u53 Z3110 53) 57),(R (R Z7136 u64 64) u94 94),(R u1 Z5 1)⟩,⟨Z879,(R Z4076 u15 15),(R (R Z7767 u64 64) u94 94),Z879⟩,⟨(R u96 (R Z1657 u80 80) 96),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2446,Z6382,Z2446,Z2446⟩⟩,⟨⟨(R u68 Z165 68),Z3373,Z7272,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z4396 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R (R Z5691 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2689,Z6570,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z367 68),Z3594,(R Z7466 u80 80),(R u68 Z367 68)⟩,⟨(R u96 Z1226 96),Z4682,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2079 u103 103),Z5865,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6791 u80 80),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3791,(R Z7642 u64 64),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5022 u15 15) u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R Z6992 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3205,(R Z7169 u64 64),(R u65 Z23 65)⟩,⟨Z941,Z4200,Z7806,Z941⟩,⟨Z1741,(R (R Z5424 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2581,Z6438,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z192 1),Z3422,(R Z7331 u64 64),(R u1 Z192 1)⟩,⟨Z1130,Z4506,Z1130,Z1130⟩,⟨Z1937,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1937,Z1937⟩,⟨Z2709,(R Z6628 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z418 65),Z3642,Z7506,(R u65 Z418 65)⟩,⟨Z1302,Z4707,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),(R Z6844 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3830,(R Z7684 u64 64),(R u78 Z632 78)⟩,⟨Z1469,(R Z5046 u15 15),Z1469,Z1469⟩,⟨(R u106 Z2271 106),Z6214,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7025,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3256,(R Z7198 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4252,(R Z7841 u64 64),(R u4 Z976 4)⟩,⟨Z1790,Z5505,Z1790,Z1790⟩,⟨Z2635,(R Z6492 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3493,(R (R Z7410 u64 64) u80 80),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1162,(R (R Z4596 u48 48) u112 112),Z1162,Z1162⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨(R u53 Z2731 53),(R Z6672 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3692,(R Z7545 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1369,(R (R Z4937 u15 15) u90 90),Z1369,Z1369⟩,⟨(R u106 Z2182 106),(R Z6042 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2896,Z6895,Z2896,Z2896⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z3874,Z7723,(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1566,(R (R Z5278 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2325,Z6274,Z2325,Z2325⟩,⟨(R u121 Z3036 121),Z7066,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3317,(R Z7238 u94 94),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4316,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R (R Z5568 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R Z6537 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z330 u103 103),Z3550,(R Z7440 u80 80),(R Z330 u103 103)⟩,⟨Z1192,(R (R Z4661 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2000,(R (R Z5844 u48 48) u112 112),Z2000,Z2000⟩,⟨(R u117 Z2750 117),(R Z6733 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z544,Z3739,(R Z7588 u94 94),Z544⟩,⟨Z1389,(R Z4963 u15 15),Z1389,Z1389⟩,⟨Z2210,(R Z6100 u64 64),Z2210,Z2210⟩,⟨(R u57 Z2922 57),(R Z6940 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3950,(R (R Z7747 u64 64) u94 94),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1589 96),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2382,(R Z6334 u80 80),Z2382,Z2382⟩,⟨Z3089,Z7093,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u117 Z3136 117) 121),Z7145,(R u1 Z10 1)⟩,⟨(R Z890 u22 22),(R (R (R Z4094 u15 15) u48 48) u112 112),(R Z7781 u64 64),(R Z890 u22 22)⟩,⟨(R u1 Z1674 1),(R Z5403 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6400 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3382,Z7281,(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),Z4408,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1883 53),(R Z5719 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2694,Z6582,Z2694,Z2694⟩⟩,⟨⟨(R Z384 u80 80),Z3601,(R Z7475 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1242 57),Z4688,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨Z2806,Z6804,Z2806,Z2806⟩⟩,⟨⟨Z599,Z3797,Z7656,Z599⟩,⟨Z1429,(R Z5028 u15 15),Z1429,Z1429⟩,⟨Z2240,Z6170,Z2240,Z2240⟩,⟨Z2946,(R Z6999 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3209 u94 94),Z7182,(R u65 Z27 65)⟩,⟨Z948,(R (R Z4226 u48 48) u112 112),(R Z7814 u64 64),Z948⟩,⟨(R u106 Z1749 106),(R (R Z5474 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2599,(R Z6448 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3428,(R (R Z7361 u64 64) u94 94),(R u65 Z208 65)⟩,⟨Z1137,(R (R (R Z4525 u48 48) u103 103) u112 112),Z1137,Z1137⟩,⟨Z1945,(R Z5743 u103 103),Z1945,Z1945⟩,⟨Z2715,Z6642,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z427 65),Z3649,Z7516,(R u65 Z427 65)⟩,⟨Z1312,Z4718,Z1312,Z1312⟩,⟨(R u106 Z2166 106),Z5994,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2847 117),(R Z6868 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z637,Z3837,(R Z7691 u94 94),Z637⟩,⟨Z1473,(R Z5196 u90 90),Z1473,Z1473⟩,⟨(R u106 Z2282 106),Z6226,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3002 57),(R Z7033 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨Z88,Z3260,Z7204,Z88⟩,⟨(R u4 Z984 4),(R (R (R Z4285 u48 48) u90 90) u112 112),(R Z7848 u64 64),(R u4 Z984 4)⟩,⟨Z1805,Z5529,Z1805,Z1805⟩,⟨Z2646,Z6502,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z269 78),Z3500,(R Z7417 u80 80),(R u78 Z269 78)⟩,⟨Z1169,(R (R Z4622 u48 48) u112 112),Z1169,Z1169⟩,⟨Z1973,(R (R Z5819 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z6690,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z3721,Z7555,Z517⟩,⟨Z1374,(R (R Z4946 u15 15) u90 90),Z1374,Z1374⟩,⟨(R u106 Z2186 106),Z6058,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2904,Z6904,Z2904,Z2904⟩⟩,⟨⟨Z745,Z3878,(R Z7731 u64 64),Z745⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5294 u48 48) u112 112),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2342,(R Z6294 u80 80),Z2342,Z2342⟩,⟨(R u121 Z3040 121),(R Z7071 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3327,(R Z7247 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),(R (R Z4342 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,(R Z6545 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3575,(R (R Z7445 u80 80) u94 94),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R Z4665 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R (R Z5848 u48 48) u112 112),Z2033,Z2033⟩,⟨(R u53 Z2754 53),Z6742,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3746,Z7602,(R u4 Z551 4)⟩,⟨Z1393,(R (R (R Z4972 u15 15) u48 48) u112 112),Z1393,Z1393⟩,⟨Z2220,Z6114,Z2220,Z2220⟩,⟨(R u121 Z2930 121),Z6957,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z3971,(R Z7752 u94 94),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1596,(R Z5360 u90 90),Z1596,Z1596⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6348 u64 64) u80 80),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3094,Z7105,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3158,Z7152,(R u1 Z14 1)⟩,⟨(R Z914 u90 90),(R Z4104 u15 15),Z7791,(R Z914 u90 90)⟩,⟨(R u65 Z1700 65),(R Z5407 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6410 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3388,(R Z7291 u64 64),(R u68 Z173 68)⟩,⟨(R u86 Z1121 86),(R Z4472 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1903 117),(R Z5726 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,(R Z6600 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z395 1),Z3613,(R Z7483 u80 80),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),Z4694,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2105 u42 42),(R Z5914 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2810 53),Z6831,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3803,Z7665,(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1444 u90 90),(R (R (R Z5037 u15 15) u48 48) u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2252,Z6186,Z2252,Z2252⟩,⟨(R u57 Z2951 57),Z7006,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3234 u64 64),(R Z7189 u80 80),(R u65 Z31 65)⟩,⟨Z961,Z4236,(R Z7822 u64 64),Z961⟩,⟨Z1765,(R (R Z5490 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2607,Z6458,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3470,(R Z7394 u64 64),(R u65 Z218 65)⟩,⟨Z1146,(R Z4538 u103 103),Z1146,Z1146⟩,⟨Z1951,(R (R Z5789 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u53 Z2721 53),(R Z6650 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z436,Z3680,(R Z7522 u94 94),Z436⟩,⟨Z1347,Z4726,Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z6010,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2878,(R Z6877 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z683 78),Z3858,Z7706,(R u78 Z683 78)⟩,⟨(R Z1497 u94 94),(R (R Z5215 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2299,Z6242,Z2299,Z2299⟩,⟨(R u57 Z3012 57),Z7042,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u96 Z3294 96),(R Z7214 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4290 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1816 u103 103),(R (R Z5552 u48 48) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2658,Z6514,Z2658,Z2658⟩⟩,⟨⟨Z297,Z3506,(R Z7423 u80 80),Z297⟩,⟨Z1176,(R (R Z4650 u48 48) u112 112),Z1176,Z1176⟩,⟨Z1981,Z5823,Z1981,Z1981⟩,⟨(R u117 Z2741 117),(R Z6708 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z526,Z3727,(R Z7565 u64 64),Z526⟩,⟨Z1378,(R (R Z4951 u15 15) u90 90),Z1378,Z1378⟩,⟨Z2191,Z6070,Z2191,Z2191⟩,⟨Z2908,Z6911,Z2908,Z2908⟩⟩,⟨⟨Z749,Z3882,(R Z7736 u94 94),Z749⟩,⟨(R u96 Z1581 96),Z5302,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2347,(R (R Z6309 u80 80) u94 94),Z2347,Z2347⟩,⟨(R Z3073 u64 64),(R Z7076 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3341,(R Z7251 u94 94),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z4356,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z5586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,(R Z6553 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z345 4),Z3582,(R (R Z7450 u80 80) u94 94),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),(R (R Z4669 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2046,(R (R Z5852 u48 48) u112 112),Z2046,Z2046⟩,⟨(R u53 Z2759 53),Z6753,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3775,Z7620,(R u4 Z560 4)⟩,⟨Z1398,(R (R (R Z4995 u15 15) u48 48) u112 112),Z1398,Z1398⟩,⟨Z2224,(R Z6129 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2934 121),Z6967,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4061 u15 15),(R Z7757 u94 94),(R u65 Z840 65)⟩,⟨Z1605,(R (R Z5371 u90 90) u103 103),Z1605,Z1605⟩,⟨Z2413,(R Z6361 u94 94),Z2413,Z2413⟩,⟨Z3098,(R Z7117 u64 64),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3180 u64 64),Z7161,(R u1 Z18 1)⟩,⟨Z928,(R Z4116 u15 15),Z7800,Z928⟩,⟨Z1735,(R Z5411 u90 90),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6425,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3415,(R Z7305 u80 80),(R u1 Z180 1)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4490,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u117 Z1917 117),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2704,Z6614,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z402 1),Z3635,(R (R Z7488 u64 64) u80 80),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z4700,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5966,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2820 53),(R Z6840 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3826,Z7676,(R u78 Z627 78)⟩,⟨Z1455,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1455,Z1455⟩,⟨(R Z2266 u42 42),(R Z6196 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2974 121),Z7013,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3244,(R Z7193 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,Z4244,(R Z7831 u64 64),Z968⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨Z2611,Z6478,Z2611,Z2611⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3475,(R (R Z7401 u80 80) u94 94),(R (R Z249 u14 14) u22 22)⟩,⟨Z1156,(R Z4552 u103 103),Z1156,Z1156⟩,⟨Z1962,(R (R Z5799 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6662,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3686,Z7533,(R Z464 u42 42)⟩,⟨Z1364,(R Z4922 u15 15),Z1364,Z1364⟩,⟨(R u106 Z2177 106),(R Z6026 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2884 u64 64),(R Z6883 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z3862,(R Z7717 u64 64),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R Z5251 u48 48) u112 112),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨Z2319,(R Z6254 u94 94),Z2319,Z2319⟩,⟨(R u121 Z3026 121),Z7048,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u96 Z3303 96),(R Z7228 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4303 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5562,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6526,Z2662,Z2662⟩⟩,⟨⟨Z315,Z3545,(R Z7432 u80 80),Z315⟩,⟨Z1180,(R (R Z4656 u48 48) u112 112),Z1180,Z1180⟩,⟨Z1988,(R (R Z5840 u48 48) u112 112),Z1988,Z1988⟩,⟨(R u117 Z2745 117),Z6723,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z538,Z3733,Z7576,Z538⟩,⟨Z1385,(R Z4958 u15 15),Z1385,Z1385⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R u57 Z2914 57),(R Z6934 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z753 u80 80),Z3886,(R (R Z7740 u64 64) u94 94),(R Z753 u80 80)⟩,⟨(R u96 Z1585 96),Z5312,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6322 u80 80),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3085,Z7084,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3355,(R Z7255 u94 94),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4376,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1862 68),(R (R Z5687 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,(R Z6562 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3587,(R Z7459 u80 80),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),Z4674,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2068,Z5859,Z2068,Z2068⟩,⟨(R u117 Z2782 117),(R Z6779 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3784,(R Z7629 u64 64),(R u4 Z566 4)⟩,⟨Z1410,(R (R Z5008 u15 15) u103 103),Z1410,Z1410⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u121 Z2938 121),Z6980,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4066 u15 15),(R (R Z7762 u64 64) u94 94),(R u65 Z851 65)⟩,⟨(R u96 Z1650 96),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6374,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3102,(R Z7127 u64 64),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 (R u53 Z3116 53) 57),Z7138,(R u1 Z7 1)⟩,⟨(R Z885 u22 22),(R (R Z4077 u15 15) u103 103),(R (R Z7768 u64 64) u94 94),(R Z885 u22 22)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6386,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z166 68),Z3375,Z7274,(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z4398,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),(R (R Z5692 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2690,Z6574,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),Z3595,(R Z7468 u80 80),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),Z4683,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5866,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u117 Z2787 117),(R (R Z6792 u64 64) u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3792,(R Z7646 u94 94),(R u68 Z587 68)⟩,⟨(R u96 Z1425 96),(R Z5023 u15 15),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2237,Z6160,Z2237,Z2237⟩,⟨(R u121 Z2943 121),(R Z6995 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3206 u94 94),Z7170,(R u65 Z24 65)⟩,⟨Z942,Z4206,(R Z7807 u64 64),Z942⟩,⟨(R u106 Z1743 106),Z5430,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2582,Z6440,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3424,(R Z7342 u64 64),(R u65 Z202 65)⟩,⟨Z1132,Z4512,Z1132,Z1132⟩,⟨Z1939,(R Z5738 u103 103),Z1939,Z1939⟩,⟨Z2710,Z6630,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z421 65),Z3644,Z7510,(R u65 Z421 65)⟩,⟨Z1305,Z4708,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3832,(R Z7686 u64 64),(R u78 Z633 78)⟩,⟨Z1470,(R Z5048 u15 15),Z1470,Z1470⟩,⟨(R u106 Z2272 106),Z6218,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3257,(R Z7200 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4256 u90 90),(R Z7842 u64 64),(R u4 Z978 4)⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨Z2636,(R Z6493 u94 94),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z263 78),Z3495,(R Z7411 u80 80),(R u78 Z263 78)⟩,⟨Z1163,Z4608,Z1163,Z1163⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z6678,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,Z3696,Z7546,Z493⟩,⟨Z1370,(R (R Z4938 u15 15) u90 90),Z1370,Z1370⟩,⟨(R u106 Z2183 106),Z6046,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2897,Z6899,Z2897,Z2897⟩⟩,⟨⟨Z742,Z3875,(R Z7726 u64 64),Z742⟩,⟨Z1568,(R (R Z5285 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2330,Z6278,Z2330,Z2330⟩,⟨(R u121 Z3037 121),(R Z7068 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3319,Z7241,(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z4324,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R (R Z5569 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z6538 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z332 u103 103),Z3566,(R Z7442 u80 80),(R Z332 u103 103)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4662 u48 48) u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2001,(R (R Z5845 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z545,Z3741,(R Z7591 u94 94),Z545⟩,⟨Z1390,(R Z4964 u15 15),Z1390,Z1390⟩,⟨Z2215,Z6102,Z2215,Z2215⟩,⟨(R u57 Z2926 57),(R Z6942 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z3954,(R Z7748 u94 94),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1591,(R Z5339 u90 90),Z1591,Z1591⟩,⟨(R u78 Z2383 78),(R Z6340 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3091,(R Z7094 u64 64),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3142 117) 121),Z7146,(R u1 Z11 1)⟩,⟨(R u86 Z891 86),(R (R (R Z4095 u15 15) u48 48) u112 112),Z7784,(R u86 Z891 86)⟩,⟨(R u65 Z1689 65),(R Z5404 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6402,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3384,(R Z7282 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1114 86),Z4412,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1885 53),(R Z5720 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2696,Z6589,Z2696,Z2696⟩⟩,⟨⟨Z387,Z3603,(R Z7477 u80 80),Z387⟩,⟨(R u57 Z1248 57),Z4689,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),(R Z6805 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z618,Z3799,Z7658,Z618⟩,⟨Z1430,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1430,Z1430⟩,⟨Z2241,(R Z6174 u80 80),Z2241,Z2241⟩,⟨(R u57 Z2947 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,Z7186,(R u65 Z28 65)⟩,⟨Z954,(R (R Z4228 u48 48) u112 112),(R Z7817 u64 64),Z954⟩,⟨(R u106 Z1752 106),Z5476,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2601,Z6450,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3430,Z7386,(R u65 Z212 65)⟩,⟨Z1140,(R (R (R Z4526 u48 48) u103 103) u112 112),Z1140,Z1140⟩,⟨Z1947,(R Z5745 u103 103),Z1947,Z1947⟩,⟨Z2716,Z6644,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3651,Z7518,(R u65 Z428 65)⟩,⟨Z1313,Z4720,Z1313,Z1313⟩,⟨(R u106 Z2167 106),Z5998,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2857 u103 103),Z6871,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z639,Z3839,(R Z7695 u94 94),Z639⟩,⟨Z1485,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1485,Z1485⟩,⟨(R u106 Z2284 106),(R Z6232 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3003 57),(R Z7035 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3261,(R Z7205 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4286 u48 48) u90 90) u112 112),Z7849,(R u4 Z986 4)⟩,⟨(R Z1813 u103 103),(R (R (R Z5535 u48 48) u103 103) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,Z6506,Z2647,Z2647⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3501,(R Z7419 u80 80),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1172,(R (R Z4624 u48 48) u112 112),Z1172,Z1172⟩,⟨Z1974,(R (R Z5820 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2738 117),Z6694,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3722,(R Z7556 u64 64),(R Z518 u15 15)⟩,⟨Z1375,(R (R Z4947 u15 15) u90 90),Z1375,Z1375⟩,⟨(R u106 Z2187 106),(R Z6061 u94 94),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2905,Z6906,Z2905,Z2905⟩⟩,⟨⟨Z746,Z3879,(R Z7732 u64 64),Z746⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5295 u48 48) u112 112),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2344,(R Z6298 u80 80),Z2344,Z2344⟩,⟨(R u121 Z3041 121),(R (R Z7072 u80 80) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3331,(R Z7248 u94 94),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z4344 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,(R Z6546 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3577,(R (R Z7446 u80 80) u94 94),(R u4 Z339 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4666 u48 48) u112 112),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2036,(R (R Z5849 u48 48) u112 112),Z2036,Z2036⟩,⟨(R u53 Z2755 53),Z6746,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3750,Z7603,(R u4 Z554 4)⟩,⟨Z1394,(R Z4975 u15 15),Z1394,Z1394⟩,⟨Z2221,Z6118,Z2221,Z2221⟩,⟨(R u121 Z2931 121),(R Z6958 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4054 u15 15),(R (R Z7753 u64 64) u94 94),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1597,(R Z5362 u90 90),Z1597,Z1597⟩,⟨(R u78 Z2394 78),Z6350,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3095,(R Z7106 u64 64),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3177,Z7156,(R u1 Z15 1)⟩,⟨Z917,(R Z4108 u15 15),(R Z7793 u64 64),Z917⟩,⟨Z1706,(R Z5408 u90 90),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6414,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3390,(R Z7292 u64 64),(R u68 Z174 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z4485 u48 48) u112 112),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u117 Z1905 117),(R Z5727 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2700,Z6602,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z396 1),Z3620,(R (R Z7485 u64 64) u80 80),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z4695,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5954,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),Z6833,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3806,(R Z7666 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1447,(R (R (R Z5038 u15 15) u48 48) u112 112),Z1447,Z1447⟩,⟨(R (R Z2263 u42 42) u48 48),Z6190,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z2953 57),(R Z7008 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),(R Z7190 u80 80),(R u65 Z32 65)⟩,⟨Z964,Z4238,(R Z7826 u64 64),Z964⟩,⟨Z1770,(R (R Z5491 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2608,Z6462,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3471,(R Z7397 u64 64),(R u65 Z219 65)⟩,⟨Z1151,(R Z4540 u103 103),Z1151,Z1151⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨(R u53 Z2722 53),(R Z6652 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3682,(R Z7525 u94 94),Z440⟩,⟨Z1349,Z4727,Z1349,Z1349⟩,⟨(R u106 Z2174 106),Z6018,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2880 u64 64),Z6878,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z3859,Z7708,(R u78 Z685 78)⟩,⟨(R Z1498 u94 94),Z5221,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2302,Z6246,Z2302,Z2302⟩,⟨(R u57 Z3013 57),(R Z7043 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3295,(R Z7217 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4291 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1817 u103 103),Z5555,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2659,Z6518,Z2659,Z2659⟩⟩,⟨⟨(R Z302 u15 15),Z3539,(R (R Z7424 u80 80) u94 94),(R Z302 u15 15)⟩,⟨Z1177,(R (R Z4651 u48 48) u112 112),Z1177,Z1177⟩,⟨Z1982,Z5837,Z1982,Z1982⟩,⟨(R u117 Z2742 117),(R Z6710 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z529,Z3729,(R Z7566 u64 64),Z529⟩,⟨Z1379,(R Z4952 u15 15),Z1379,Z1379⟩,⟨Z2193,Z6074,Z2193,Z2193⟩,⟨Z2909,Z6915,Z2909,Z2909⟩⟩,⟨⟨Z750,Z3883,(R Z7737 u94 94),Z750⟩,⟨(R u96 Z1582 96),Z5306,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2348,(R (R Z6310 u80 80) u94 94),Z2348,Z2348⟩,⟨(R Z3074 u64 64),(R Z7077 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3351,(R Z7252 u94 94),(R u4 Z157 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4360,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,(R Z6557 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3583,(R (R Z7451 u80 80) u94 94),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),(R (R Z4670 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2052 u48 48),Z5854,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2761 53),(R Z6754 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3776,Z7621,(R u4 Z561 4)⟩,⟨Z1403,(R (R Z5004 u15 15) u103 103),Z1403,Z1403⟩,⟨Z2225,(R Z6130 u94 94),Z2225,Z2225⟩,⟨(R u121 Z2935 121),(R Z6970 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4062 u15 15),(R (R Z7758 u64 64) u94 94),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R (R Z5372 u90 90) u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2415,(R Z6362 u94 94),Z2415,Z2415⟩,⟨Z3099,Z7119,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3181 u64 64),(R Z7162 u64 64),(R u65 Z20 65)⟩,⟨Z935,(R Z4118 u15 15),Z7801,Z935⟩,⟨(R Z1736 u42 42),(R Z5412 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3417,(R (R Z7306 u64 64) u80 80),(R u1 Z182 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4493,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z1919 u103 103),(R (R (R Z5734 u48 48) u103 103) u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2705,Z6618,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z404 1),Z3637,Z7495,(R u1 Z404 1)⟩,⟨(R Z1282 u90 90),Z4704,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2121 121),(R Z5970 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),(R Z6841 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3827,(R Z7677 u64 64),(R u78 Z628 78)⟩,⟨Z1458,(R Z5042 u15 15),Z1458,Z1458⟩,⟨(R Z2267 u48 48),Z6202,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7015 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3245,(R Z7194 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z4246,(R Z7832 u64 64),Z969⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨Z2613,Z6484,Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),Z3488,(R Z7403 u80 80),(R Z250 u14 14)⟩,⟨Z1158,(R (R Z4593 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1963,(R (R Z5800 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3689,Z7537,(R (R Z466 u14 14) u42 42)⟩,⟨Z1365,(R Z4923 u15 15),Z1365,Z1365⟩,⟨(R u106 Z2178 106),(R Z6028 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2885 u64 64),(R Z6886 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3866,Z7719,(R (R u78 Z700 78) u80 80)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),(R Z5259 u103 103),(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2320,Z6262,Z2320,Z2320⟩,⟨(R u121 Z3027 121),Z7051,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u96 Z3305 96),Z7229,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z4308 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5564,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z6532 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z321,Z3546,(R (R Z7433 u64 64) u80 80),Z321⟩,⟨Z1181,(R (R Z4657 u48 48) u112 112),Z1181,Z1181⟩,⟨Z1990,(R (R Z5841 u48 48) u112 112),Z1990,Z1990⟩,⟨(R u117 Z2747 117),Z6725,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z540,Z3735,(R Z7577 u64 64),Z540⟩,⟨Z1386,(R (R (R Z4959 u15 15) u48 48) u112 112),Z1386,Z1386⟩,⟨Z2202,Z6086,Z2202,Z2202⟩,⟨(R u57 Z2917 57),(R Z6935 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z3910 u90 90),(R Z7741 u94 94),(R Z754 u80 80)⟩,⟨(R u96 Z1586 96),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6325 u80 80),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3086,Z7086,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3357,(R (R Z7256 u64 64) u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z4380 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R (R Z5688 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,(R (R Z6565 u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3589,(R (R Z7460 u64 64) u80 80),(R u4 Z353 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4676,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2072,Z5860,Z2072,Z2072⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6783 u80 80) u94 94),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3786,(R Z7631 u64 64),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),(R (R Z5009 u15 15) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2232,Z6145,Z2232,Z2232⟩,⟨(R u121 Z2939 121),(R Z6981 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4067 u15 15),(R Z7763 u94 94),(R u65 Z854 65)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5395 u90 90),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2439,Z6377,Z2439,Z2439⟩,⟨Z3103,(R Z7128 u94 94),Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u53 Z3122 53) 57),Z7139,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R (R Z4080 u15 15) u103 103),Z7776,(R Z887 u22 22)⟩,⟨Z1659,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1659,Z1659⟩,⟨(R (R Z2449 u103 103) u112 112),Z6394,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3376,(R Z7277 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1103 86),Z4400,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1879 53),Z5696,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2691,Z6577,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z373 68),Z3596,(R Z7472 u80 80),(R u68 Z373 68)⟩,⟨Z1235,Z4684,Z1235,Z1235⟩,⟨(R (R Z2081 u103 103) u112 112),Z5867,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6798,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3794,(R Z7649 u94 94),(R u68 Z592 68)⟩,⟨(R u96 Z1426 96),(R Z5026 u15 15),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R Z6996 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3207 u94 94),(R Z7172 u64 64),(R u65 Z25 65)⟩,⟨Z943,(R Z4212 u103 103),(R Z7811 u64 64),Z943⟩,⟨Z1744,(R (R Z5447 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2585,Z6442,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3425,(R Z7352 u64 64),(R u65 Z206 65)⟩,⟨Z1134,(R Z4520 u103 103),Z1134,Z1134⟩,⟨Z1941,(R Z5740 u103 103),Z1941,Z1941⟩,⟨Z2713,Z6634,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z422 65),Z3645,(R Z7511 u64 64),(R u65 Z422 65)⟩,⟨Z1310,Z4714,Z1310,Z1310⟩,⟨(R u106 Z2163 106),(R Z5989 u94 94),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2843 117),(R Z6862 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3833,(R Z7687 u64 64),(R u78 Z634 78)⟩,⟨Z1471,(R Z5049 u15 15),Z1471,Z1471⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨(R u57 Z3000 57),(R Z7030 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3258,(R (R Z7201 u64 64) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4260 u90 90),Z7843,(R u4 Z980 4)⟩,⟨Z1793,Z5508,Z1793,Z1793⟩,⟨Z2639,(R Z6494 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u86 Z264 86),Z3496,(R Z7412 u80 80),(R u86 Z264 86)⟩,⟨Z1165,Z4620,Z1165,Z1165⟩,⟨Z1971,(R (R Z5817 u48 48) u112 112),Z1971,Z1971⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3697,(R Z7551 u64 64),(R Z514 u15 15)⟩,⟨Z1372,(R (R (R Z4941 u15 15) u90 90) u103 103),Z1372,Z1372⟩,⟨(R u106 Z2184 106),Z6050,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2902,(R Z6900 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z743,Z3876,Z7727,Z743⟩,⟨Z1571,(R (R Z5292 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2334,Z6286,Z2334,Z2334⟩,⟨(R u121 Z3038 121),(R Z7069 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3323,Z7242,(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),(R Z4328 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R (R Z5570 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,(R Z6541 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R Z333 u103 103),Z3568,(R (R Z7443 u64 64) u80 80),(R Z333 u103 103)⟩,⟨(R Z1205 u22 22),(R (R Z4663 u48 48) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2003,(R (R Z5846 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u117 Z2752 117),Z6737,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z546,Z3742,(R (R Z7596 u64 64) u94 94),Z546⟩,⟨Z1391,(R Z4965 u15 15),Z1391,Z1391⟩,⟨Z2216,Z6106,Z2216,Z2216⟩,⟨(R u57 Z2927 57),(R (R Z6945 u64 64) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z3962,(R Z7749 u94 94),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1593,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1593,Z1593⟩,⟨(R u78 Z2384 78),(R Z6342 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3092,Z7098,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3148 117) 121),Z7150,(R u1 Z12 1)⟩,⟨(R u86 Z897 86),(R (R (R Z4096 u15 15) u48 48) u112 112),Z7785,(R u86 Z897 86)⟩,⟨(R u65 Z1692 65),(R Z5405 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3385,Z7287,(R u68 Z171 68)⟩,⟨(R u86 Z1115 86),Z4416,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u53 Z1887 53),(R Z5723 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2697,Z6594,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z3606,(R (R Z7478 u64 64) u80 80),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z4690,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),Z5872,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),(R Z6817 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z619,Z3800,(R Z7659 u64 64),Z619⟩,⟨(R u96 Z1438 96),(R Z5035 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7003,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R Z7187 u64 64),(R u65 Z29 65)⟩,⟨Z956,Z4230,Z7820,Z956⟩,⟨(R u106 Z1755 106),(R (R Z5481 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2602,(R Z6453 u94 94),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3441,(R Z7387 u64 64),(R u65 Z213 65)⟩,⟨Z1141,(R (R (R Z4528 u48 48) u103 103) u112 112),Z1141,Z1141⟩,⟨Z1948,(R Z5750 u103 103),Z1948,Z1948⟩,⟨Z2717,Z6646,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z430 65),Z3672,Z7520,(R u65 Z430 65)⟩,⟨Z1341,Z4724,Z1341,Z1341⟩,⟨(R u106 Z2169 106),Z6002,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2859,Z6872,Z2859,Z2859⟩⟩,⟨⟨Z641,Z3840,(R (R Z7696 u64 64) u94 94),Z641⟩,⟨(R Z1495 u94 94),(R Z5203 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2293 u112 112),(R Z6234 u80 80),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z3010 57),(R Z7036 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3263,Z7209,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4287 u48 48) u90 90) u112 112),(R Z7850 u64 64),(R u4 Z987 4)⟩,⟨(R Z1814 u103 103),(R Z5538 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2648,Z6509,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3503,(R Z7421 u80 80),Z281⟩,⟨Z1174,Z4636,Z1174,Z1174⟩,⟨Z1975,(R (R Z5821 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2739 117),(R Z6698 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z523,Z3725,(R Z7560 u64 64),Z523⟩,⟨Z1376,(R (R Z4948 u15 15) u90 90),Z1376,Z1376⟩,⟨(R u106 Z2188 106),(R Z6062 u94 94),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2906,(R Z6907 u94 94),Z2906,Z2906⟩⟩,⟨⟨Z747,Z3880,(R Z7733 u94 94),Z747⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5296 u48 48) u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2345,(R Z6302 u80 80),Z2345,Z2345⟩,⟨Z3052,(R Z7074 u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3337,(R Z7249 u94 94),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),Z4348,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1851 68),Z5583,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2673,(R Z6549 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z340 4),Z3579,(R (R Z7447 u80 80) u94 94),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4667 u48 48) u112 112),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2040,(R (R Z5850 u48 48) u112 112),Z2040,Z2040⟩,⟨(R u53 Z2756 53),(R Z6747 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3756,(R Z7617 u64 64),(R u4 Z555 4)⟩,⟨Z1396,(R Z4976 u15 15),Z1396,Z1396⟩,⟨Z2222,Z6122,Z2222,Z2222⟩,⟨(R u121 Z2932 121),Z6964,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z811,(R Z4056 u15 15),(R Z7754 u94 94),Z811⟩,⟨Z1598,(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),Z1598,Z1598⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3096,Z7112,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3178,(R Z7157 u64 64),(R u1 Z16 1)⟩,⟨Z922,(R Z4112 u15 15),(R Z7796 u64 64),Z922⟩,⟨Z1712,(R Z5409 u90 90),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z175,Z3412,(R (R Z7297 u80 80) u94 94),Z175⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4486 u48 48) u112 112),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u117 Z1907 117),(R Z5730 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2701,Z6606,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3632,(R Z7486 u80 80),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z4696,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5958,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2818 53),(R Z6838 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3808,(R Z7672 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1449,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1449,Z1449⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6193 u94 94),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2955 57),Z7009,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3237,(R Z7191 u80 80),(R u65 Z33 65)⟩,⟨Z966,Z4240,Z7827,Z966⟩,⟨Z1771,(R (R Z5492 u48 48) u112 112),Z1771,Z1771⟩,⟨Z2609,Z6466,Z2609,Z2609⟩⟩,⟨⟨Z225,Z3472,(R Z7399 u80 80),Z225⟩,⟨Z1153,(R Z4544 u103 103),Z1153,Z1153⟩,⟨Z1957,(R (R Z5797 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2723 53),Z6654,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3683,(R Z7529 u94 94),(R Z461 u14 14)⟩,⟨Z1358,Z4730,Z1358,Z1358⟩,⟨(R u106 Z2175 106),Z6020,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2881 u64 64),(R Z6880 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z3860,Z7710,(R u78 Z687 78)⟩,⟨Z1499,(R (R Z5228 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2308,Z6250,Z2308,Z2308⟩,⟨(R u57 Z3014 57),Z7046,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u96 Z3297 96),Z7221,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4292 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2660,Z6522,Z2660,Z2660⟩⟩,⟨⟨(R Z303 u15 15),Z3540,(R Z7428 u80 80),(R Z303 u15 15)⟩,⟨Z1178,(R (R Z4652 u48 48) u112 112),Z1178,Z1178⟩,⟨Z1984,(R (R Z5838 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R Z6716 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z532,Z3730,Z7567,Z532⟩,⟨Z1381,(R Z4954 u15 15),Z1381,Z1381⟩,⟨Z2194,Z6077,Z2194,Z2194⟩,⟨Z2910,(R Z6916 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z751,Z3884,(R Z7738 u94 94),Z751⟩,⟨(R u96 Z1583 96),Z5309,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2356,(R Z6314 u80 80),Z2356,Z2356⟩,⟨(R Z3075 u64 64),(R Z7080 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3352,(R Z7253 u94 94),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4364,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1859 68),(R (R Z5673 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z6558 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3585,(R (R (R Z7452 u64 64) u80 80) u94 94),(R u4 Z347 4)⟩,⟨(R u96 Z1217 96),(R (R Z4671 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2055 u48 48),Z5855,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2780 117),(R Z6763 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3778,(R Z7622 u64 64),(R u4 Z563 4)⟩,⟨Z1404,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z1404,Z1404⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨(R u121 Z2936 121),Z6976,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4064 u15 15),(R Z7760 u94 94),(R u65 Z845 65)⟩,⟨(R u96 Z1639 96),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2418,Z6366,Z2418,Z2418⟩,⟨Z3100,Z7122,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3182 u64 64),Z7167,(R u65 Z21 65)⟩,⟨Z938,(R Z4120 u15 15),(R Z7802 u64 64),Z938⟩,⟨(R Z1738 u42 42),(R Z5414 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,Z6430,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z186 1),Z3418,Z7318,(R u1 Z186 1)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4494,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1924,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1924,Z1924⟩,⟨Z2706,Z6622,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z405 1),Z3639,(R Z7500 u64 64),(R u1 Z405 1)⟩,⟨Z1299,Z4705,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),(R Z6842 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3828,(R Z7681 u64 64),(R u78 Z629 78)⟩,⟨Z1461,(R Z5044 u15 15),Z1461,Z1461⟩,⟨(R (R Z2268 u42 42) u48 48),Z6206,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3246,(R Z7196 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4248,(R Z7836 u64 64),Z970⟩,⟨Z1788,Z5500,Z1788,Z1788⟩,⟨Z2623,Z6486,Z2623,Z2623⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3489,(R Z7405 u80 80),(R (R Z253 u14 14) u22 22)⟩,⟨Z1160,(R (R Z4594 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1965,(R (R Z5801 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2728 53),(R Z6669 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3690,Z7540,(R u106 Z470 106)⟩,⟨Z1367,(R (R Z4926 u15 15) u103 103),Z1367,Z1367⟩,⟨(R u106 Z2180 106),Z6030,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2890,Z6892,Z2890,Z2890⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z3868,Z7721,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1553,(R (R (R Z5261 u48 48) u103 103) u112 112),Z1553,Z1553⟩,⟨Z2321,Z6266,Z2321,Z2321⟩,⟨(R u121 Z3028 121),(R Z7052 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u96 Z3308 96),Z7236,(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4310 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R Z5566 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6533 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z328,Z3547,(R (R Z7434 u80 80) u94 94),Z328⟩,⟨Z1182,(R (R Z4658 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1995,(R (R Z5842 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R Z6730 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z541,Z3737,(R Z7578 u94 94),Z541⟩,⟨Z1387,(R Z4960 u15 15),Z1387,Z1387⟩,⟨Z2207,Z6094,Z2207,Z2207⟩,⟨(R u57 Z2918 57),(R (R Z6936 u80 80) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z755 u80 80),Z3914,(R Z7742 u94 94),(R Z755 u80 80)⟩,⟨(R u96 Z1587 96),(R Z5322 u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u106 Z2379 106),(R Z6326 u80 80),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3087,Z7087,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3359,Z7259,(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4393 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),(R (R Z5689 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2683,(R (R Z6566 u64 64) u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3591,(R Z7461 u80 80),(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4678,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5861,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u117 Z2784 117),(R Z6785 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3787,(R Z7632 u64 64),(R u68 Z580 68)⟩,⟨Z1418,(R (R Z5010 u15 15) u103 103),Z1418,Z1418⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z859,(R Z4068 u15 15),(R (R Z7765 u64 64) u94 94),Z859⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2440,Z6378,Z2440,Z2440⟩,⟨Z3104,(R Z7131 u94 94),Z3104,Z3104⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39983 ok39983)
