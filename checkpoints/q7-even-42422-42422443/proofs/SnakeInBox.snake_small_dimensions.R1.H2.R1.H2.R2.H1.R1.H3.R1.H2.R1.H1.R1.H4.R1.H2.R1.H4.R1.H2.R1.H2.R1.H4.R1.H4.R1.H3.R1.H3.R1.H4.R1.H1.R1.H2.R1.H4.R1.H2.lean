import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s27509 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440955) (lf 90119) (lf 90119)) (node (lf 12148056227) (lf 139654620758136) (lf 12148056227) (lf 12148056227)) (lf 945866985711370435) (lf 1144036915530088606)) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 7010429358823966933006) (lf 34637904994319) (lf 34637904994319)) (lf 59929625468941) (lf 2089199)) (node (node (lf 10182981059645284720644) (lf 1135033558995271782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1107989974287270038) (lf 6936723451720333836310) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14698602707) (lf 2023655)) (node (node (lf 14832378005) (lf 9371810779537410097204) (lf 14832378005) (lf 14832378005)) (node (lf 12953559213) (lf 7969849227131725791292) (lf 12953559213) (lf 12953559213)) (lf 66526426882133) (lf 3293449))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 846766896543399972) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 108203214782563297027211302)) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 8191075022739054264334) (lf 1466419) (lf 1466419)) (lf 44535523139655) (lf 1007735)) (node (node (lf 118208171548823) (lf 126454441230366) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 8117423158830949711894) (lf 12953526425) (lf 12953526425)) (lf 119311307530389) (lf 1121530463204868280)) (node (node (lf 10551960982613844549654) (lf 117660227125306) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 69823216705583) (lf 8191246185913173721150) (lf 69823216705583) (lf 69823216705583)) (lf 12765696389844770185298) (lf 3277077))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 999902478013808700) (lf 15637749925) (lf 15637749925)) (lf 7047028807) (lf 136904835915945)) (node (node (lf 2214731789) (lf 12080701492) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 8117423154432903200782) (lf 31339638464533) (lf 31339638464533)) (lf 131406606491847) (lf 1728691)) (node (node (lf 10805780631) (lf 119858310889516) (lf 10805780631) (lf 10805780631)) (node (lf 11585104750433446281258) (lf 8191183119025716002848) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 9003002018649834291348) (lf 139105000128732)) (node (node (lf 122608365592727) (lf 138551351017536) (lf 122608365592727) (lf 122608365592727)) (lf 4362592313) (lf 139103053766869) (lf 3293473))) (node (node (node (lf 1253509) (lf 3178857) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 5903624713299868942348) (lf 26941055082509) (lf 26941055082509)) (lf 13758980291) (lf 2056431)) (node (node (lf 7674638256168252850316) (lf 14228185172) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 7010609506107596963860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1513254010118275088) (lf 2007221)) (node (node (lf 1532043) (lf 13690830894) (lf 1532043) (lf 1532043)) (node (lf 68723839311917) (lf 6936804524210208047140) (lf 68723839311917) (lf 68723839311917)) (lf 135804653084887) (lf 8523817025)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 106115557105825) (lf 69825364451359) (lf 3457327)))) (node (node (node (node (lf 286731) (lf 3195197) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 972854491970469900) (lf 12148121765) (lf 12148121765)) (lf 11953832472922519257092) (lf 811075)) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 6493929531958414721038) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 121510062301387) (lf 17114718415)) (node (node (lf 14295441557) (lf 10603577374) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023605) (lf 6936804516513626652694) (lf 66524816023605) (lf 66524816023605)) (lf 8043744303020015894674) (lf 8121032761)) (node (node (lf 990895282853150860) (lf 119858847760436) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100905971885) (lf 8117450201319434911804) (lf 139100905971885) (lf 139100905971885)) (lf 12691900403601361141784) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 846773493613166640) (lf 7046766631) (lf 7046766631)) (lf 98531217821735768159698950) (lf 1108016365787996358)) (node (node (lf 113810124972175) (lf 3309953) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482931) (lf 7969786151448175050766) (lf 1482931) (lf 1482931)) (lf 52232104501263) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 1135001672419229740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703145) (lf 8191291199919214952470) (lf 106115288703145) (lf 106115288703145)) (lf 121510599237781) (lf 1007675)) (node (node (lf 10805829775) (lf 138550948364346) (lf 10805829775) (lf 10805829775)) (node (lf 140200686117051) (lf 8191345268403510935620) (lf 140200686117051) (lf 140200686117051)) (lf 14967087323) (lf 3211543))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1130512370872401982) (lf 1400875) (lf 1400875)) (lf 5973352521) (lf 16712016041)) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 8191246159524894654478) (lf 103915996995749) (lf 103915996995749)) (lf 8781650092566125297862) (lf 8121131061)) (node (node (lf 12416393365) (lf 12080021550) (lf 12416393365) (lf 12416393365)) (node (lf 12819325107) (lf 8191201133424225517600) (lf 12819325107) (lf 12819325107)) (lf 65426915254343) (lf 1139548161054572732)) (node (node (lf 10625612834976808763408) (lf 136353133035596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 4362575929) (lf 16980353243) (lf 3227941))) (node (node (node (lf 756688309946728580) (lf 3359083) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90673421238059478307651596) (lf 6051252709085342334988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14698537163) (lf 1663147)) (node (node (lf 1220755) (lf 15436144742) (lf 1220755) (lf 1220755)) (node (lf 12819308695) (lf 8191291198819703324692) (lf 12819308695) (lf 12819308695)) (lf 14027432081) (lf 8121147479)) (node (node (lf 981886983952547978) (lf 14630469678) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 106115557187757) (lf 8191201142220318539824) (lf 106115557187757) (lf 106115557187757)) (lf 135804250415255) (lf 3195139)) (node (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (lf 869299194305118368) (lf 69825364353055) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1130507969604599822) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13758931139) (lf 15637979301)) (node (node (lf 13758472331) (lf 3416479) (lf 13758472331) (lf 13758472331)) (node (lf 91880723694654925561987088) (lf 8117243010447808053262) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 121510062301381) (lf 15973810384)) (node (node (lf 1237015) (lf 9297996769550045495326) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 7010609507207108591638) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 48933972254741) (lf 136905775456473)) (node (node (lf 52229017165847) (lf 139650057355316) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564735) (lf 7969930291925018607676) (lf 1564735) (lf 1564735)) (lf 136903762026649) (lf 3162383))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 855787289937690684) (lf 7046832169) (lf 7046832169)) (lf 963883583311200390) (lf 1621353597059530792)) (node (node (lf 927820697673220230) (lf 10604306462) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 8191183109130111352846) (lf 1532083) (lf 1532083)) (lf 114912858300615) (lf 2023669)) (node (node (lf 3825410071) (lf 102266124582956) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280857) (lf 7010510433512864399392) (lf 136901614280857) (lf 136901614280857)) (lf 134705007206597) (lf 2056379)) (node (node (lf 122606352326807) (lf 8486430120989594075200) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 8191345275000580702288) (lf 17114325179) (lf 17114325179)) (lf 1810525) (lf 3326231))) (node (node (node (lf 598033) (lf 3539291) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 1130524465500487742) (lf 11611234467) (lf 11611234467)) (lf 5302231115) (lf 892971)) (node (node (lf 11879456911) (lf 1135012668274344000) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 8191345238716696985614) (lf 134702591025317) (lf 134702591025317)) (lf 8781650092566125265038) (lf 16980582645)) (node (node (lf 14564139161) (lf 1144016568389681198) (lf 14564139161) (lf 14564139161)) (node (lf 35738222026805) (lf 7969849211738563002400) (lf 35738222026805) (lf 35738222026805)) (lf 52232641372183) (lf 140203773386943)) (node (node (lf 10625612834976808763408) (lf 117661569302606) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 35737953509409) (lf 16980353229) (lf 3162407))) (node (node (node (lf 1155211) (lf 3539307) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8191075021639542636556) (lf 95119232770189) (lf 95119232770189)) (lf 8043708269824413548682) (lf 7315497005)) (node (node (lf 12013723795) (lf 16912449541) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 6789122477532624715798) (lf 12819259559) (lf 12819259559)) (lf 6107603027) (lf 17114800375)) (node (node (lf 1810593) (lf 1135033558256893998) (lf 1810593) (lf 1810593)) (node (lf 12685107381) (lf 7969840217733447778360) (lf 12685107381) (lf 12685107381)) (lf 135804116066455) (lf 3416479)) (node (node (lf 29140078370853) (lf 136354072559706) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 140202699612367) (lf 3178809)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1130506870629826582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1630279) (lf 16376168612)) (node (node (lf 13758734477) (lf 3539325) (lf 13758734477) (lf 13758734477)) (node (lf 11879686289) (lf 6936696425724523053070) (lf 11879686289) (lf 11879686289)) (lf 936861435992506508) (lf 15570960560)) (node (node (lf 84023517438318590189256710) (lf 113260301500446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 7969840199041750106134) (lf 12416622761) (lf 12416622761)) (lf 102762974708232082422267924) (lf 1121531563521933496)) (node (node (lf 34636696838159) (lf 9371810782835944980538) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356146207) (lf 8191327249606954909756) (lf 35738356146207) (lf 35738356146207)) (lf 136354006220952) (lf 3293455))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 936852083230507068) (lf 12416524455) (lf 12416524455)) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 1140973581) (lf 1135001673158066220) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 8191201123528620867598) (lf 12550824083) (lf 12550824083)) (lf 114912858267791) (lf 2056439)) (node (node (lf 5972893717) (lf 112161729380396) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 6936804522011184791584) (lf 1531963) (lf 1531963)) (lf 8117540287063797563540) (lf 8389500989)) (node (node (lf 12819095695) (lf 117660629778496) (lf 12819095695) (lf 12819095695)) (lf 1581121) (lf 68725718556749) (lf 3178785))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 5903597691702104670220) (lf 12550758539) (lf 12550758539)) (lf 5302214667) (lf 811083)) (node (node (lf 14026940557) (lf 981897977524863054) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 8191029990041315360788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1513254010252525640) (lf 2072821)) (node (node (lf 1532063) (lf 1035933474257109038) (lf 1532063) (lf 1532063)) (node (lf 68723570860085) (lf 8191246169420499304480) (lf 68723570860085) (lf 68723570860085)) (lf 122610110882003) (lf 1148555359906676926)) (node (node (lf 12953329817) (lf 139651802185806) (lf 12953329817) (lf 12953329817)) (lf 106115691421873) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 846773498580123788) (lf 8117423153333391573004) (lf 846773498580123788) (lf 846773498580123788)) (lf 51132727140421) (lf 8523735119)) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 8191075027137100775446) (lf 16577454231) (lf 16577454231)) (lf 14430150867) (lf 17114783975)) (node (node (lf 1548429) (lf 7600923348458071916596) (lf 1548429) (lf 1548429)) (node (lf 16980091067) (lf 8191210153817619808312) (lf 16980091067) (lf 16980091067)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 10773132750418941878276) (lf 136354877866086) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 14161584323) (lf 140202699579551) (lf 3309881))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 7969660050658608447502) (lf 34637770711055) (lf 34637770711055)) (lf 100344827939109294114947140) (lf 1958095)) (node (node (lf 12147925139) (lf 1144040758250029158) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675349635222) (lf 6936768487716607623190) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14430134467) (lf 2023639)) (node (node (lf 12684796045) (lf 112162266251316) (lf 12684796045) (lf 12684796045)) (node (lf 139101174472877) (lf 8117423179721670639676) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882121) (lf 3326217))) (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1130507971080994852) (lf 2751782949) (lf 2751782949)) (lf 98531217785703672605851654) (lf 131407277777095)) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 7010501416418004992014) (lf 3959857203) (lf 3959857203)) (lf 52232238784583) (lf 974947)) (node (node (lf 14429659287) (lf 136350046027806) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 8191210135125922136086) (lf 16711688377) (lf 16711688377)) (lf 121510330785989) (lf 1024123)) (node (node (lf 10551960982613844549646) (lf 119859250413626) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 69823216705567) (lf 8191291221909447508030) (lf 69823216705567) (lf 69823216705567)) (lf 12765696389844770185290) (lf 3293461))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 1130525564877914172) (lf 12416589993) (lf 12416589993)) (lf 5436416069) (lf 2040041)) (node (node (lf 3288473613) (lf 1135006071204577332) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 8191210130727875624974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122609439662223) (lf 1126035163149123762)) (node (node (lf 12416393367) (lf 136350985551916) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 7010609512704666730528) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1761367) (lf 139105000128700)) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356162593) (lf 14832853205) (lf 3326241))) (node (node (node (lf 1253521) (lf 3211625) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 7674512144379207122956) (lf 33538393350157) (lf 33538393350157)) (lf 14698520779) (lf 1958091)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 12819308723) (lf 8117414150532183326740) (lf 12819308723) (lf 12819308723)) (lf 14027448525) (lf 16443416757)) (node (node (lf 1794187) (lf 13825065006) (lf 1794187) (lf 1794187)) (node (lf 68723570810925) (lf 8117423166527531106340) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 8389599297)) (node (node (lf 11208532131) (lf 138552693194836) (lf 11208532131) (lf 11208532131)) (lf 106115288670369) (lf 69825364418639) (lf 3506479)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 1130491476929937422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11953868501719538221060) (lf 811043)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 6789077437138304417806) (lf 1450033) (lf 1450033)) (lf 114912724082829) (lf 16040927441)) (node (node (lf 117110136316053) (lf 1134993975837835294) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279119913) (lf 7010591492808599076886) (lf 66524279119913) (lf 66524279119913)) (lf 1744981) (lf 8120901689)) (node (node (lf 1302559) (lf 9298140896832749518900) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 8191237177614407335996) (lf 16980091061) (lf 16980091061)) (lf 136903762043093) (lf 3260685))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 846777891659677752) (lf 3288670245) (lf 3288670245)) (lf 118211393151171) (lf 1108016365787996326)) (node (node (lf 113810124955787) (lf 927828393717252126) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 8191147080333092323342) (lf 12550840499) (lf 12550840499)) (lf 100949364644900102929465358) (lf 811059)) (node (node (lf 1253401) (lf 7084360466799689891884) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8191345243114743496726) (lf 106115288703129) (lf 106115288703129)) (lf 134704738771141) (lf 2072827)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 8191327255104513048646) (lf 12953575583) (lf 12953575583)) (lf 14967070931) (lf 3227927))) (node (node (node (lf 598021) (lf 3440987) (lf 598021) (lf 598021)) (node (lf 3154485291) (lf 1130517868430622782) (lf 3154485291) (lf 3154485291)) (lf 7047094345) (lf 909421)) (node (node (lf 5436219409) (lf 12885991488) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 8191291195521168441358) (lf 99517816152213) (lf 99517816152213)) (lf 8191291231262545068174) (lf 8389566549)) (node (node (lf 14563877013) (lf 864793387331960878) (lf 14563877013) (lf 14563877013)) (node (lf 12819325099) (lf 7231979448788838760480) (lf 12819325099) (lf 12819325099)) (lf 48934106488855) (lf 2089087)) (node (node (lf 1297054836638023696) (lf 138552156323916) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 35738221944865) (lf 139103053717709) (lf 3260709))) (node (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 6493974566855176880140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 13893197963) (lf 137454927036586)) (node (node (lf 12013707411) (lf 16643981317) (lf 12013707411) (lf 12013707411)) (node (lf 16577454265) (lf 8191345242015231868948) (lf 16577454265) (lf 16577454265)) (lf 114912791199888) (lf 8523800679)) (node (node (lf 1319061) (lf 16643981358) (lf 1319061) (lf 1319061)) (node (lf 12953559227) (lf 8117423173124600873008) (lf 12953559227) (lf 12953559227)) (lf 122609976631447) (lf 3227907)) (node (node (lf 12013887651) (lf 138552827412566) (lf 12013887651) (lf 12013887651)) (lf 869299194305052832) (lf 122610245099727) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 972855591482097678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14295802051) (lf 16443285669)) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 8191029986742780477454) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 114912724033677) (lf 15973810352)) (node (node (lf 47830836387863) (lf 7822284265248361283614) (lf 47830836387863) (lf 47830836387863)) (node (lf 11511308769138242289688) (lf 7231970436092025864214) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 51132995510293) (lf 136905641238745)) (node (node (lf 34636831121423) (lf 7822284280641524072506) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244527) (lf 8117504244514963456060) (lf 35738356244527) (lf 35738356244527)) (lf 136354006221012) (lf 3211535))) (node (node (node (lf 1155205) (lf 3375445) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 882808887701962812) (lf 7046897705) (lf 7046897705)) (lf 1035941177349128326) (lf 13282196222757367775272)) (node (node (lf 927828394321764486) (lf 837764097751072812) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466531) (lf 7010609502809062080526) (lf 1466531) (lf 1466531)) (lf 122609573945547) (lf 2056437)) (node (node (lf 5972893719) (lf 7822284272944942678060) (lf 5972893719) (lf 5972893719)) (node (lf 136902151184553) (lf 7969741125347505913888) (lf 136902151184553) (lf 136902151184553)) (lf 121510330671253) (lf 2072701)) (node (node (lf 10671546511) (lf 9150512907644345892928) (lf 10671546511) (lf 10671546511)) (node (lf 140200551866527) (lf 8191345279398627213400) (lf 140200551866527) (lf 140200551866527)) (lf 51133398294605) (lf 3408159))) (node (node (node (lf 335897) (lf 3195229) (lf 335897) (lf 335897)) (node (lf 12550774955) (lf 990910671921840216) (lf 12550774955) (lf 12550774955)) (lf 6107537483) (lf 909411)) (node (node (lf 14026940559) (lf 1144019867529101376) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 5903633724897170210836) (lf 134702591025301) (lf 134702591025301)) (lf 8781650092016033906830) (lf 2040053)) (node (node (lf 7969822190145161576596) (lf 927847081589604398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738222026797) (lf 8117423164328507850784) (lf 35738222026797) (lf 35738222026797)) (lf 103367511432038939215151174) (lf 1148555360443678942)) (node (node (lf 1297071879269580816) (lf 119860592590926) (lf 1297071879269580816) (lf 1297071879269580816)) (lf 4362543153) (lf 1135028616763703500) (lf 3211559))) (node (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 8191147079233580695564) (lf 103915460059277) (lf 103915460059277)) (lf 1679437) (lf 8523735143)) (node (node (lf 14161207443) (lf 16912523388) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 6936696430122569564182) (lf 12819259543) (lf 12819259543)) (lf 5704933395) (lf 16712130791)) (node (node (lf 1220749) (lf 1135043453861691438) (lf 1220749) (lf 1220749)) (node (lf 139100906021045) (lf 8117414170323392626744) (lf 139100906021045) (lf 139100906021045)) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 138553095848026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 140202699612319) (lf 3211577)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 1130507970141470742) (lf 15503532199) (lf 15503532199)) (lf 56630151028807) (lf 1892455)) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460905) (lf 7010483402019495477262) (lf 12953460905) (lf 12953460905)) (lf 990906280989769868) (lf 958563)) (node (node (lf 10256777027746147745798) (lf 116558836432926) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 8117414151631694954518) (lf 12416622745) (lf 12416622745)) (lf 102762974726246480931749908) (lf 1121531563521802424)) (node (node (lf 52228882882575) (lf 112162668904506) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823350956079) (lf 8560262131081817030716) (lf 69823350956079) (lf 69823350956079)) (lf 136354006204568) (lf 3178773))) (node (node (node (lf 122887) (lf 3424599) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 972880880249536572) (lf 15637749927) (lf 15637749927)) (lf 4899528773) (lf 15638257833)) (node (node (lf 2214731791) (lf 1105966) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 7305766415188206534670) (lf 1482805) (lf 1482805)) (lf 131406606508239) (lf 2023635)) (node (node (lf 3825475609) (lf 113261241024556) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 7010591498306157215776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003002018649834406036) (lf 8389369917)) (node (node (lf 14966579343) (lf 119859653066816) (lf 14966579343) (lf 14966579343)) (lf 4362592317) (lf 1567303803656110156) (lf 3211553))) (node (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 837764100167843978) (lf 6493893502061884063756) (lf 837764100167843978) (lf 837764100167843978)) (lf 6107521091) (lf 811051)) (node (node (lf 11879587985) (lf 13825531982) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 7010483405318030360596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12396576851988690042896) (lf 16980549845)) (node (node (lf 1794207) (lf 1116998268757737518) (lf 1794207) (lf 1794207)) (node (lf 68723570860077) (lf 8191291205416773091360) (lf 68723570860077) (lf 68723570860077)) (lf 119311441748167) (lf 9408965512754617893054)) (node (node (lf 12953329809) (lf 117661971955796) (lf 12953329809) (lf 12953329809)) (lf 106115691389105) (lf 52232909938719) (lf 3326247))) (node (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 8191345237617185357836) (lf 846771849111306380) (lf 846771849111306380)) (lf 44535388872717) (lf 8523735087)) (node (node (lf 10182836929063844724740) (lf 17046741118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577257623) (lf 6936714444521079078934) (lf 16577257623) (lf 16577257623)) (lf 14698586323) (lf 17114783959)) (node (node (lf 1810573) (lf 8043645206227906461748) (lf 1810573) (lf 1810573)) (node (lf 106115557138605) (lf 8191345261806441168952) (lf 106115557138605) (lf 106115557138605)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 99517145063587) (lf 138553901154406) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 140202699514015) (lf 3326265))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 11611218085) (lf 138001326563388) (lf 11611218085) (lf 11611218085)) (lf 46734412161093) (lf 1144036915261587614)) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 8191020979543525720078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 100344827939107644646129676) (lf 17114718439)) (node (node (lf 14295408787) (lf 1144052852877934716) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287171734) (lf 7010555464011580047382) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14430134419) (lf 2039929)) (node (node (lf 14832279693) (lf 116560312827956) (lf 14832279693) (lf 14832279693)) (node (lf 16980123837) (lf 8191210156016643063868) (lf 16980123837) (lf 16980123837)) (lf 12691760790363645214744) (lf 3178765))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 846767996055027750) (lf 3288670247) (lf 3288670247)) (lf 98531217821732469624815622) (lf 135805324288199)) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959840803) (lf 7969732108252646506510) (lf 3959840803) (lf 3959840803)) (lf 44535523106831) (lf 974931)) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 8191246163922941165590) (lf 16711622825) (lf 16711622825)) (lf 117112149942421) (lf 1040507)) (node (node (lf 10551960982613777367054) (lf 9298140900131284402234) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216607263) (lf 8191327250706466537534) (lf 69823216607263) (lf 69823216607263)) (lf 12765696388745191374922) (lf 3326229))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1044938474623098940) (lf 15637815465) (lf 15637815465)) (lf 5973286981) (lf 1908905)) (node (node (lf 5435957261) (lf 864793392096739386) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 7969876223440722624526) (lf 101716973740197) (lf 101716973740197)) (lf 131405532684431) (lf 8389599349)) (node (node (lf 14563877015) (lf 138550008840236) (lf 14563877015) (lf 14563877015)) (node (lf 12819341499) (lf 7969840204539308245024) (lf 12819341499) (lf 12819341499)) (lf 52232775721031) (lf 1139548161054572732)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (lf 4362592289) (lf 139103053766861) (lf 3178789))) (node (node (node (lf 1384593) (lf 3309929) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 6936651388628737638412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758980235) (lf 1958059)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 8191201126827155750932) (lf 12416606359) (lf 12416606359)) (lf 114912858316945) (lf 8523817079)) (node (node (lf 1794235) (lf 14227767342) (lf 1794235) (lf 1794235)) (node (lf 11658900736126696718380) (lf 8117414160427787976742) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 135804250415303) (lf 211114689232960)) (node (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 7121298999747529801888) (lf 52232641437727) (lf 3522863)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 846754801915494414) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 16443580613)) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622125) (lf 6936651389728249266190) (lf 35737416622125) (lf 35737416622125)) (lf 121509793849541) (lf 16040730801)) (node (node (lf 14295670933) (lf 98966650126366) (lf 14295670933) (lf 14295670933)) (node (lf 66524279119897) (lf 7674674279463350894614) (lf 66524279119897) (lf 66524279119897)) (lf 51133264076869) (lf 66527500640313)) (node (node (lf 18144022421519) (lf 136351522422836) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 8117459208518689669180) (lf 16980091053) (lf 16980091053)) (lf 119311441764505) (lf 3293453))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 1130506872911527992) (lf 3825541157) (lf 3825541157)) (lf 127007486173379) (lf 1108016365720617126)) (node (node (lf 711647915559436422) (lf 963857190736281630) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170915) (lf 7010591488410552565774) (lf 12148170915) (lf 12148170915)) (lf 100949364644900102929432590) (lf 679987)) (node (node (lf 1677910037) (lf 8043591158634331406380) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184565) (lf 7010501426313609642016) (lf 136902151184565) (lf 136902151184565)) (lf 119311307415701) (lf 2089211)) (node (node (lf 14966595743) (lf 112163071557696) (lf 14966595743) (lf 14966595743)) (node (lf 17114341567) (lf 8191345269503022563398) (lf 17114341567) (lf 17114341567)) (lf 14967070923) (lf 3277079))) (node (node (node (lf 204817) (lf 3473755) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 972881979761164350) (lf 3959791659) (lf 3959791659)) (lf 7047159881) (lf 893027)) (node (node (lf 9731956877) (lf 12886007872) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 8117540248023215046670) (lf 103916265447589) (lf 103916265447589)) (lf 8781587041621250719886) (lf 8389566517)) (node (node (lf 12416458905) (lf 12482723886) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 7305766425083811184672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 65426915254295) (lf 8523604031)) (node (node (lf 1297071879269629976) (lf 139651667968076) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 4362575921) (lf 14832804045) (lf 3309861))) (node (node (node (lf 1006739467) (lf 3457387) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 6789122472035066576908) (lf 97318390292645) (lf 97318390292645)) (lf 14698504387) (lf 8389501005)) (node (node (lf 14161191059) (lf 16644087928) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 6051252714582900473878) (lf 12416508055) (lf 12416508055)) (lf 1728595) (lf 8523800663)) (node (node (lf 1319053) (lf 16912449582) (lf 1319053) (lf 1319053)) (node (lf 139101174472891) (lf 8191345257408394657840) (lf 139101174472891) (lf 139101174472891)) (lf 118211661586583) (lf 3260675)) (node (node (lf 801734203301724323) (lf 139652339056726) (lf 801734203301724323) (lf 801734203301724323)) (lf 869299194036617376) (lf 140202699612375) (lf 3424565)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 846758100450377748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14295867589) (lf 16376463556)) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 6493974567954688507918) (lf 11879686313) (lf 11879686313)) (lf 121509793800333) (lf 130857454665904)) (node (node (lf 47830836371475) (lf 105563719991326) (lf 47830836371475) (lf 47830836371475)) (node (lf 94300641436780481642561560) (lf 7305757412386998288406) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 102762974726248130400632900) (lf 136904835801273)) (node (node (lf 52229017165839) (lf 105565599039546) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356244511) (lf 8191291220809935880252) (lf 35738356244511) (lf 35738356244511)) (lf 119311374647448) (lf 3244303))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 891816086956720188) (lf 11342766245) (lf 11342766245)) (lf 1035945575395639430) (lf 1621361843598065704)) (node (node (lf 927828394254614662) (lf 864785695515344940) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466515) (lf 7969840194643703595022) (lf 1466515) (lf 1466515)) (lf 122609573945543) (lf 2007251)) (node (node (lf 2214797333) (lf 8043645201829859950636) (lf 2214797333) (lf 2214797333)) (node (lf 136902151184537) (lf 7010555469509138186272) (lf 136902151184537) (lf 136902151184537)) (lf 134704470204565) (lf 8389566525)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 17114325151) (lf 68725718605909) (lf 3490079))) (node (node (node (lf 598041) (lf 3244381) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 999917871176597592) (lf 11611234443) (lf 11611234443)) (lf 5302214723) (lf 909387)) (node (node (lf 10805715085) (lf 13691314252) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 6936651393026784149524) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 16712114389)) (node (node (lf 1302675) (lf 963875879145439278) (lf 1302675) (lf 1302675)) (node (lf 68723839311931) (lf 8191210140623480274976) (lf 68723839311931) (lf 68723839311931)) (lf 103367511432038939215151126) (lf 1148555360443678910)) (node (node (lf 12953329823) (lf 136353267253326) (lf 12953329823) (lf 12953329823)) (lf 4362543137) (lf 1826911) (lf 3227943))) (node (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 7010609501709550452748) (lf 103915728511141) (lf 103915728511141)) (lf 51132458688581) (lf 7449927759)) (node (node (lf 1466515) (lf 16912449543) (lf 1466515) (lf 1466515)) (node (lf 12013854871) (lf 7010483406417541988374) (lf 12013854871) (lf 12013854871)) (lf 6107619411) (lf 16712130775)) (node (node (lf 1548437) (lf 102266661453876) (lf 1548437) (lf 1548437)) (node (lf 12685107373) (lf 8191201146618365050936) (lf 12685107373) (lf 12685107373)) (lf 8191327264458147414166) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 139652607492186) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13356277955) (lf 140202699579599) (lf 3227961)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 846764697520144416) (lf 15503515811) (lf 15503515811)) (lf 56630687899719) (lf 57731273252903)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 12953460881) (lf 7969714093854136991758) (lf 12953460881) (lf 12953460881)) (lf 990904631520952460) (lf 958547)) (node (node (lf 10256777031044749778950) (lf 117658348077086) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711622837) (lf 8191201127926667378710) (lf 16711622837) (lf 16711622837)) (lf 121510599237843) (lf 9187586568371679461560)) (node (node (lf 52231030431767) (lf 113262180548666) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823350956063) (lf 8191345264005464424508) (lf 69823350956063) (lf 69823350956063)) (lf 1794139) (lf 3195157))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 1130522266342981692) (lf 11879653541) (lf 11879653541)) (lf 5436416071) (lf 16712016103)) (node (node (lf 3288473615) (lf 837768495797583924) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 7674701296663068655630) (lf 33538930286629) (lf 33538930286629)) (lf 122609573945487) (lf 2023603)) (node (node (lf 5972959257) (lf 116559775957036) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751533025091634) (lf 7674674284960909033504) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9002984002601856041108) (lf 114852565098911132447113276)) (node (node (lf 14966841503) (lf 126456722931776) (lf 14966841503) (lf 14966841503)) (lf 35738356228145) (lf 1567320846287667276) (lf 3244321))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 7969633027961332547596) (lf 1417261) (lf 1417261)) (lf 6107521035) (lf 614443)) (node (node (lf 14027071633) (lf 1144027564110495822) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 7674566191972782178324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1513254010252525584) (lf 16980549813)) (node (node (lf 1532051) (lf 1135012667535654958) (lf 1532051) (lf 1532051)) (node (lf 35738221977645) (lf 8560262115688654241824) (lf 35738221977645) (lf 35738221977645)) (lf 119311441748119) (lf 8523849849)) (node (node (lf 864779649745617040) (lf 119860995244116) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115691323553) (lf 69825364451407) (lf 3457325))) (node (node (node (lf 1400971) (lf 3473779) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 5534689832924518449166) (lf 846773498580074636) (lf 846773498580074636)) (lf 51132727140365) (lf 7449731119)) (node (node (lf 10182981044251920580612) (lf 17046683655) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855785096216887446) (lf 7010501420816051503126) (lf 855785096216887446) (lf 855785096216887446)) (lf 14295916739) (lf 2089207)) (node (node (lf 1810621) (lf 105565196386356) (lf 1810621) (lf 1810621)) (node (lf 12953559221) (lf 7305766440476973973564) (lf 12953559221) (lf 12953559221)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 99517413499043) (lf 139653412798566) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 1144036915530088654) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 12148088997) (lf 846753702403866636) (lf 12148088997) (lf 12148088997)) (lf 97926090784102505085681668) (lf 843875)) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 5903633721598635327502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 114912724082885) (lf 16040911055)) (node (node (lf 12147957909) (lf 94568603549726) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 8191147084731138834454) (lf 1515577) (lf 1515577)) (lf 14698569923) (lf 8121032793)) (node (node (lf 14832607373) (lf 117659824472116) (lf 14832607373) (lf 14832607373)) (node (lf 12685058221) (lf 7969876248729490063420) (lf 12685058221) (lf 12685058221)) (lf 12691900403601495359512) (lf 3195149))) (node (node (node (lf 1597603) (lf 3490127) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 1130506871703568422) (lf 3825541159) (lf 3825541159)) (lf 98531217821735768226848774) (lf 128108608413863)) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 7010555459613533536270) (lf 3959840787) (lf 3959840787)) (lf 52232238784527) (lf 974899)) (node (node (lf 14429708439) (lf 139648580960286) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 8117504223624242528278) (lf 16711622809) (lf 16711622809)) (lf 121510599237829) (lf 1007707)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (node (lf 12953575611) (lf 8191345265104976052286) (lf 12953575611) (lf 12953575611)) (lf 12765696389844703002698) (lf 3162391))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 1130531062436134972) (lf 15637881001) (lf 15637881001)) (lf 7047028805) (lf 16712016041)) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 7969885230639977381902) (lf 101716973740181) (lf 101716973740181)) (lf 131406606491791) (lf 8121131093)) (node (node (lf 10805780629) (lf 139649520484396) (lf 10805780629) (lf 10805780629)) (node (lf 12685107371) (lf 8117414157129253093408) (lf 12685107371) (lf 12685107371)) (lf 52232775720983) (lf 139104999932092)) (node (node (lf 35736342749201) (lf 119860458373196) (lf 35736342749201) (lf 35736342749201)) (lf 35738222010417) (lf 14832853197) (lf 3195173))) (node (node (node (lf 1384601) (lf 3342697) (lf 1384601) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 8191029985643268849676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 13893198019) (lf 2056363)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 8191246162823429537812) (lf 12819308711) (lf 12819308711)) (lf 14027448465) (lf 8121147495)) (node (node (lf 14698143883) (lf 14362001454) (lf 14698143883) (lf 14698143883)) (node (lf 106115557187765) (lf 7010609521500759752752) (lf 106115557187765) (lf 106115557187765)) (lf 119311441649815) (lf 3162371)) (node (node (lf 12013838499) (lf 119861129461846) (lf 12013838499) (lf 12013838499)) (lf 869299194305118384) (lf 69825364418591) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 855762001170251790) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 16443580581)) (node (node (lf 11610988683) (lf 3391869) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622121) (lf 7010438366023221690382) (lf 35737416622121) (lf 35737416622121)) (lf 112713566560397) (lf 15638077617)) (node (node (lf 7822230218758660702340) (lf 102265185058846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511056563710483300376) (lf 8191183113528157863958) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 51133264076821) (lf 113643491687329514818043960)) (node (node (lf 34636831121431) (lf 138550545711156) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401697964) (lf 8191246184813662093372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136903762043033) (lf 3326221))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1130507972423172152) (lf 3825606697) (lf 3825606697)) (lf 127008023109831) (lf 1908841)) (node (node (lf 7600770206283894702214) (lf 981871589245796382) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 7969822180245194080270) (lf 12148170899) (lf 12148170899)) (lf 100949364644899552838074382) (lf 111830139851395718072385586)) (node (node (lf 2214797335) (lf 98967589650476) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280873) (lf 7674584212968361459744) (lf 136901614280873) (lf 136901614280873)) (lf 134704738771093) (lf 2056411)) (node (node (lf 88521357582479) (lf 113262583201856) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117023) (lf 8191327260602071187536) (lf 140200686117023) (lf 140200686117023)) (lf 9224371956933029675210) (lf 3293463))) (node (node (node (lf 335889) (lf 3490139) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 990896378270679102) (lf 3959808043) (lf 3959808043)) (lf 1663051) (lf 893003)) (node (node (lf 10805715087) (lf 1035933476472012864) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 8191327224318187470862) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297806) (lf 7852433461)) (node (node (lf 14563942553) (lf 1135009369000722478) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 7674701306558673305632) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 115457101795695841518534718)) (node (node (lf 1297071879269629968) (lf 116562057658446) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 4362575905) (lf 16980353237) (lf 3326245))) (node (node (node (lf 9597722763) (lf 3506539) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 7010483400919983849484) (lf 97318390292621) (lf 97318390292621)) (lf 14698504331) (lf 8389500973)) (node (node (lf 1237139) (lf 16644104312) (lf 1237139) (lf 1237139)) (node (lf 16577405079) (lf 6493974572352735019030) (lf 16577405079) (lf 16577405079)) (lf 5839167571) (lf 7986798679)) (node (node (lf 1548449) (lf 17046683694) (lf 1548449) (lf 1548449)) (node (lf 103916399665325) (lf 7674692312553558081592) (lf 103916399665325) (lf 103916399665325)) (lf 122609976533143) (lf 3293443)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 869298094524989600) (lf 122610245099679) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 846759199962005526) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 954875284410613892) (lf 16376463524)) (node (node (lf 13758505101) (lf 3506557) (lf 13758505101) (lf 13758505101)) (node (lf 12953460909) (lf 6789122473134578204686) (lf 12953460909) (lf 12953460909)) (lf 990906280989769924) (lf 15973613744)) (node (node (lf 10256524826167014998022) (lf 112160789856286) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526453) (lf 7674692293861860409366) (lf 12953526453) (lf 12953526453)) (lf 102762974726248130400632852) (lf 1121531563521933528)) (node (node (lf 52231030448159) (lf 9298023806540972556346) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823350956091) (lf 8117540273311982485564) (lf 69823350956091) (lf 69823350956091)) (lf 1117012018962530456) (lf 3260687))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 1130512370738184252) (lf 11879653543) (lf 11879653543)) (lf 1035945575865442438) (lf 1908967)) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 8117414147233648443406) (lf 12550824099) (lf 12550824099)) (lf 131405666967751) (lf 2007219)) (node (node (lf 3825410069) (lf 105564659515436) (lf 3825410069) (lf 3825410069)) (node (lf 9150449853405299277976) (lf 8191147090228696973344) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9003002018649834406084) (lf 8389501021)) (node (node (lf 14966579351) (lf 8486457142587358347328) (lf 14966579351) (lf 14966579351)) (lf 1144019871287689374) (lf 68725718605901) (lf 3522847))) (node (node (node (lf 598057) (lf 3277149) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 999920070199853148) (lf 12550758563) (lf 12550758563)) (lf 6107553867) (lf 909355)) (node (node (lf 11879456909) (lf 1135019265344110668) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 7010438369321756573716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 44535523156041) (lf 16712114357)) (node (node (lf 1302667) (lf 12885426222) (lf 1302667) (lf 1302667)) (node (lf 33539064504365) (lf 8560145022098342395936) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038389123694614) (lf 1148555360443547838)) (node (node (lf 106113677910169) (lf 138552290541646) (lf 106113677910169) (lf 106113677910169)) (lf 4362477601) (lf 52232909938767) (lf 3260711))) (node (node (node (lf 1171595) (lf 3359091) (lf 1171595) (lf 1171595)) (node (lf 846773498580123812) (lf 8191201122429109239820) (lf 846773498580123812) (lf 846773498580123812)) (lf 51132458688525) (lf 7449927727)) (node (node (lf 1728659) (lf 16912539772) (lf 1728659) (lf 1728659)) (node (lf 12819161239) (lf 8117288050842128351254) (lf 12819161239) (lf 12819161239)) (lf 6107586579) (lf 2040055)) (node (node (lf 1810581) (lf 7527136372163099492404) (lf 1810581) (lf 1810581)) (node (lf 139100906021037) (lf 8560136028093227171896) (lf 139100906021037) (lf 139100906021037)) (lf 9076798002144061571222) (lf 3383707)) (node (node (lf 10773132748219717271556) (lf 9372081016405773746266) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 13624713411) (lf 122609976598687) (lf 3277113)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 1130507970812559392) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 56630687948871) (lf 108203214782563847118798918)) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 864788446778294416) (lf 8117288046444081840142) (lf 864788446778294416) (lf 864788446778294416)) (lf 1695823) (lf 958515)) (node (node (lf 10671562903) (lf 119857371365406) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 8560136009401529499670) (lf 12953526441) (lf 12953526441)) (lf 119311307530437) (lf 1121531562716496056)) (node (node (lf 52231030431759) (lf 116560715481146) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576082975) (lf 8560280145480326545468) (lf 34638576082975) (lf 34638576082975)) (lf 104576584825608357357961290) (lf 3227925))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 990895278759051324) (lf 12416524453) (lf 12416524453)) (lf 5973286983) (lf 15638257833)) (node (node (lf 5435957263) (lf 864790093561856052) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 7969849201842958352398) (lf 33538930286613) (lf 33538930286613)) (lf 122609439695047) (lf 2056371)) (node (node (lf 10268893333) (lf 117659287601196) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751533025091626) (lf 8117396142730743578656) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 9003002017000365523092) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 136352327729216) (lf 122606218043535) (lf 122606218043535)) (lf 35738356228129) (lf 121510733455565) (lf 3277089))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 8190993956846249820172) (lf 33538393350181) (lf 33538393350181)) (lf 13893214411) (lf 109412288176133264657432618)) (node (node (lf 14027202705) (lf 14228168788) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 8191075026037589147668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1513254010252492816) (lf 2007253)) (node (node (lf 1794195) (lf 1144019866924613678) (lf 1794195) (lf 1794195)) (node (lf 68723839311925) (lf 8191345248612301635616) (lf 68723839311925) (lf 68723839311925)) (lf 122610110881991) (lf 8523849793)) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 52232909873183) (lf 3408175))) (node (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 26941189316623) (lf 5903624714399380570126) (lf 26941189316623) (lf 26941189316623)) (lf 51132458639373) (lf 1958119)) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287270054) (lf 7674584207470803320854) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 14295916691) (lf 16577781975)) (node (node (lf 10805747853) (lf 9298023803242437673012) (lf 10805747853) (lf 10805747853)) (node (lf 139101174472885) (lf 7674701321951836094524) (lf 139101174472885) (lf 139101174472885)) (lf 1777753) (lf 3260681)) (node (node (lf 11611185315) (lf 138555109113976) (lf 11611185315) (lf 11611185315)) (lf 14161633475) (lf 1004422578034032798) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p27509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1924ce782460c0a672c6f50daa162c38d4ce38b1615d2670c6f50aea15dc1fe843299bf13e429e472193ae17744f9471f8e3e1ac43904cdd828a050c38d4cdb8d06117c2674cd98daa13ec3614325864a01a266bc6f715d31924192871895cf2ba454284a515cd2e8e5618ba3094a2e8266ac68309c61a5a669c68309ce1a5a668c6f7064e047c1804ccf852e09f2666c6f11965332e16182650fdf1fbc3eec8750fb9332622b8bc0998f1a0c3494bc5849e2f12662c63d0de632c2661c03919550a16660820d05160a12660c63d0cfe1a4a65fc3b1196532f627a85d90b41209643a88249977156c3614cb985460b0a65bc6650d2d32d63f0880297bf2f7c3574c9180b232440454cb38d021d52658c67f0c5532be2fc8c48995b0c8c37b871899571b4c32186148f2300ec4448791014932a641788730f7e074a653c4df03a2329641788730f7d1df6440877d00b1328e41881cb10161f0a641c4df19060162650c14300d1327e1d08956993b1d7c49347a791121e9a459c14d116521e644888790d5d22fe0e588bf0f55326e06381d28f3b222c3ce4be586b22f9264cc75f1369325e4fa85b7139921064208881191d1f9e3f38292992b0d644984c93888a1622648c8bd0ef5323e3de81d28feb04ec0e887bd11021fd418949c793ba16e44e34c8d8b6e16d44e24c8b81ca0462643cc8713b2175c4f64c878bb217744e84c1393ea274c2f189e6948f270c4dd85d9137128de4f989cb0b66278a513ca0313e617644f5478798261e1a481c01f004605a243dc88710f61aba480c8811081233e3dc88c991121e42462c1cb1187210445fc8810f7920ae41588bd91161e1a45cc127060522d60a788b381b601a213ac75f11fd08e635c86610e621acc13a8c870c861a4c34886150e32185c12180df007201a411c8019009218ac46188b9116623144678a2706b60d6445a8209117d22ce33086b90c56012439687311166289c3af890291670d841af83551166082445e48b98cc21ae431580490e62240446488d11172289a461c243065a0a5c10548b986a60d4445c82091185289e5238a270c3a28da644c0dd00d1025604a8278990f190c35c86b30e2e054438c4843807a1ea408c477f80b21dfc4214c8399061df2642c449027a162427088411907220441647c98f2a0b3644087c884eb1ae433087310d66190c16686930e32185c1ef8275071d3206069806898ff04440d04c7d82a201a2427c6ed0bb213d42d0884f10b62014452833f0cae1d3a166c6b90dae190c38c82cd0c2d31ee14e829b00d131e6126835b067d1d16395874498ef0cfc63985a68a8308ac0f945398a721ad42a04c7587fa0fd429b4c73900e20344284c718e5a1be434287548b831cbc2e04c6f8e561b6c2e7874098db036c0ee4c4b98961d5241dc887107531ae42d882698d305441218c6781be01a2632c80d100d217e43a885e98c719f40508c61851a0a1a62fc42f0c5131765ed888c97cf1ca41ca8c5b067a19745f34c5b872a2efa62cc0d1015d315e20f861e98ab138c2664c538f7e31463bf8058989f22043fa47f990b21fe2626c1e90cd5312e35e834c90db21b432f4c498d021d4a623c4691871311620f8ac8911f028455c47718ee2223a621c415092d31061298375187f026413c4847913a211a3a2c6db0b9e1d1261ec3790e6217443a347598d021d6261dc4fd09fe00a22bdc245053d15d62bd86bb0ae930e6341866a986f11ac23380288c43181c3104c3588be2fe2619c6fb0ea521a611d82350c2d1dde3bb88690cbd1dce3b9884e9863026413d4c2f91222122230c46508c200a25eccbd9109130b603f83ff01ee00a2615c4f10b66167a3f2c703024e0c023bac7750fc93096392824b184930a6127828490d721ac32f438387060cd2613c6650cc20e9c1a64c2587360a34611c74f183a0a12610c65f109a21d443645c18db617043a04c1f908e227444647e190ea1f8260ec7e110ea228a60dc0e7021d306637b83230e39305e1de830e8eff21cc3bf42e187ea10ca16bc2d70d6e0b8260ac79d1827222c3dd40ed81820722075c0ed01d61b0a608c2ab0699303e3818128981b0aa41804c0b8ab215843614c09806a05240344c0783c6082c602c6e105b5300e02483fb08be10c2600c4b309d52ffe0238251043d2ff65a6844116ad12fe25f83fb08612fee1a581e904b52ede5db8437086a12d41fa8496976f12fc5db4bf98e62094c3354bf782a208e25fac45f0cd508e6023823900d12fce11783c7061d2fc6231866a97df01240344bed8fce1f1e44587c69037222440d47ff8ffe22443d94beb8e461ff42d1833d108e1a7c3bb888d0e791ff639187fd100a1ddc3b9888d109e16842d1869d0c9e1cf25f4c39f0142068a5f3c6ad0b490cd639586d90e850cce199833500d12f9636587250dda13bc5f1cbe30e7a22343bb87fd10ee0cec32d86ae97c719343288be18d5e0cec5efc87b110e20025eec0630b292f6e44e87fc97b31dc444f4bd785560b7a5eac1ef051609925e9c32d05b52f462088028979f07641018068979b1cbc28085eb08d216ba5e5c4150c312f2644f8bc791221ffa5e2c2a306752f0e32f889f10d722444354bc18e4e13c42da859e977f1c9c19f489b913a226a5dec10d05b52eee36d874897731dcc4524bb787f610e25dac6fd0eb5) (q (ReplayFast.packedGroup 6 0x360e36b8d829b3b1b8c3614c078cf6301a6cdc2b1074e0d3262fc6870dfe317a6ccc42b0999365e37a87169b2b19741a14d93862e36461548c049b1f1a9c3a74d8d86b221da685c2a91a150d9e1d3831706ce0fa26c5c3691a79362636e874286db0ea41b68d579aae1d0a6c3c6e710f50dfe36e837f0e852ef618b82a90dc60df45de4d85873e31e26c1c31d0e3533961918ce49b03194439e4d7f8dc21b0a6bec6d506461c6a6bdc4f10b4135e610482de9aef0dc46084d4b821a352a6bac4570cfa12ba6b9cbd90b4535c661b866a8eeb1dd432f4d6f8cb2167a6b0c6cd0cde35826b6c099041209f26b5c6f51ac935a6336873c8aab16042aa4d678cda344a6b2c6d7065a1c6a6b1c2090c2d35861b1873c985719f46154d5f814219f41434c5398a607226aec2a106992f4e36b8bd29ab719a413c44ab88ae028433e84aa9ab31ff419e4d578d621adc3aa86650699355603e8d5383d600a26a8c6e3021a14ea6a7c6df0a75353627c853a9a971b8c16d4d4985560b6a6a3c2090c3135162318d2e9a870d4c126833e9a8313bc28a4d3f829e166269ec253069934ee15586c29a7301e405a4d3784a6304212cc25704b230ea69ac1fd04ed34ce3618d3187f2105a697c099093534b6367887a9a5713ec29b4d2983ce082a693c3f5086134962df84fb1a1e10542cc814b0a7d348e27c85369a4305ec0704d1f880e202c02c4d1d8db21d0268dc07b0999346639283a305461d3c43c889e9a2f01dc0564b5d9a26168a403c3a3100e2242599c07701691876599861d16b9345644f8c2f0c3d344e60f873c9a2319bc39e4d0f89f616fc20a85369a1b1da43c94d0b8dae0b6a684c11b0f4e1db2683c5bf1a0b13ec2d74d03870a0cd2680c6df082a18522e2c5c50e8133fe1b6833499f7034c0594cf98d1230ca675c5cb0e8133662e88746997f17443a04cbd89ea16dc657c4530b3d32463688718991713c4642c4570b3d31e6127834298ef1bc462bc6890ea5312e06880b29857092c43344cb8cc6132a08ac3f50869044e08981150ece1db230fc4530c3d30960208cf8984700ac6484c178e5231da603c72518452f8e3918be2978b093467d407b808601ea427c729109d2ede01b8c069167032464248a98dde315a44ec72d1895222e33d8c24911308bc60b488780922eda442c44909bd22063928cea90ff1cbc66c487d8e5a32fa43bc729178921d601e8c8a90e71cb4657486d848622ca42dc725197920be3948c788a8300bc2a0461f8e4e30aa19fc729067d03ee01680fa881b181c30f41f5805e07d20fbc02f03ed07ce01781f2881700c4206440980621022203c031080d0476018840a811300ac044408580560212043c02b010d022e015808a823700f408d4119807a046208bc03d023903fe01e8116814700b407f403b8076028a053c03b014d029601d80a4842700fc1094215807e0852108c03f0421086601f8218820300b408041f9805e07e210bc03f042d03f601680fc88470104211442580821092210c041084110a60208428884f01042134783913a1e0a007c873001d205643988148faf21cc3eb47cb90e61f2a3c5c8730f151e5e4398796902721cc417476b91021daa406c88110251f5644087d48f5722043d5479f91021e7a3dbc80d0f6d20e642d88389047216c41147b590b61ed2433c87510d920d644388848fdb221c3f64819910e20d2405c80b103121964058866908b202c4224831901620c2410c80b1041216642c88648fd321643f447d990b21f623e6c8590f9921c642c88a88ed3222c3b448539116214a408c88b1021202644588088ecf22243b347d191121f42357c87f0d5d21be43e86ae8f0721dc357465f90e2197a3c0c86f0cbd01663c180588ef71e0402c47798ef601623b6c77900b1003e3b6800e8edf1dbc007476b8ed6003a3b4c769001d201e403880d19fb229c3a748918bc20e8c19e86ad0e4a0cfc32e86a70cae1d3c424c89f112221242d3433b8e520cea1a1c72906850cf6394833c86831ca41a0473d8e461cf23a7c7250e9d168e39385a28b4f1c9c2d3459f8e4e167a2d0c7270b41169639385a487f701241fd4cf3809233ca666c72d199932ce3968cb298b3010c62c4cdb89c6336a11cc72b04711d66396875898931cb46244c338e5a30ca607c045181d309e1588c2697771cac5dd4c1b806a306a170c04905c130463988c10897f012425f4bfb80fa2fea10fc047043d10d602484348873012421c4433809210ca218c049086110de02484368eaf1cb43ab47558e5a1d523a9c72d0ea51d6e396875a976b1cb45da45af8e5e16ba058c043016102d602180b48253011409440b3808602ca056c043015902be02180ae813700cc04d410f806a043a105c0370415105e01c8416869b1cc41a647498e561d223a3c72b0e8d1d0e39587428e831cac3a049a58e4626924fbc72313ed33ee1ad87fd177d1d9e3b3800e99f310f4641407b815a01e403d866a99ef10d41fe86c299eb096412b86c30a0b140c282802883830bfc0e0830297730624038809a96cb2e3430e8b64904f1c9433c84ab0e9e2ee44134cf389620fee1fd8432934b1c9c39489a499e31b4c321871699df27cc2f0892493ef1c9c39289f699db1bd4341863d18bd338667080490ae933ae33b86eb0e9d33a636a85910e350c9e14c8cd2864b) (ReplayFast.packedGroup 6 0x124420b85310a4601840288a1f014a029c0c580ef181e1b0c17a8b3104fe1a3c59a4571889a2d5c2228b4b087e2d342248b4f0c222cb401c804900c2015c16685710c4e18ec598806903c2036406f81f514de098459a4571824a2d4c2228b4b087e2d341fa8449169e124420b85310a4600e40248a1f022a0b846798571096e19ac36180f11aa9049621f8b4d009211145a58449169e11345ab806100a20494170849f09722a6c7078473092613945378dd300da08ec120824516622cb459a827f04c237ac3c980889c1f11245a7843f169a11145a5812505c212dc08a85710ada33cc1fa85b1007201242bf8a1f082e1b7c29d86c30cd6039c6aa4e0d80fa00a22c1c08902cf22f43e94125887e2d342268b57088a2d2c0248061024a059c6e98247048a1904707416788922d3c21f8b4d09722a6c217844d16ae189c59880df166a09fc31c89670b0625aa092c43f169a11345ab86250c4611245a7844516960fd4706875b0c4e2cc430d8b5500720124030805100ae10c470880d301b2037c54d8a6f166a01b413f896312de17a42ee8909007625a4092879502ce00a43ea81df0425384631f8dd29c1b12d42b784308f2f01e4058406180c22d442268b570c6e01845a88445169610fc5a683f508922d3c170879709c6105a3cbc06116a211245a7843f169a11145a582e109722a6c25a8b55093e04542a18e0d089a2d5c031805d00ce190c34786df1c1e050c6048af515b61e5c29d4e0f966a2cec1f683d30e1626fa706c06116a211145a5843f169a0fd42268b571c1a105c31b84f9022938360308b51088a2d2c21f8b4d07ea11245a7844d16ae138c7014e0b953612e47014dff858237fa704c19b10ea381e3d4879d01f938161fa8e038c6e10ca700c007010d37fe02a805703ee25de4bb81009bfb07dc6fdc2151bf31f443e24de19bb6164a4bbc7cd0f4501860308977169e110c5a5843d169a0454225863716ad372e0f0821492ef051457a8de112ee372c0308df78c86164a6fac0550f4e046a6edc6390229372e24f805116ae2ff422384b509722d2c5aa8a9b07ea066c20b8473092629bc5f6c06d1bb51e4e45e879292ef378424f814515ea052c56d80e500c6014450f850b12ee2d5c5fe8447096a12e425b84b116962d5454d852b03362fb46e58795014a01ac0368a6f013637c633582710c2d372e07280551b952fb656d805500a211cc2498a6f00da03f46d8808692ef16446f0814b02a2051456d8b3b0d06138c3478b3507da0f4c5f68b4d08762d2c293852b16a61d044df8def13861d545da85f10d7a184416e8b2d058225dc4bd85b712fd37be3ae89c097db2bd425a84b917d937860308151028a37845a5844708762d5c5a684370c4e18941824de180c2349c5fe8293169e051457a814b15b603940a88b3b00aa014402b8de108e6124c5378611165a0b0407d87a10f161f2c043800903ed378603184ea852710f42218b4d1a4e2d2a030c14b15b605440a280630b1a018414984eb169e10f42218b4d1696106e1fa841680c3106c03084e3169d018620d845f1bde2d2c02e8061143e10f42258b4d16ae156c2b2855f07ea1834361868319b619ac03c81eb0b8b03d4014441b9bde2d2c2a1814515ea052c56d80e502a22cec02a805708362d3c21e844b169a2d5c17086270c222cc459681e10582046c0fb87cd0f5d106e6f78b4b0b1e05440a2848708362ff42b283f505c2378433f862b060207a402e806100ce1adc30b82b5055200a412a820a8ac30abc014441b96761a3c59a83ed07a626bc59d83d308361ac437d85610b8a2d5220dcb3b07a632cc6f88b550abe2d3420d8df38c6e26f26f8c60d0b8937be2c7815116760514223843b08862d5c5a68b4f0aca157c5aa84e30d1e312459a83ed07a626bc2e28ded8d6e0c022e2c9c3137e17743ae89bb0b8a2702149cb3b15ea37c46f78b4f05261a3c5968b3507da18441e98dec9bdf10f42218def169937c65ab8bfd088e37be215841716950a4e59d82c115ea1a3c59a83ed07a60a4c6f6cb4b08762d3425c855f17db2a6c0e18b5503362452149c41700420a4c12e8261013629ba149c05100ae07e45f682929bd701b4053479780aa01440cd88750f5a1e5c0528de980da05ec5374de780da01442b38af50336376e0528ddb0f2537962af84371bc718f42cc4de1943e19ac345867f08662ff26eec49f143e10f426b844908962d345a88b5700920b841fa84310c4a150c2ad85670abe2bd45aa84a7153618346ee86c29bbf376c3d44ddd807201540288b3300ee03d40c580b10052018c06880cd055a079c59a8a6f165a098404487890f5621d456d852d021d376e45e80869bb301bc06680ae9baf1bdc17f4a0b819202fc5054dd583c207da6e9c03900d13746037809a9b9f277c2da89ee9b9b24c41b089a89b971eac07f44d989b2014426e4dc9829a077231ac77b10b218d26e3c6bd0d8215da6e2c24f050d370e0f081f29b830e7c1278be90ffe0cfa6dfc0cf016536f6343821d0c5936ee3ce87a89b731a1c3354db7874a36d633d874e94db0b045364d118d9634426d9c0851b631e2c3d04daf85460d4419e4dad88a612126d5c3770e85360e37b8d829b5303bc0944da7873236961258d5e9a170c746854d5986aa0e546ac4da38dfa0ec43aa4da1849e2efa6cfc2b10d85))) (q (q (ReplayFast.packedGroup 6 0x2fbc0928b51086e19042cc42bd943e2d5c5fe844b088e2d3c5a580d909260fd420b82918dbe13ac25b84b11be2085e038809a82cf04945a88061143e0af45968037042e2b6c0b3829116ae2ff4225844700922d3c5a583f5082e184c23985950aca156c36181e707e22a6c702807700510fc6028806d1bbe0c560928b5100aa150c2af856716aa2bd4072819b02310a4615e8b2d07e204945a88167057a2cb41208061006e10ec5a68bef08862d3c0698a9b1bc61c5459d83d30e0a0d9402a805100ae287c30783f90d86079c2a086391bea1e543cc8c4f0fd20c5414882bb04ba082a6fac06d024a2d44028803b1bd6127c21b855f0ace2d540cd8af49bc704945a88db180c2166a2a0c27f1be9059e10b82bd165a00dc0308167002e36c412080690a822a6c0698b4f08860fc22a0c5410a162b6c0928b5100c21f9c0128de3086936c60b380e3003a008c285821715b6287c5ab8bfd0896111c5a78b4b1c0a2a6c03687e71b620454693825d04c61a1c2588b430cd60d1c12d4e05803a2fce0698809897202c20b3c50b042e0af4596812516a2059c5ab8bfd0896111c5a78b4b0a3e14ac404823517e62a6c25c8d2705c215946584bf396ae111c5a58bfd042e2b6c3f381151a4e1a1c380862a9267039407e480997fa2d5c2238b4b07ea112c5a7804915b600dc0928b5100c2287c03480d315361f9c08a8d270d0e12c4335859903ca1bcc01486c304aa0aa410547e7824a2d4402a85430abe159c5aa8af501ca38220b3c6df057a2cb40b38541969a10ec1f84167857a2cb41208037051604945a8806117de059c312856519a610da0b3c061024a2d4450f816707f2102e15486c287f30124360855b1bc633da0b3c2bd165a059c1f8c6111695059e15e8b2d0482018401b8bef0a16085c56d8443169e034c54d816704160974036812516a2018402a8051010a1e243c2879f119203f40728af50ace04a40c580a50b32127c1e3c639086d059e03682bd165a04945a8805100ae287c01381df03c6079c59886c304fe14742ad8b53086a11fc30d808702ce084a1b2c7110aca165a10bc2bd165a0a2c030805100ae03a410b810f02ea05dc1678b4316a62cec1f28263078e1f9c15d8051117a202404583650b7208244994217857a2cb401b812516a2018402880570a5a14a45a58b53088e10ec221847f16ae2d345a7824117de034c54d806d010e1e243ea880d07e2186c3138b3104fe085a1f8c50b08160fc42738432857b2fcc5a58e0b04c20fe47088adb1c0a08ec59881e1048e2cec0928b5100a238542948b5308fe022c3c482cd0a820af40ba8b429c2b2fcc5a58e1115b609840288e151c1609841fc8e1115b6381411d8b3103c201843c482cd0a820aec074810e9c2b022c23f817716a52fce705826107f2384456d8e0504762cc40f08247167604945a8806100aa015c2968e0f004a043c15d81f30f8e1fcc0ba8bf31685383e02880571c1d381601a806100d2011c59881e11c0938467058261024a2d44030805500a2385470c8009001a02143c4879f1c2203ea70cce151c1609840928b5100c238443c6c05500a2015c0f987cd0f461e3407d8e17800e0212702c05100ae010c54d806d1c093856130850b1c2a15c602a8051001200342b84e1584c2015402880571c2a1e8407e80071c09385602b8e169c1709840928b5100aa014402b8b57088e2d2c70a850b0a5a2b6c7058789010a001c00480fd0f42385e3e581f49c1704945a88447169614b456d850b00aa1e7c07e80071c1538560f7812516a2018470b43f984c207bc0928b5100c20fe45ab844b088e2d3c5a58e151c2f185c369859a9c2b034c54d806d1c15384e38a85969c230b0459d87150b350fe603283f91696110c5a780d3153601b421d8b4d04c2014402b80850f120b340fa81df03c237d65988627043d0fe6130805100ae0fe4003800900da2a6c0698b4f087a2d341fa8df51c1f105c23981f5059a1e240454df5824a2d4402a80510a1614b42938adb16a603f423e87a10f16022a6f4c2ef05ca1b0a1fcc26100a2015c3068e0b07f211cc0448789059a07d400681e1166204945a88061143e37a42ca8af50aba38421fcc2611c16105c1fc860d024a2d440308a1f1bea2bd470781e1166238462ca856905ea1b0a707c26100a2015c7024e0b80a2015c6d8800d1c0937d6130805100ae37d4702c1f5059a1e240424df584c200346d88de9824a2d44030805500ae16542cd85430e0a1c546fa8b3b0fe20f4c1894db1824a2d4402a80510a1614b456d8571810a14c66d880fc824b01540288057089a112421f844516ae2d3c5a68b4b024a2bd429880d301b2037c54d8a6f166a01b42b88611093e12d45968b5504c2151c0cd80a50f2a1eac1668119001a07d22c1c0f50d8514c60928af5088a2d2c21f8b4d07ea01242248b4f089a2d5c2bf806100aa015c50f8dd3047609041228b31165a2cd40f0853108e6124c2438a6f04c2160c54d84b9086210cc2a1861b0c46085433587d900f21ebc057818b022d160e028805704fe01b42c182108a630fd420b8e030c7612d408a84f90e0615da092c445169610fc5a683f508922d3c2268b571c1604945a98571093e37a42984571889a2d5c2228b4b087e38145a645318ae21e542228b4b089a2d5c21f8b4d07ea11245a7812516a6) (ReplayFast.packedGroup 6 0x36a273bc54b0231122e06c848b00ea026a73ac62707f5230e0e588c30b0939ce0a28563025139c63ec82148ad715ac07981289bab088c6ea4e6f848e08fc30b4e6d89f2162c36a853c9cd712742754e698396305407e4e678986349a628c031088a3142732c47b018a022a731c12d1cc3039407f4e5f8f4203f2037c0cd00de02b272ec037006609ea294c14b0a52166a72dc1510b35396643388030681395e0328063066d39560428e538f0e072a728cbdb0fd5393e09781189c9b054419b4e4b8152133a724c0d909d5391e2f1891893a317a44e84e45846e087a721c9ed083e276219ec85118ca0cf2720c16302be00a25dac6890bf62ed26b1c6e11ac538fe2ec89a08eff1dfc2c24e3d8ef61fe44444e3b828a159c2cb4c1b827e306a71cc1e3041533ae36d8cea9c6f0adc12b834c9c6b186412086149c67104430c4e31819e345a717c68d0cd538b627a85a69c570ccc03486490e3d38a623185ae9c2b33146608e27046e38526d5c6d11b55389e33f863d0d210dce1b98d889b3b13e46ce4d67997a16dc6b34e258c0e22a2711c6d10e8538860a081289c3f307c2d24e1d885e1bfc2b94c8f8efa323a6cfc6f70e62367a2b0c25104aa15825e5c6df1795386e370820906f60b6270cc23d053d385606f829e99730c2465c4e1185620d32705c6370cfe1a42704c681186521be433886e99c31bd438b86390e3631dc3ab82e919c1381639686fd081537fe126833a9beb10546554df18b9a105429c853f09f216626f3c14f01ba07726f1c10d0a7d377e24b849d0c2a036432380689bbb0ab416c4dd784fa09e40fe82550051374627d85c31aa136e637b831d181936c620a853e9a0f052c2ca40f181e20514094855d05e61c42651c649198601a2600c93d128216d44a240f181e203cc388c7130e221b0a0f9c2c103e52ff621a8431180636e25abc0f301e21b0a5a8c1450ace04a25a7c66309312d360648ca309b51e8e18787f90f450006000808696972fd420b4b31831602b2537c02b018a1db2262c623098a10ca4aec6250aca10d2468c669093522b6345866a9013015c029804f108216123f4c2cf021d1f9e370861889a320843d844cb899613423c2c0630b310fe607f800d04210fc62318d0686cb1ac435d853a860b198c24d42fd88821df215ec2a91bad0a4e334827684e71b743a441f9845a00bc01e813118a1059e18286bd05f9049628f852b0d850186028805500c204945a88167166a07e406f80d101ae2d3c54d8a6f087a110c0368b4d169637741fa8273082e142c296852715b62d4c3f3847d010e1e243c2879f119203f405280e301ca062c0948af484e7059c59a81f901be2d3c2218b4b087a2d340928b5100c209cc2af84150b2909ce2398167166a07e406f8b4f08862d2c06b8a6f01a22a6c0368ddd087a2d340928b5116aa09cc6f3829284e72d542398167166a07e406f8b4f08862d2c06b8a6f01a22a6c0368ddd08962d5c21e8b4d024a2d4422f84cf0c46379c08a41f982ce2cd40fc8b4b088e110c5ab868f169d07e60b38b3500c200e40fc8b4f087a112c5a68b57048a2fba0fcc167166a1a3c01c8167166a04945a8806117fa01240348237048607e41fc859483f32ff40fc847302ce2cd401c8061009201a411e8b2d04862cec15e8a6f024a2d4402a80510a1614b456d82c102021e843c5808700d601b44048a9a83f3059c59a803900c20124034823d165a08dc59881e104862cec1fa812516a2105c285852d1bfe2b6a0b3c12516a201840b38a6f057a07e45a6843b169609cc29383158c86166a139c1f9169a10f45a7816714de10ec5a5849301b20af41458061143e2d4c18a8c0109d61a2c25e866b153601cc04d827316860fac3a3873b079a23444ae8dd304fe08ec5984315862a07e45a6843d169e059c537843b1696036415e812516a201842ca850b0a5a2b6c3088b2d06ca374c11d824716622cec0f08dfe86cb2d54022804315ea070c54d8551033622b218ac1f9169a10f45a7816714de10ec5a580d900c20c540228dd302ce29bc32282bc862b07e45a6843b169604945a883150a3e1c0c2be4315824a2d440b38a6f057a07e45a6843b169610f45a784931b621c442c58d310af907e60b38a6f024a2d440fc831507e2157c1b280d9019a2d3c2218b4b07ea105c66d82e086cb059c53782bd00c200cc5f7823b024a2d441f88567048e07e41b2830487e307e40928b5100c2165218ac16714de07e415e812516a2018431c859a83f3059c53782bd024a2d441f88b4f08862d2c0fc829305c2157c2b38627062a1376066806f01610c565988af516aa2a6c0e1827f033624220fcc12516a20fc45a78443169614b456d850b02ce29bc15e803300c207e4123871517de166406687e7153507e61f88b4f08862d2c0b38a6f057a04945a88b3b03f2162c6ed41f9893e04945a88443169614b456d850b057a018402a80570b32150c2b38af501ca13743088b2d0582028c3cd87a10f4e1f2c18a81f915360974320c0cd1ba113760928b5108862d2c2968adb01ca0154028847309ba20b42a0c7ab02350fc60b38a6f057a00cc03080d917de08ec1238b3107e212e454d827f16760a2c1e983ed12ad0fc60b38a6f057a018401980d917de091c11d812516a20fc41fcc5650ace0c121f8c16714de0af4030803301b2)) (q (ReplayFast.packedGroup 6 0x1e6039808507ea012401c805500a2286403880d90926026c20d817302da1b7c56a8af30c2e380c25b84b5097212c458e8a8d0cd606541288e6901c600a2039c3f5009200e450c8b170892112c58c8b1f12ba01cc20d812501ea01e45328071056600a203cca19162e112458c83f508962c7c4ae80730836049407a8527163614b456a850b010a2bec024803900aa014423e82b3059a00a4581807f00ee01f412288b5151a19ac57984a70c462c742af811480e70fd458b84491632112c58f860d12ba00e450c82fd091e023409280f7009201e41fd80731aa50fee3358bfd0c46157c66d8432811b0bf41fa8b1708922c642258b1f0c1a25740428049007228640468ad5029603ac08780970122374c0148e6f1bb9023617e8b1708922c642258b1f00920234579814f1cfa191c2cd408d962e112458c83f505fa123c2258b1f0c1a25740428afb009200e450c83fb0ab6157c361848d05822c24737815105660ad45f7808d0051123658e8b1708962c7c02a8057091a13146ea81f71602077c31dc869043d131602a805114321f1c3e587bb0f42072c07d819501c601e4546448d809228643138623160201d43358dd503d61f2c01487a101c603ea1fdc44b163e18dc08a42fd88e60fd458b84491632112c58f860d0072299417e8527091a37842248b1908962c7c4ae80511432156c2af86c3163a0fec57984a7151a03dc03c43fb8c863afa03cc049098a19ac0f5807900510bf61fa8b1708922c642258b1f0c1a25740428afb009200e450c830511a20bf424d8edf1da211941fd8e750ab618ec58086c303c21e340a580eb021e1e3e15680288f1b112458c8a65010a2bec1fa80490072383c1308b03116a0622253c4a7032a2fb217ec08511a229942398b1708962c7c2248b1915f60fd40248a190a5a2b5424d8bfd08be39d42c6855f16022c740f082fd048e09145848b030582184e130878c85fb29946e982fd151a01b476484a70f1e20c426c42fd819e0622042c0851dd62c5a042c3f5009200e450c808505fa121c3088613163e113458c8e8f1696349c170855b0d86079c6d980f7005136ce50c807d0cfe19aa5a5c3f505fa184458f844d16323a3c30980490072286425b8b4b03ca383450c80f685fb021427182fc810b18440428eec85fb349c17084f90dfe3bbc2bb841501090a4603e866a810b0fd42b88b1d0522299402480391432106c285852d15aa3bcc25b84b909622a34335806d010a01f417e408580aa014412e82511b660212779c41b0a5a149c27580dd03110bf6024805500a2286424f84b7097212c43358a8d03ca01b4042879b119202940cf825b06962c42148c3f514320bf47758b1701b2124c30882909dd7112c77842fd882e18442498b1f08962c5a042c0fd01c63832025c7bb117a1ee44648473189e014403680851dd6098401d8afb00962174579404b8316065458e804b162611fc21d844516362c5458c85a90abe17fa025c05500a2012c02b8eef162a0bf4778c611163d3bbe1fa85710c223bb658c844d163d135e036805500a211cc0e587b90f761ef446488bd189e0294042849f09ae2c5c776803b1dd62c0a776c0df09d53bae12e805500ae0a0413f8b11160209841468afb1c720aec173830f16113ba606984ea97eb1a0c5fa4c8982823222773c6fb196534ee3988d3a986f0ab41578c3684e717441394ee599b63b8e068807a9a8316e46a0448388a2120a76fcedf082d3b861c287448d431a8c350865e9dbf23445a54edd8c7a1c7a76cc2b1074e362a5d7c2b1074e2eba0d1ced903453b6e28085ed0b5d3b663da88a49daf0c5c6064ed5848a1a3c6e98496975f0c8c1804bab959e2ebc2528baa8be717cc3ab4e0781ca381a769c44307e6128c74f4933825a24ca2b5cc0f0ad61b0a601c4cb022a106c6018687099d3b4669383f516953b3e249809a8b0710c4748843481ef03dc2c14ecd88fa3b2e0368ec98172021a763c2710cd5108625184209d8b25743614ec390420162760c18b03953afe0a7859a880b01b402888bd0f3a021c20280fc9d7b13442124e7d829e39f275dc1510b29384e0a88e129d7303ec60a81c89aff0aa46bf4eb7892613aa75ac6fb0bea1d6a210c43d08413ace49389250eba248a758c24700d139862ce85fe9c0f04b47038e609d5f17fc30086891d5b1bf43aa4eab834e36a2754c06d01720292753c6430d253a965ab812885e70bcc17c86c29d47127c26d4ea181ca39a274fc55108413a7617582e30d853a6e1208bee9d33091c19b42fd80820bf236bc6d70556302a009c013002e01a2008c011002a01a2168c2d1058a1b0a746c1b71d193a5e23f80869d2b2d5c739485d81ba13aa310c87910ba18822b8c4b50abe10c2169c6f50de610d2166c05704c215c40fa82cd0f961e243d08085000e03f2163c10f058e0b4c3614e938322393a748c6870c553a3e2b281150de6164a612c22d005e04ec0648c2480eb01cc03a866a9d1b158c740454181ca1502745c02d03a61eec3de879d0efa000c07e4e89819202fc54b4e87850600ea71cc2351c713a16032809b0042105a741c1b91a2d0226036847b01113a060a28da89cff13e42be4e7d806603540344cf9902220723adc6890eb532361a8839310ed28de2fa8cf8938f32344e38a36991b323451b4e7b8ba605f419a4e79836e) (ReplayFast.packedGroup 6 0x1b47658793014d012e0398b1308762c542228b190096021c0e88ad5029616642af8b1d006629940bb8b1b08fe110c58b805500a203740698af3151a06547298eca83cf01240348e6b0c7e33ca043c03314ca012c0398b13088a2c6421d8b1508862c5c02a80510b36164c031814f0abe2bcc58e84a703ce03b43dc87bb119222f40f584eb08e63b2c0438a8d00d602c20f5c073162610ec58a8443162e014424f84b9151a01b405241e780e62c4c2228b190096166c0a78af3088e2c7c2218b1707ae07aa0e8c04b00e62c4c21d8b150092111458c8447163e110c58b805500a228640e880370482079c3dd82910b322fbc63384f90abe159406e80d316062c745798a8d032a07241dc83d116120b4472b429180e62c4c2228b1900aa01440a8814f16122bcc14882cd87aa07220f3c50b0066299402a8051117a1e740f380fd04ba385a148c0731626111458c814f15e61634031803308762c542218b170316129c58e84b5097e13ac73585bf0bfd079e0398b13088e2c7c0e882410a1600cc5328445163210ec58a805500a2286445e879d01fa040400382bb1d2e082c58d860f004e079c28e8ec483a3142c57d80731626111c58f8443162e07ac01982cd14c900ce02580731626111458c843b162a111c58f8443162e0154028803301b207442cd829117de142c58e8241048e2bec584817315aa0bac3ce87bb02da2bcc25381ca85d70b0408041d180e62c4c2218b1702f62c6c06c804b088a2c6421d8b15088e2c7c02a805102a2052c0a78b0915aa2bcc28981d10d1e13ac581847307a21d1c1f789bf136a074c6f7858d0f76270c21b88530df2312463885bb037a39820e8c0731626110c58b817b1636111458c814b15aa144c0a78af301b210ec58a805500a2127c25a84b9163a2a3425381cb1cd21ee40038790809707440398b13088e2c7c2228b1908762c540248443162e012c54680d305d5012e17e817b14ca01cc5898447163e111458c871508862c5c0e8868f02e22bcc5848b0307a6015402881d30f761ef402588bd1d950bf60398b13088e2c7c2228b190e2a2c242218b1703a21a3c58183d308762c5402a805116360bf4532847f062a03740698af3151a3b2c3c381d2862b1a3c7358cc119e50bf602480d905d70f1c2c78ca283a301cc5898447163e111458c8715161210ec58a8443162e0154028849f096a12e458e8a8d05d62bcc1ea819503a21ee446480a5000e01b4532817b163605cc56a85131cd10bae175817116350bae0398b1308862c5c21d8b1502d62b5425c8a8d096a2c7463b849f00a2144c17582fd02da299423f8bec85fb17842ed89e51cda27b2175c0731626110c58b843b162a05ac56a851309722a340b68a6508fe16ec765878b10ad0a4625a8de480f30f5c0e9407380e62c542208b1f087a2c5c21f8b1900f2121c1fb8611082e2bec285852d15aa1a3c5818293059a122c532407980e62c542208b1f087a2c5c21f8b1900aa015c03c850b0a5a2b541488afb05d6091c11d824516122c0458182c103c2184c5328071024a09744bb8dc285d701e42858073162a10fc58c852d15aa0a4457d8441163e10f458b805500a2015c50c868f0d1618dc581866b00fa0b34532812504ba2ffc0b68b0115e607841eb81f503a61f343e042cd80aa0144166429180e62c542208ef0810b0bac168407980e62c542208b1f0c2201cc58a8441163e10f458b843f163201e41488b1b0e8e02144e342919a622bec0bb817115aa2bcc73d85a90522054458482d70d1e0b041ea83ef12f90a462cd859503bf1bd42be4085810a018c18a408589d62f346fb407980e62c5421e8b1708822c7c03c868f082201cc58a843d162e124c5328afb00722c0c1308e0f03be078458080471c8101e60398b15087a2c5c24887471636124c5328afb08822c7c3478b0304fa0984600407394320fd4042807300f2142c20b84930922121c5328b1b091a2b542878b191d1e0a4417e86170da6166c0a7818885fb0fd4024803905fa183433586c301ee3552148c6b50ab6378430b41eb8d1e2c0a092c0d91d9d02361228c6680f301cc04283f5009200e450c807914ca023456a80e9024a2c642268b1f05fa123420d852503d600a403fc07f052107ae1fa841b0dbe01cc58c844d163e0bf40428afb1432007c1fd86c303d619ac2588d2708e216b42bb43fb83be0bf450c862507f633cc6268b00891b0fd40398a19010a049458c844d163e0bf40748afb009200e4243866b00fa00a40ef81eb0d1e2c0c130848d0a6a1494361862509c610ca246c3f5010a383c57d412581d20fd402480390a5a052c20b8e8f0b2a043c243855b0dc2185c36182fd055a3834335408d80f229940928b1f089a2c642468073010a2bec024803900aa01442628af30c4611cc3c687890f3e04041608b0910da02323c6cecb010e2a3403584b9035202ba311c41b09af1b7c30b44c580f229940928b1f089a2c6424683f500e615c458e805500a2129c73481cb000e1eec45e808708e6135c77984b91519129e0c58195151a12e4059448d87ea01cc2b88b1d010a2bec02a805101be03740698b0315e62a34130819500da39521fdc05100ae1894219868f093e12e45818a8d04c209fc0fa87c91bd50bf631184b70865049603c8a6500e6021457d805500a21a3c046c2cd1605)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4a756c4e308be12623dbcdbd0bbe3a84587885107961edc5f44ea188ae0e542ef8c169d1f138c22f8d2e9d17053c0ee4e7784a6184a6f0c2a9020e0c6c16d48438ed204b44214039807200dc30c4d7d9afa378273ac4630935380e0a4810e9b0f181c33a845710cd2f563038d8691732f5430b482d8e0622e23f3c2090fce380c6bc479f8f3e20b2737c6870c5139b62778df68cb7196c355833a9cd3175c6644e618b6a35ea6a9c5b51aa5396622584da9caf1bcc31447d78cfa219a3d6cbdb108e0d542da8be68c5b011c024862c842308443eb87ac9cab16d47294da5851a3692729c5df191538fe1cc8d5e905720ac26d4e3587620dba467c8cf039537de3038df69c6703e428b4e258726093c19f4e1b823e054a44ec89d04d125de303867510cd0b5e4bb82d69c2f14043614dad8cea1dda2d9c5b31b59383e01384111a8d1fbe126835104ca1fbc25f4e0d8cba0cfa701c40301f2146a6ffc65910f537de377887a83db0ab40f64df18e52212c428887b18ca196c1a14dab8b6636aa6f7c1031bbd2d062d98453168107b612881ec9bd7115c60b4de5812e024405645bf89e216cc22985bf177d378620b87e69bbf1be46988d7e8aab1ba42aa494f882e1be2488c45f0935242e4a789110726242a6eec02502d1370e07b8168929f0e541cc894e9af31b846bc4d3780ce018c14f4c2181ae026a5a0cc211b552c3e6af8dbd185e1f7a579ca9915e6066c5a44adf953e2bdc0cd8b5e951b2b7c58e819515192b7e0c8818d1571188e3118b4115e2066c54b46238c462c3c0ca8a8a94ff2b4c56f819b14fd0dbe1b78d369b7b13c42ef84570b4d36ce0ca8a8897a31b845e8448f891e19aa6d5c4f108a61692315c6f30c5536260c480d717712ade55b8b47031a2c6a5e8c61517a2185a6bec201005135b620b8d4687ef0fdc20b4d598296043a68dc6650cd2346a6aac1450251354e27885a48a13011402181c287ff0ffc2844bd184022f426a3c6191c6a082a6a0c2970d2d34d61288d349a4b050c0944d0f81ce04a25f6c67d051a092c5f64cf799e6390267ac46f005133ce283846d0b5d32e62318099093907b60fe81ec9913322436085ae991316bc35a850705b207f47204c7d849e313644f8bc706852fb622b87758eea357a13bc25304ed2ede65986b10e852d763948e589697368c3328612850b0a1466241a38cf617a405081a30e9d2c7e22985b716b92c66392867b049e0e844338803109a0d0c35685a4962f0a8c1ab8dfe822700f408946218c0e18822a0c12d0a812c5609a8e8a96271b4c6ef4405826a1012584c12f1d410b1e0a482c6960704d47344b018dbe37c257dc73119e92b560248cf682070e1c0814ab18d96350236bc7310dad299671f89a294331b7c69248078bc2201a4bbc235176d0bae09b82ea92bb011464448df826639da044c0bf011122a609a80fc913b02e45f641f3845a07ca442c7611bdd21f637b8d7c90eb032c4424273871609ca3f4c1490fd10af618e82bc90e719d4712486d8e0236f242bc6df1a1d1f2609688748f2f1bec43947938dfa21f23c7c0d10f2d1e361da8bb48df31b846a34623831a0644558461387623842157c2af0f1d16fe40287730b4912fe3648cb885fb12fc2df899f06ea094c39888e111be0bf44f286810cd60cd44f1866d138a30c40ff838382ba118217ec2fd13c20e0c3b089b485fb12fc2df899f070626d447088df1b560bf44f145bf897e0e0c4da88e111be184c1c689e30b7e0bf631182fc8b7f12fc309838d13c60e0c2df89b48c2712fc309879313ca1e444f18383136a238446f85bf0c471a0437886430da63a9c38c82990649184e31189850546184c2ea8383136a16c419a89e30cda27142e389dd1ab2246c3b1875f13c22794312c3b51999184e25f86250c262612312c78d0c4a27742e385c9138a19b44f146258f1a16c41c189b50df236bc40287730c9e169427a89db1c1227943af89e30ba218923c6c383136a12fc3c989e50f221e344f144ab8bbe12aa3c9c383136a12fc3af89e30f230e343a3478d8ec6312437889e08f171bc462446f987262592081c6e1041230c4719825504a200a4157810305bd18964e2866d13c612fc1c683348c4712fc309c61313c60e261c48d888c270e0c4da84bf1ac6190c2df460d8ec626d22dfc76313c1156e20d8628898b17742d144bf927a19bc4f18671138a129e2e88d1c87070e0c49e866f09150e0e26289e50d020e0c4cf825306d20ea444e43838ab6200c1c189e3052e13144f286810cda271432884a7097e0cec1c88eac8ab70e0c4f18297098a279434086930c6e277c33689c519aa273c317869709aa1934325882510be22a44ed86fb1c1217b443985d513ba246c2558964898b0e0c4f1875d078e278225fc2a307a62612253c34f06b235b44c2448d97b21d3a245cd0313c5101e1c2874287f7078c10f43d385520c5c70d43c78c861b4c65643158e0218b217ec75f13c9090e1218c7c852308f410541eb8892032c3b641e78a4a14d436141d183c207d2053c6d30c2d021e06984bd00e706ec059404b8d061a52002c031101a1df40028406806b034468b403380e62c4c21d8b150092111458c8447163e110c58b80510066299404381d115aa00d40bb814b163611fc3478b03009601a40f3823b093e12e45808a8d04fe) (ReplayFast.packedGroup 6 0x39846d589d90baa3bac4e6436786d60ac418b836702d63012529c2730eba3c4c39186c70e0a142c6d085931e42075478889f513da3c7427885b50b021ba44a38f0306b634444c88893111a0a8c40c88471bbe21ec28a8e6914a6100c4ec85d3030e3ab2790c7050a1636842c9875d1e3e27d449389ed0c0216042ed8ba5073e25ba78fc6fd1dcf1d543ab86890bfd3686139875d1e261c0c77381d5024e3b5c3db89f5132216d41ac82a31e3a251c1268d611b42223278ec3811e2f0a5c1f54ee78e061d7478d8ee7073e3c5a78dccb3124d3b9e3ae87031e2e09cc78986c71dce36341ac880518ca1dcc44c8cb313ea16d478cc73d0c9e354a773c7031dce2644154831706fa3c5417f83e9052e05ac16b4f17996625ba78ac31706fa0f9a789c9c31e231bf46594f0b82e22f32714c66504f133d62e38e2899e733cc67a85ae9e070df418b83e89de7176448e4e5d9cb615da3f7c6e10fde0b7271ec22f1c79377e36384ef0b021ba451d887a9b4f1ff41844da197b60d02441c18900e205a23bac6fd075a32ca184c39f1b4109ce6d382730ec60c244d442738e0a142c6ef859304e61dd4363876111063bec4f6899109de1604374896f05460d443948c8d100221ec1c68a3a86131dd42e283089107377c3ba83090dfa17cc69785c50ec609cc36389eb124a13bc2c088829bbf0c243ba8ef30b8b0e34582446f85661712139c77507123bec28583090e5e09cc3ba86fd1bbd11b6334846d08de39740144ef39c7e3bea76dc6fb0d851dd61848dc90eea3bea767cc5d105d35f650189250bd2275a3bacda70ee9242e01c8d7c8eeb0c241dc877512160e3c6e4c5c91a39242e3ba838b1b921dd41c586fd069e0c2413987630be634bc4e589a912da275c48589250ce21ca4126828d08a219f46af87df178e196c4354e6d82fa16ba71fc5ed1c1137963f08e3e9b9b3b6c3318c329b931d8c4a247758eea369e0b283089a1f1b7420547758eea0cd477d47758eea0c24582c5c90e8d1dd63b1830904e61c142858a9d139626a44a286810e5219c41268c330b2627ac2c08a3b0be61bf4485892512da34bc14689d708a219f43ba4aa7827e343a4f7cb35160a06345534309861227bc6d28efa86ef0ddc19a4da586f20cd24f7c7930611279e1468da68ab719fc2ad43098ec20c224a4c63718bd1fbe1038201043d156e31b855b0c2916fe2f389e6861309cc36385bf061227344fa89ab0e4e13c419a838b13220e344a386710db225bc1518c8d051a20043f78bd503de3c2c4fe44bf991a25ba184c5bf1b9a12fc139838b12ea0c244cd89a3069e1b1c37e8ef11de631244a68dc90baa187c36c884d10961f743f08835071a24c43388da504960a3451b8265134207bc2c086e90c2e18bc38744bf9b9a16fc1c5834f0dfa312465985d5072212fc278894913a716c468e44bf8dfa32cc1c88ef107161ca41a786c712d2247c4c4824f054632341c68803100225043f087ed0db20a3425f8d5f03de274c30b8a370c6e279c73689ee9b9b0cd42df4949929231cc2d045bf9df637342df8f011e06097476789a89b9b16fc54e850b0e5a1bf41398dde953b37946e645bf8dfa2a741398763139627cc4d4896d049e16fa787c5dd19153c3634184e30d293c2e31b861690f31ca45e388789e1319ec4b64f078e0232c2723c235043d27464e885e71c8d27464e8891c92c719ec4b14273894e09ca5eccbd9190909ce1398efa9e0b0e6c4a64eff9dfe3c142f485e113a53c164fa85df13b102c60e180770161258e33c89629e070d541a8898e9e033c044c7835d12893c061af8361125d3bfe493891f0bba246277ec72114053bee1dc88850ec6280a77cc6b50af93bde2bb85750a0610ca77ac397072625ba776c237053d36b630384571b593bae7728cd49bcb0d541a989449b9325341cc890e9a5f17c462b45f38dfa0ed42f947b78bf21d5a139c2730f6e1d8c2e38d1d155f05944d442738f6e1d8c2e3815b04e634744924a9d872232ca139c2730f6e171c3408c330ec61b1c54e84ef0b021a0461985c7153a1bf46f28d1d11071ba41ca8729131e25b44eb830905463bac1278c8d0cfa02843ef888310020a243878df7041a18bc65889fa953b34744f542738f6e1c1428586811866164c3b1827313d61604340827302b624942e384630e5a0ee46f2896d13ae02847768353128a34bc59984e907920f3c5578dc915393bb6139896d124a275c050867d049e0e5469c8387128a31843ef8bc71a8534e65f88ab48f6f1d8c3db84a71de224923dbcef71a721d8c3638ef509e21edc25383950e52263c4f5896d05460d446d786e90bb6093c4008dff182d1ede3b18ef51a721a041dc86c704e627ac2c086e90bb625b412787b709c63354348862f048a3bb42d88d7b1096214441a8c650e1e0f2462d47b7872a1eda69ccd391def1d8c3c984a713513bd625389f29a733b9c1c88a370ec6129c3dbc9f313ae25b4278824f0f6d25267128daf12912fc669c8bf0986717b46194ef38d02368c37e8eef121d3bc637e8eef876a32ca776ce8f1d8a025c14f4eeb978e1ca41a882a3072a21e632d88789dbf0e546d74ed18c6e1a52767c34f06be25d473b892e9bcb056c2e38ec50be2379466d4acf814217945674da5929a36944ce4ec9872a0cfa762c4e312213afe5608b21031a)) (q (ReplayFast.packedGroup 6 0xa2c412869709aa12aa0afc15f0306280c13989c1054e25b433d83ab124a0e9c4d486e50d8e1c142858287131e099c2c989eb09de16042f38d190c0e29544fd86050e0219fc31b8e0b096a18a2133c15f04e6270415383a713520a1c4c782a312da093c1d589250722099c0c18a030dca1c1428587030a020b5c1ee82e91cba175422d43dd84e627041ee8bcd1e1605f41f743dd854625b41278a03124a1b9422e42d78e060e9c4d4896d049e0eac1c8872f11ee23cc14583db052e13cc34184690bd6058c01a84cf09a638bc2158bfb18f611bc673428782be09cc4e082a7074e26a44b6824f0306280c33d83ab124a0e4413386e50e4a1b1c382850b062e0df443c859313d613bc2c085e71b6e228444f8819107615542a98111050e0fbc0ed83dd19aa272c1e9837d062e0aa44a2867108ea03e416b82db0d620c0a23ac37d0a2e146423f847510d6364c0bf8a0887bb27ac492896d13ae18140598ace850f10644b68a03075624946db88a30fc20e9c4d4824f0cf60e4414583dd09e6301c143868308d2083404e818d062a13344fd868f0c3921e61be83170552280c4b6892510f20fbc0e28f0b0346275a43cc37d12da0a2c2798bcd02ee3012279c9251406275c6be8d5f183a36da153c26702be2abc133815b02be060c50186e50d8e1c14285892507460a9c4c784f30b2627ac27785810bce29347848d1889e7057c153898f0306280c49283a304ce09cc4e084f31e162f342f58f1d02fa25141f58357006a19665c28b430a83065455944f382be060c50186e5054e263c4b6824f054624941d1845d9afa116e6268db6854f057c47b88f304e6270418b837d1e2a0fa40ec8c7a854b3b8c266426782be060c50186e511ea23c413989c10d8e27cc27884f307220e9c1d589a912da24946778541049e36dc451889f0fba30bc5e38dbd0c3e169c2d0834313ae272c327845b08ba16c415382a51d1e3b1466a8767128a020414587c504ce375460344f382be060c50186e504e6270427989a90e6227cc50188f711e60dac0ac8c271b3638dc4928cef12da05840ae86691b6e00a444f8c2f0c3e36f44e589d719aa3b9427180351b321802279c15f13e613c40c18a030dca1c9413989c10d8e1c1428584f3131e0a8c2a081d51e3a251412683570cb2164c4f5858117c20e844b6465982be09cc4e0818314061b94279898f0d8e27cc278854103aa3c744a2835705461c944b683a10cf62c5c43c8801113e2f543a789fb12923bf22a0c2a313e6249467783a31be2169c32a86591a3113ce18b837d1e2a0fa414581c503aa25b44928cef0742093c6db8c07114a08343da8c7f02cd060e139815f0eea27020afca5302be1d740c1827313860eac493896f074e26ac38283910e461b1c28584f30b2627b4277854113220d641518d8d1002377c6fb83d913fa297633f86370d2515063ae896f124e13cc4f685810a1609cc4e1837d0a82273452e835b1cd1297633685b904e6270c4f6858109de1b1c39e88931032145c07c8d928a830df418b875d11f623fc23185c70a820d6c4a38e8f0c0a32222a0c37d062e1c142c988ff16e21c245cd854119aa0a7476a8a138dc237822a0c9ed124e276430285e5173113ce3ae87230d8e1ddc4c88359054636344018801100a31943f087b5113215042808543049e09cc36385c719ea2f342ea89d91b8219f40508d5f051206940638225025e074c3dc87a70fa2046c00684f317aa08523bbc5010e061cbc6bf45f38cfa11443bb4183872209cc36387050a161bf42f98d2f075a3ab43408c330b2626e427785810dd2284c0c1897c942724544ab89af01421cbc3918359054636345f188010b7221ec4d68bf11425060e4dc84ef122a255c4d780a1119a232c397850b030629744d6866d08a22a0c6f7893695071c8c1ad8d1117c622543558c2a94bb1cbc2e38bf11599060e4dc891512ae26bc050872f0b721cec4d68d39070e24dc70186970d2633ec55481831506144c5628d27158e107c6f9418385aa060c552826114b9380e127828b1abe1f7c5e3833e82bf294c3ae815f1e2205944d5415f8eba294c1398f131e22056c0af4d699c060fa25f0ca4d17c1057e0af89ed0dd2160427787050a16164c49387230d8e25bc1cf8a4d1ad226441518bdf1b1935a61be8f1517020a5c1ad894682bf09cc363892712de0e7c0af8bcd0b6205c478e8947178b0d6c7678d1082bf249c4b7839f049e142c4ec8f0313220d646c68803100a31943f087b51132357c1458bc502be15064e685b91ad1057e050839f0a02150c67a85d502be2ccc6e081a5021e04bc0638a8103a615043de4f03924e25bc4ec80a1073e0df478a82971896251c1ad8ab2978b0c840ec83ec94a71d741398a53178a3ab44e183a713553ab61d683b113292f161c8875d04e61b1c5e289c313ea25bc1278da106b20d6c4c88e6987a6251a6d0c5b5177e2014632877311323c625e2c39104e61b1c37e83ad12ae26ec12784f10b6a31242ea8e61178a212c42889371032319419f83431b1a0d3c15087e712f91f5e22b87d694a71d745298da102b23c444d54da184e61d7478987050a16368437e870313ea249c4f686011356164c2c085db1db20dac1b38b991cab251c1b189909b433c6c65989f5135616d43988ed906d6251c61383671322358444688471caa) (ReplayFast.packedGroup 6 0x13dc70f4a4f86ee250c1b18e051319223e1d4836b1c6e0db44ff8e1106ee250c47788ed14f229d42e9836318762634215c6e11c090d2e1a585e11ced0d2e3a58e1106ee250c6d289ff149e0d2c2d881771e4a22346b0898d0dc20aac16d8d15062e26fa1a5cda5149e0ddc4a189ff02ba05840ac842b06960d245a0898d1bc6223c1b083a7137d378e37088ef11da1b2c4f0810d05be08040148c3b1af7104c29f488f86ee250c4ff866f12461d2c2ce8731111d2d061bb894313fe19bc491874b0b3a1cc41b186cd111f2c7c4e48bf512d627543018b33111d293e3a5836b1af510ae1bb89431b4a27fc337816102ba23bc4768e37005210ac35b82ab131a0d8c3668e0f163e2722215c8ef11da05740b08e37005236941bb894313fe19bc0ac8e11069a09243328669085630ec36f84131bc6351a215c96b0cf61d2c393859d13c239bc5d38a4f0c0618045a0842b0dba2722792c8471136168c2d086550d4a1d3a708c96b1c2226fc1cc8e7782b2248a708c1591246384450083a512d538461c88e7706d6384273bc6651b45131622b84c486ef39dc1bb89fe9cef1ccc76c89bf06ea39dc68a4f238baa177c3ad89d49e4317547048e689af734544df45cb8b6235ec2d189e108a6172c4e44e178e5e385a78dc3a30bd21d3a78cc5d51b6e25aa78acf031e273bc44914f03873e25aa76bc3a112d5146658b82a30a3113962728e4a90b70aa442d4759875a1d62756c3ad1dad309e22f8c269ca71ca42ef8d8588ae3ab4401884d1b0a1ab42d347b388ae2fa43d98c2f178e169c3568c789aeb028472985df1ae9103633b840c8ab71ca42ad4efd83ca096a77dc15f13c9329e0d48dbe9853083461444c98d061322652c13d0192329a26fcca509bd15ee3148ec519aa3a3c06b857a9ddf2e9c0c98ad08c3b17dc30e4eeb8bbe397258ccb1912d53b560b289f09da30c5c1f74ecf849621aa75cc3a3067d3ab612787d69cdf16d44f04e698bb627a272eccc90b6a344a6f8cdf10b4d31ce6398dbc9b1f1c9433c845110ce200c4518d8f067538763e587f69c0734bc4f84ac78bb632f2507c1351d711876563861d141d35d642688251ae930a61458c289be70ebc659485b862e1172246c5d9091a216a6d6c6d31b5937be14b8ddf8c861a626d6c6810de231a26ccc5c7179917c623485f10b5d36561c08297187d35f614b827898d3190c7538cf10d2231a438c4d7980fe370a6b8c07702d132fe3688cbe9adf0c8c37b871a9aaf047c19083009a8b1b4420347ab88be105427185cd092d15de27c858b0aed0fe63d587d507f134e6036803a9a2b3bec4ff875f1401343e368874099eb15743614ce786f21d12670c45f09c6125a50cc3f11432302c42b46e3821a1b8c16f4cb989ea175c64248b9997222322b0ca5d0c6e22e2104c387021a1be41048d790826158266cc45310cd32e63938dac8e571cac687449b8dda126a644c5c71a8931fe3698ce084130e1c08686f9041209ec6bc8413011e0aba62fc5cf071a2eea62ec6371a01313605880d1038530f631b867f18be1a4c348829d09d5193627885b5039a1cf4326864f10f6212c5e0486f852e21ba613c4e309910e161c28cd8983b1a046a0486f987e1994437432986fa0ca2149c38103fe0a4a3f1cc6b0fc51ede37d83af0f6d301e127833a941f1bfc5074bfb86a20b0a582cbc7185e2c125f8c6df0c292f8634184cc97b319fc7684bcf882a32e2587c6831ae12c166ca85a6959f0a5c52e4acd8e5219ec12788668fdb1fb44004ac78bee3872562cd150e9d2abe2f185dd17b12aa663288a7100a1dcc27a85d90e9e19542d3451998ca229c40084f50bb2146443d4aa58eba278a507c42f0af918a634186288bc719e42ee874e893719e42f1874e84db09b433544658142283a048c09108ca126a541c0a10bd22b0a52ac4630b8e3222529c0a11ae9242e370890a949b093c4724a098d063baa39fc0170e7d0ca614b8c3f0cca0ca2437c381052e21bc34948e58676317439e487991fe1d7447b4329852e35041c0809909d20ca46678bcf07dd21be2e380991972184466747ed8fda0b0a39fc05d021d1b7666a84e3006a1332363c29718810ca6195832918f601a42748696839f166c2bc41cd9126223443d88471add01360e6804d039d18a627186908aab15544d4461d8242166a2f9cdd9010e126a2adc24f0be515563ae89aa8a33194c3a7451783aa3c72279c3791aad0a9e51b89ae84e70e7c43b41838e0239ba0afc15f1a0613cc0c186e504e6057c153899502b224544ab85e11b6e227c617861f187a26b2279c2a702be09cc2798385160a057c153827309e60e144d188e711ca0e9c3a3817107d20fac1908c7a89e726ec23ac165132911761d587e488b707541d583ea854f0a9c6e4815e87bb056c48a42a782be340c13989bb09e2060c372815f0d8e142c15385d1135a114c1ee838d07161cfc49b897d049a19c415182d7137a1c042ad42d78e4a0b5a1eec33502bd0b5e303867310dd0a9e68e815e8307057c681827313861bf4777815f04e6245478883911d5a255c0c189b9054e37244dd42a78dd213bc13986c70bb60a1c151826712f90a1e3948d851be220046ff85a684cf1b741c58742830709cc78889571d5a1bf40c189bb0bda31220c1c39104e624541278681146e26bc6de8b0f109a))) (q (q (ReplayFast.packedGroup 6 0x27fc35a8742885f0ebc50085dd13aa178449185d5041227a447788ed0dd627e4055c42f10da1a1c30e850508d602ac269445d890a11744f04485810231bc4ff445d810227fc1a587730c3e129c4e44209875e280404089ff06961dcc2ec820908ba250a104c3af1402176404089ff06961dcc1048485137d082604189a7075e28041cb808113fe1bb4394820904ce14644c64485890a272430f8ee113c11216040838513fd11961278d5f196a2efa22ec5cb0f21116e1c289c8875f02044ff83af08ae27543c689230db202044ff834b0ee628dc3a08e690b950ebe04089ff06961dcc77889231e420ebc2d3874109e21b6c4f043af810227fc1a587731e42172a104c26718de263436789e0810302044df825f1e26020c4d38081137e0e5412f820913920d54394834b0ee63c8473089e108b61cdc1d78943049a1eac4ea8ea10d522fb44b5445b86aa1ff45f343af8106269c04089bf04be08244e4872906961dcc2d887371d1e275422b85df0b4e1aa46c2896a84bf1ccc68a40818106269c1d78081131a116c491896b073e097a22dc3af010226340ea837707223c721d7c9430eea020c4d38a011dae0ebc2db89c91cde28043378083134e116c58b8bbd1319116e04189a7049a319445387ab13aa115c33c86a10bc50ebe5008083134e0d6c1a58773098a27541d7865508a6272466a828b12d60e8441788030ffa1f842ea8dc5013a336a1d7c66f06b609342d285a30d3a1ab43a688e486531aa434d86a30d562f8a040c081075e2724229866d0b6e0824500834b0ee6020c4d385a50d522c62040c59d065202044e443af8106269c1aa835b06b226fc4a183291319082604189a704120d541ad89bf075e250a104c5b708a60d2c3b9820908b6248a104c5b70cda020c4d3845d0b6e0d2c3b986cd0d9626344f08465041227a2232c72d0df613e46bf445d8e7a22345ed845d0d5a13d44f485f90df61d5c4b58391180d11762db845306961dcc2cf85d508ba27a437d83b50ead11761a58773041332e43c689d4810311cc39988ef11da08242e98080875f117449185b706961dcc1d789d519721edc4f443af875e2ed222ec45306961dcc6d589e118be27fc2db845b958e168c4f485d50bbe1bec62b89d4865323bc476832881030e1c4f086cb06961dcc239866d0b721cf451f888d08022e2420d8b8d0102116c4ea8bcd1b5627c222dc083134e03e62ad896a8103116c040866d0d9616e439e888d147e1b8404189a70e520d2c41c89e909de2ac42a4851b0a8a152c3c180f9173a2c6c150818905b6053473c445b8b7219b4370834b1072208c2d9848513e211444ea8bcd13d22ac42a2854b173a2c6c6f08e7886ef25ac12fc083134e363463288a707021dd4500825f0cda0a5c1bb89c913f2335443786eb13aa178c4f8425f87021dd45008083134e363463288a71132200c36683590e7a0a5c12f845b1245097e2d8825f13aa3a3c4e485b70b7227c44f084fb179a11a44f485af0dda3c6212fc67b0106269c12783810e5217a412f8f1b13e21a8c4378d8f1391100620186f8871317a42f389d5179a27a21bbc66f159e250a1a5c40113fe0ddc4df834b100a020c4d38389131a32344b5440186ee26fc04189a7100a0d5420087331a2a3c5419f44018106269c127896a86ff16dc39e437792d622944028083134e1dd4500867b07420ddc4f88c790106269c15086a705461d3c4c685d90bc20c5c4f4845d12450dde04189a70eea28041d0880506ee250c58b898d06fe20bc4ff43778106269c3ba8a01074219ec452829706ee1a9c151874f131a0c5c1bd83ef07ce0eac49185e90bce275478589e886ef020c4d3877514020e844028c7886bb0eac28b434b928625ac4028083134e0d4c7124347854636341ac86cd0fd9097e2f186a30fad04a62e6857a81073b54094837913fe0dc44c686cd069e0ddc4a1866f069628041ae81591246097c58f89c9068e020c4df87271c221cc45fa89d5166625ac2328bec84bf3c8c37d8e6882530ddc4a1835d069628040418bb713fe19bc70889bf04be28c40ac892302ba1c9c4b5828d17da2d9c4ea8d37006a3ad4636812907532acc5a1836d831a2c421aec34b0762280212fc37712860d741b0898d06e627fa041c08313920ddc4a1834b14020db44ff866f075223bc476815902ba05841b589231c6e00a4230856b04be02043aa81710b9a2784365888f131a0d8c70784111dd61ac435a849913aa100425a875a911f23bc47683a906d638dc230802908222f4424c868f07d51d560408411093915ae71b837711de23b42d88e6f1876103c36f853f021a383a12fc36b06da27fc1d48e1106ee250c12f856b06c62634155888f14f205cc3aa488f85560dac0bb8755862e0b6a2b5cb8302f629d212fc3a90d6232ca041c34b14020db44ff83a90b3a38441bb89430e6211cc2db815902ba05841b589230106223c610816d02f6026c32083e516d62d4c5c180631582097c0ca818d06c62d8c5d38b21131a0b14370856a81070d2c50083a906da27fc2db836b1c220ddc4a1808317060d8c4c686e11aee293c33286bb0ea9020e1bb894301060d2c50083a90b3a0db44ff85b706d638dc47688ef02c2114c23983b91c2205c40bb85d30a1630ec5708363149e1b844c64ae196862b8409a81d30f761e7408080fd1ac2) (ReplayFast.packedGroup 6 0x238c2ca854b1755077e02480450a02077a4f4c049008a063459284a5165127860c9818f152523be024804316b62a842528b589047180c47f8823116223fc47388db08b223bc4eacd1d11ed23be0248047008601143ae85b511de23846628ce311d222ec47180a118891166024804308b118a63148cd5048a1a0c76280d7186a0a7a16ec6e105b90f8e1f18c6c918b23142c249c9827a072a4dfc0391d61269e1f9843b0239263630786c292d712e4057471d8dee1c722b9c7030ae615e40938602895b1b5429d42cd82760b32253c4a70959257e60a81d292a304cc08c494b807201a412182450e31252601c80df011a090c38c49438c86029a491ce45060523ee01c8045194123ce36585b51a26354a476c0391b120faa465c6cd06b22932415c19303322bba01cc82b1196330c01c876311d900e601c88f291d70a8c6468e5117f520ae3ba882a81571b44055482b91f600e441588f291b31b845eb442f8cfe10ba469c36b1b3520ae661882a915f1b2c2ee8e5c91570e846c6488f8b6a1b2c3368d130c3d21fe379863d0e2d20ae399882a90e70e5c58b486f807a3422436c24d06a60cea422c47b1d9520e6360853e905f1ac435d853e867b0cf42d0482b81021d7447947ad8f5a36844468d8080731b6401c4823904617842f488d8904722ac2ee88ae8fff178447347ed9d96129441547e78fae257c1ca89508faf0e8c1ce894a8f6f306c290852f0d850846422858483c33af43e4404f83c2013c73840ff842203fa3c8c78701151dc61238dd28eb70f4464747558a961dfa395c15f13091be61238c088d5b127c77f46a78fb21e62350c35b0e791a1638580808caf0504755461d9b9e27ea2f8c14b0b31161e09781ca8b0b16140af85868b9706cc01a45b3826e08b4160830e80f3031c03c45a58192072a2b5c0d11d0515261308c228a37325c50141dd8476087a032c06500ce077228cc37b07dd145e13a88d289df00bc1168c8e85870a8c1ac82c2898b3bec04044ad9a2a270a253c8850101126e332869289330304242c1350391120e0af8aa48903057c4da447782be020222ec75f13c5116e3758aae8867009c10e843287a71ac435a83d288b32ec456884a51759115634180490086117c62a442f8c7a395a051c66f1d9d00de01b8e9a801b028c00681f68803092c63043d3808a01242be40a59a1a02921e5c76301010ebe1d18c7d1b6d0e26240847710cd068e1d281a286ef1bdc43f434b88be124c1fa84cc83431ffc0d043439c1a2faa18ac3950bbe1ecc22b824f1d42169c1e58de510990bfe3768aa885b71aec36083ab1aad097e17f81b50605083e67c84248227176427a8aa9160a0d0c44f86570e9d03e65e4882e810b0a8c36688e481071bb42f3874e810302044f880831b9227fa041c0f913d2020c51b8314810703e44f48085010227c408985c7075e248c4ea820f1402097c4df89c90cda25ac33c89c908a210bc04189a70e52093c61e89f90c0e2f0c440420f810227c407c8e3f13d103e604089f10226171c4e485c313c216c41d78923085e020c4d3820f13aa0b6c07c83590696263207cc66d0d96020c4d3873d065203e4446434b8cda0d2c4118083134e0d6c1aa8943137e100424184d518390b6e4ea84ef0cda1b2c04189a7069620e4500849b113e1dc439e834f06b20d6c4c6894305521f9a107c08113e2044c2e189e10b620ebc491842f0106269c1078a0105b626341518be485b7097c4df837d0dc2044c47788ed1bc20aa418b82db030231ec1f7431584be26fc04089f10226170c4f085b1075e248c2178083134e05f40b88bc51286116c14b8ed11319083e0408314810b02041d78923010a280410789e90bca275418ac6fd1c05083e2ea80851c122802042c5d5010227c408985c313c216c41d78923085e1cbc04189a70e96179c2f4825f13d227544df850108d23c2c736817b178a250c1bb82971e3a333c4c6808507dd044e1d78923010227c40898a010712083c0898a0112d619ec1d789230106269c127842f010227c43a788810d4e1bb44fc8c7913d2200c5e687e113aa357c1458a5c841f044c12f89bf075e248c4b58083134e10bc44f8bc71b1a20bc4c683d31285044e4b583af124610bc04089f106961ed422e89d5014237344f485e5034a02044f8845d13aa020c4d3896b06961ed41d789231b9a27a42f28be90cfa0284127842f0222083c40187e110be044c144420f8dfa020c4d3824f1b1a0cfc4c683551d5a26fa089c20d0cfa0ebc49180a10106269c127842f069631ac4758d5f044a031c18a89f9083e21cc10784af095a116422a844b02250c5633e83af1246028404189a7049e10bc04089f1069631ac3428c71062a0eb420c89bf095e12b4631845109aa250c64489c888d71bac3a7445d8be21aec701445b84be0ddc4df442f81063c0c4d343af8102056c4f840ab8b921d02040c0ab010227fc24289e106961dcc6d5845a841313c469640ab810227fc0558c6f13c102ae1d78a0108ba17744ea8083134e26fc1cb820913d202044ff87290a1613c421780ab071a0e2c4a1898d162e0a8c367880110f6181c4a489f881571174285842f075e28042ee89d50bc2248c2ea89bf09e2142c10489e9010227fc04189a70e5223bc476870312d602ac4fc860708d61cac4c682a30d9e2f7c646446b8102)) (q (ReplayFast.packedGroup 6 0x299e0c68a66936706340c98ad693630044092495f831e2a024adc95f0201256638284a68f4704dc3d1810092ab1b4c30a49539826264246fc5990b36150c285865d8f9236ec49944ef8e5a1cbc30042cb8dc20b2c36144d1827613ba213c54b11be1344213465588a6305a004c27f0011193e20780288c971b4c594462d8de618b20a6c14d01ba26fa2cfc5e10b6a1b2c62f859f109a1dcc3f08897114a1cf423586510c9626f4399874b094e0a144ab459f8bc2317c27885b50eba1b2c645859f0cba193c32a873d112a22343f0889b08d6020c4aa89b313620a144a949558e6626e44de874b19da129a4a9c95b12a62554676895898bf0e944ab4c1f8b6a398460f8d108073010c01c4c5d887a3a7a138c27103cb0794105400d826e0b040064c5581b23ada461c13d11853116069804302a226fa61ec0ef1a4930ee064819108fa161c3dc87bb0f4e22f47008e9296af2d5c7104c37829e16522d7c4fb08d2170c2d740238046007412d493f927e250261ac9670bb225a20ebc1d702a530b6224858894c7034403445bf8b7e249c4f685db13e929866168a6301922982616c0c501822b725d1c6eb100d1ab63a5849f0d5a180c5d14c23808a011c0b34c1d808e08ec0344c15837a180249fc5d9127d304e4c485d9130d16fe60985bf123d304e2f08ef28aef1bd42bb4bfb990e304a5fbcb3b165a0b0456d406780ce16525f7c6e1063a1c623adc22f0eb52fb612783a1067d2fa6151835106752f9e1d88ccc85bb0aa418e82dc97cb090412382dc8f03173c2918be50f02170c4fa8be917ce1e0427685cd0b6227344d589c30cda114c5de89910d9a0d6470f873c97d31e042e78a0297cf1e0429185cf11fe096446989c317cb32ac68a4be1888a04725edc37d17a51e063c0851d0d7633c404047818b86173c4fb852309f21b0427686b50b9a16c4372875d13d62f7c44289f313962f6c2298773114a2f844eb8aaf07221e044a28d8b13522ee44b64be1914a114c47b88850dca1ad43418be109ce3c243a7839117ca25143c0c6710f0227ec31b861497cb0e0478e82970d2607644df83e697c335044a286710f02382c4fd47818c0e19cc3c0824b12d92f7e2ec89f297b727cc65789ca97af162c0404bd18926105a099c133087e152c2c24bcf819613822d0c5e10b410fe636986c281ff0aa416c403b805a04d4063876c801308941fc87950076001c00480fe978b052c2968594836306c45534bbf8ec20202467c0b9119e27fa5dcc3a11b691c5e25c8ee88c5b1b4431e8cc11c4e18b4648871702a225225dbcc5d1879154e379842f0c7a106438b857f0aa52ed619181d507560fa2235c67308d50fee11a83fa8c7f139c725409b80ea026a10dc21b0c7e3c1a5d5c245046e32c25cfc72719b12d965b28b9e971b190c3484b898c9e167a5b1c6431ac52d6e0758d5896b31e8407d4039807232025a0c0391b592ca601c8c68961f00e45874a5580722952237c03908dd2c9601c8cf2963f00e46c44b19807233da4aec03912b90e0e01c8382962700e461b41038072040a157c039055d090e01c8242960b00e4720408d8072023257dc0391c552b9e01c8dd684b300e412c4ae180722c4a282c0390a092b5601c8afa959f00e45dc4acb807230b2192c039064922d601c88b4959300e463d446180721182563c03918752ac601c8bf6955300e45f74029807200a2034c03900d10cce01c83328eab04cc3aa448d8cf61232552c6bd0e350ae63968eda856f00e435f82b9056e094c5874a938072319a541c493040a3a1253cc44919491936391864c8dbb117c36e42098e4e0822465c2a31195161e0608586810b0d6404240a38e46028a089c6ed022511961cf84648f670e7c3d94a4f8d963baa246c6ed0919286636f8a18949b1b2c72e46678cce346a3ebc3a50fad0b0e36682c28d4319bc35046ad8e961ab2500c6791e35139622f84e481f704b407d43e3829a0f8a4b5c0d312d527fe05c8d3893f31b846a449f18dc234ea16cc6e105b10b7e37082de91df13e447741a9835238c2163c6b30d6a1ac429782c686d305240a5871e84ef0a5c1b482768dbb1a0c36e4287873e0a1a2f9c1bb0be5073639381cc85af1bac16b49e98d9636824eac6831dc922061d28a829047171c5e747418072091445a40fb81ca03ea36dc60f0af3189c56a40938072105427f8c3b08c2024c24e44818ec21202162c04300920b1426585790c0211a45f045798db60b145e688ff0086012426585d500ba011447388d50d061d042db85788e831bfc4748453116222ec1d28d73110115e62bc88f68dff1bfc31646db88aa0b122e0c4f90b1612b20e7c6d100ba012402281ce8af3343c3a081cf8d621ad436d81ce858b0b1447f43f1809201142808578858b208c46d83f10c0a140416288e111de170404048ef809201142c585798dea15e22e0c75d13a90b1628083f10e5e012400c804500be11dc37a85790b821b4c73a8c0b0c86250c04c820b058a1c622e0c50b0036116620b8caa87e322c42f4845913d223bc1f889f1014222ea1f8c5c107e223dc0b6816f11aa1cec53b847d172927a62f4805b00920054021804513d22b2c54980c9025e27c428583f111aa11f452f809b02f205cc0b28c5f15722b9c46388f712660d544af49f180860114549804915920174470847703be) (ReplayFast.packedGroup 6 0x1f8c2574329840e05bc65288190c9a0d3c501892713b227344d586cb196a19b41ca83290e7a22342ad896e82df081c0b2816f1032081c3268c8b0baa157c2178d0d0ebe0e744d489fb08d6227c5e38daf0eee263a2e3c2a107f105be103816519aa2764326820708c620641e3834f191617542b185c70be605bc4d58927076e25bc41583d71b81206610385010e5e19341e3858b0dea0d3c4e189c1122a1b2c40c8b3d135a329433689af0e7a114444a8913132a0ac41fc491387460ca4566895690330f1c32689151386081c1a78cd5135e17a423a83a3103231944538cc108d626f240ccbed12ad13563318696840f19341e3858b040e206426a837919f1135610383790b160f1c32682071032344c2c583c70c9a081c40c834f1a1234342f0839d09aa1d7c4eb8ced19aa27ec4e588278ce61bac56244d5869e0f1c326858b040e20646848d0d073a178422b875f1226190c660869913f613543758827014225a2489c39d0ebe13c455786eb13f610bc4b684191ae920664f2834f06f227d42bf84f11406249c36585b51032276466a8cf2903316d436584f10bbe321440c884a840f19342c5834f19fa081c660899f13ba246c5d189de8593244c4c98ba3136d081e67e864d078e162c37a82c9040d2e8e3398ba2840f081c689c9f318e71d7c4dd42078b1e0d3c68482071a1a1d7c4d48c73112134363af89249a1327042cf8914932f0e8c4cb4cfd8b1627942c586f5059219341e3834f1386280c4d5892713ea1eb636585b5072a1eb267cc58b19ef11744da4ae9990224dc33789c08c9b05643a6864c8593343c1c685d1059119363268ae90b1611742c589e495d3056c32683c70b1e2ba467b82078ebe23dc4eb86831286190c103869509ce01a267bcae90c9a33dc3af89f299ef177467c85b50c8626a467b889f178e25a46468aab131d33e62ee8f0f0ee6229467bc75f198226a44fd839708d5081e52a820695d3163c37a834f0afe280c4fa86cb0b6a13c45748cf3939a19b439e8ce39126206640c8515080632aa574c8ff0c861a6427480690da62ba23f7c32f00d11936326874d82fa343a326cce3078e162c0ad89b50afe0d3c4e089bb0d9616d4278864d070e24dc6888893103238cc3f7464d89e227042da86cb132a0d3c4be82a3198226f4375864d0e9a2f8a671c3c713851fbe37a8127063a1fbc5554cd997922ee2164c2390da62ba41644ccf8bde077a16bc67108a613c416b4cc38cf219c41268b171b1e31943518cfc996b16e44e64ca582fa2f32164c9430da632ac1648d329943267c4ce89310cde22ba54fc043153d325e0a78c6c991714042318e6c92931bd42c7894895bf2b7c6458b2b031a2b420f0c43d03c10fce1f9843b084932463dd8498984f1ee43dd87a7117a380408c4af393ae2494501888112d91fb621e87ec951b2a345794c138186304a583c7271b0d294e2ef8a528c7f1a0c31f4a958446372a3d9c5df0f6528663978a1880171c5400541d184460742544c683184d29563238b068fdb03143f649ef870e2952415c9ef10562a240c78a94991706440ca8a9096273bbc5af4a69924a247c2da891a933327342dc89e48fcf132c53484cf00922c4a3ebc7e70fae0e7c1cc89989903317c4e189af0bba26ea103c207071d31f647088f70b6a239a63dcd31083615f2638c6b11df12ff6040848109891fbe15487ee95a725a44b24a699976132a2c1ca6915a507a65fe81e90b0525a64b485b512d931ae0b38c1d195924fe49f894698cf1b7c6d84205840a135a62ec15902ca1802583c205014d2bbe4d185b71351296e0698d168947128c62e41b983722cca52cc49103111d463a88aee9367296452d48f388a623ca3a8c9b31b662c1a1a4c72d0ea21b0c1a48d78961b079433542eb92660bac586496192da25a42db896098bf27044d789bb149a26d2326c6cb0c9929660638a58988724dc1b1897c8e931b443a4428789ea0a1a4a5c0d712952ec61178c5296bb09046944af7819e3a2a54fc0d112950b261648d288c2b189c181448f95ee066454f427188be310a098c6170c2a09c42474009826200222e9c5a90ba52c9e5d88191164d2cf64d689c10b7226d2531c1fd00511e461228a6281db1e440764b2f84de19aa237cac708dd20e61268b5c88df1b7c6bd802880270c04237840f10710046009801102d12bfe09a8c5295bb2b7459e82c1165d000623f800085d724cc1758afe97b700846ee4aad922e2ab448f48398d6e20e2556c5b712491df627f84fb1105119e26584670869161e01880c91559002e0a88e98800b06442c34001800a0004018877d0f1211fc74b800b1a3d2bb663389c080031e24000407f80fe00a2556c443191d2a2e3e381f694db011c11b806894d30b0457646bd94da29a2330caad031e2a2a30ccbdb0d7a3592168c6e10cc20b4430c4bef88860472531c04314c529ae58984cc94b7296c54a80b914d52aae37b8bee936706340c88aaa92b704d44ad495f9366257c53e4b37821a317c6a54aef952a2bbc0cd8b3694b7030405d8a5a98d311cc76547ef860618e43f74c67935a16dc4dd49b181b226c2631c3ef029e076c0344c6184022b1a62fc23f05bd2b660238ad8982709840454b29863a129a52cc0bd018629621fec3fd0a7d1d5601e875495b30abc01481e305bd2b5e0ca818d15b1))))) (q (q (q (ReplayFast.packedGroup 6 0xedc30283a304de12f42538b4315662cf40c685ab095a2a9c588464982b60732197c9c1132a14241ad89370a9a26d459e847702b63a3c644832f0c0a27ba31ac3310fdd0cbe198832f0aa518a6324832f0e3d154e2748068877708c431a4369879e0eec5a9426f89c62fd4762866504de1a5a15bc72f188d07361b481cd056e31745ce83c982b216fa15bc369039a0adc1e484a70aa60f3c62e8b5e8aa7270449b8363091b360c4be43c9948e24fc1b08a26856f154c1b481cd13ee129c15b8bfb0bfa295c5af83cf137226ec4e189c1135a26bc65e84f50dda1cd44258aaf10f60e441508d3c856f0adc1938d3d072212341e783c9064a2cfa246c9b91376270c24689568beb036404d455386d207344fb862917f617f45af8a57173a0f3c4d789b91376270c4e08cb908ae19e437684f50e721cd4426884b155e219c43d8391049235721b4c55306d2146c3af8aec86d3154c39e81cd0e261cdc31483690a1616d42fa8c5e86d30734389873d0c5217f45cc8b49094e1c1423988b3172a13a43f189b9135e0da470a89bd086e107c5c743699882026414a868f06d206223f1cb49094e0f541928b748e2718a45fd45538e26271c0e6873d13d627cc25386d51396114c62e84a71406176427a89c116920f142a94713940627ac4f985d90dda13d44e0873d039a18a42fe89d71692115c1e287128e7b1cec4f589f31382280c27a8bdf0e7a271c4e58453094e0eec36a85538b4e1bb44258773107622942a9846b13f51cf64f58a030dda2f7c4f984f5138207341dd862913ae1c9622b87139092178a357c6f719e115366a8810d0d8213fc27e818905be01c453141cd839a360c25341cd8e261c9451f81cd08161c4c51f81cd172e2d1c1ea83c516e62e0c1748b1b0a9a27ac4f9884f140515363af85f513da264427a854d05461b345f141cd93ee26e44dd8995138627044be8a470dda13d415186cd0d5e07343b98b890e791c9625387250fc6102e20589aa8fc71f8c4f5898f13e6280c151839702251f8e3af85f50a3616d43efcdf513c91c964dd89c115da16d46fa89b48e27129c37fcd830a1117d63af89f48ab729944d545098a12134c4ca835912f914264d4898f06a22702269c35506be25d2241c915121e0d54492445b8eba249220ccaa103322be21f0c76312490e3e577899a869313ac2308e6a80ff240c5ed80ef00fd0c1624189e485930b240c7818d15810b26590819315210a9634184d2840f031c0608a7282df052c296859a815711dc4f14011802202ac008820702ca05ba103c5ed0f1505be2c7816f054a081c37f8294854b163c0b7820700221ddc1c7420787be0f646118ac8802300441bc80110b160dac10388e1136a117413acb4113c9081e008836b040e23dc4668be704e9081e0b7858f00221bd414a834900220dac2bf82c91a2615fc10382c900220dac1a78d090ebe0d3c0b78011040e0dac2bf82c91a121cc44a2892519de0e74182868319da27ec3758673158a272c4ea84e308be157c1524305924a0e7467789d70ab627ec23588a30fc2279c4b642c9869e27d4501894709e216d43658ce31a21081e0ac80118e9a0f84182855902de163c2c586f5069e004465985f50722081c47b88c71162239c47088db13d21944527420799660f6414a820680230f84182855f085e05bc2c7858b069e004420c89dd13ca278c3af82c888330c141f086030baa0d3c20c88f711ce115444788d48833163c0b7830507c20044301855f0ab20a541c786e10d06163c37a823912922a7c53586c288171d7c4d443e18e9a0c142fc85f702de163c2c5834f07c2279447082fd13c62b243af8c8087c30c142fc85f702de0d3c1f088f711fe239c46d88af0ebe19bc4668297116d0f862c7816f15920a541c786e1060a156437a823908150c163a686f5189205bc2c7858b07c2004422d83050831116e00a801702d10c162c7816f07c2004422d85b10609116e1f0858f02de0044389834f0b161bd4624858f02de0a540088ae9071e1b8454f85f3076e14243af8af287c31bd4624816f0b1e162c1f0845b0831087610e802888b7163c0b783e10dea31240be830508b61bfc389c6830472163c37a8295071e1b8454f89490fcd0c162c7858b0dea31f44e38295071e1b844a4894b0609116e37a8c4908b61bfe47b864d91fe171e3af88cc88b71bd4624816f0b1e162c1a78295071e2ba42f985090b8e0e5c3af89f309e227ec22d89d6860b0c145c645f38c7a2aaa2e3c8c7134626a414a8ca08a1326ac4fa88ff140627f44ec8295128e093433788b91a210f861f083d90a122b222adc58f0dea2eac33f86ff1526389a008c29d0536004214ac295053201a21a4c345196505be0b7878b0ab21bd4659868118661e5c34987130691081e215838e82df081c055816f078e162c20cccf713c905be10380ab02dd0ca65e4846a82df081c326881902de3294194855b0ebe272c49289d70bd219e41ce84510e4a0dd44a2867112da028412589e708321f7c4fd860710d5156e103832902de329440c864d069e280c49389d9139a1b2c65a866d0e7a22543f084af06ea251a257c9e712dd0ca6103816f194a2064280872f0c9a0d3c1948d0d073a1d7c37a89cb1352275c4b684510bd219e412780a1083227ec235889f178e171c6034419998a10bc10684190512) (q (ReplayFast.packedGroup 6 0xeac78b407d840e01f42a6810317b6253a03ec207120616fc00981c706d219241908099031203a40b4846100fa127461886d30c223062190c9c7173a2ecc262833306420e5c4418aeb01de14445958ba90a96106c5d64369840e0da40e3439781d235c42464369852e1b7c1b4420782b6081a190c9eb13420d644c34207838e081c1e3864885270a5c2dc42078026071c1dc84fb1a0a11a414982c91ba2137c5cc8b49027a1b7c695853b1a4e05cc5538109171e2b241038b1d108204ca164c9d113da249c2f289d88527341414b82931631004e3a38012856f212c2d341cd8592123c75f4013839a18040e383ab02b20adc0c585fd002612bc19083ab02b2127c0c583b903120fac14d83e9062e12b426f8b97168e29e45c9432182e60fa418b832309be11dc58d8e0715c50ade0e381cd029218020f4c96f0eba25b20e6c15b0c0a0e5c0e68ec509c607a20e6c39702b618142d581cd02ca1cbc00985d50642137c5a38b97093e071c1dc82b701020c8c18f83ef17262c7c01a8a79154e2ada1cbc15b0c0a127c0e681c702ca004c1dc8dd109be2e5c5a3813d072e11cc2718b93019232a426c4397839a071c0b28dd102b6004c2ea887d01020ade26f825b0d7e1b143ae89ab139a251c493896f054619b4126839f11c907360e3815b0c0a0adc1cb8251010211dc58281cd06090e5e341831f1a8105261d58f1c8027004c0a485fd072e3b144e343e5934626a42da899e872f31740098149038e062408685fd0c023b141a5c51b12c209be1a3875d176a02020a4c72f0b5609bc0a483219afe1bdc324414984de056c3028013031216b462e85d5038e05240ad8ec50c09052634180e9021e05240318aa704b6345c1f789990eba020418f8edd0dee133438d84350d6e009c491426f8026056c3028ec5002609bc0c481091592071a13ece9d07dd09be0ad827d0c0a1a0c0e3826f0d2d09f6009827d0a9a071c14b832107dd09f6009818901d231740e3834b182a09f46b443479352263c50182a307421ae213ec29704fa0e5c1f281ef0a360e3c3338961060e0a8c1d083470d710d2e00981c708be0a5c1a544bb874a0e8c4a6434b831203a408781490695117e0ad845f0c09096e49289eb1352263c501896d0dda096a22fc2b704a20734582432f8dee2eba009c07102e60cbc25d86010bfa305425781bb0026271c22f868319c2133470581148027193c0e3836511da025c14780128d7f263c3ae89908c9f193c0e346b993e6044c4f54667931e26242db89828c9f1a0c6a044bb865e12ec0f444df8c9e137c1b18c948c9f263c4ba835b125d137e4a28357135107a60ad86050b5a1cbc62e8071038e1a0c6a084df012e07a226fc68309be193a32cc4770156267c1ad893c8c9f16e4324c0810beb11dc18245b986460fba262c90f124a0d6448644bb82e6056c62e86df06d90cbe0e3832f182a13141f4433393c6267c1ac8984865f056c30283330e5e03640e384e309760cba26fc0d7165e085a262c0d9051d0c0635c86bf060112ee14b85f4895f06dc30044ad89ce302224bc28f07d106d60da80ef074e220a246c18b154e2b7a241c12f0391102e5ec811481db03040764321831203a419043dd865601a21d7c3a118f10e5e6ad8c3f093a0954128864e86d30da41b6c77d0a750da60b980e904f209540b4434b87de071a199c4bb0c090cbe14783ee864306243f4827c85b3036410b425b85460eba0f4cbf50d06125c037807504b6199c1a588870c6e07a4358861683f707ec16c40758cd601d477e431f89ce0ccc38f82ad8d1e0fba147c321063e01a2137c3ef02b618142738acf063e30220e6c6df082634aa0e3c1c7177607343a480810ec213120e6c9b50e9211da0e3c1cd02ca1924137840b038e09bc14783b71dea2e0a147c1c704de0edc1b441c78c9209bc205826f038e09266868926838f0a3c0e3826f039a09243af8947072a350c40187e1055a12bc4ec42ad8e5e16bc4f28a091969092613781c7055a27ac50189450bce0922147c26f0816071c156826f051e32741378395055a071c147875f128e0edc4b78b43051a2d9c69b80351cf20db4559428f8baa2514124c24d065d071e156826f039a071c58c801f04a20adc1db80b5049226ac4ce890f11022532124c249124e0e5c4e88b8484930e5432c41c7855a09bc0e6872f0baa18141db84691872092412885ab065e1d7c4938e8f160a0f2c3eb8b43038e0a3c3af8998851f2e0428586d5095a042463a8aa702e62df45888a75087e0a542a5802b0eaa2d9c1478966865f27ac4d48a03124a25b43768cd91d910ab60e6815b04de2a7428481cd09060cbc1568b190a9a07f41288c3107b90ab654e8b19003e0ab40fe81ed04a234d416c82b718b20b9c579432f8c0a175439785ab0dc23a3c2a683dd065e02aa1eec355133e16e44cd432f93d626a4501896d0dda0ebc15086f70d8509be0e6826f065e056c4e18995122a0e8c1db8b82865f27044ca850906b624dc2a689b50dfe11da137c1cd065e09bc0ad89c31372265448a83a30bce0edc5c2426f839a175413783dd126e26544e184a70746137c58b848c89bf26e43768c65114e36dc4ab426f839a0cbc4e189950c9224541db860504de0e8c24f8b4317022dfc09e80c90892137c0e947138eba0202137c1cd065e270c4ca872f122a) (ReplayFast.packedGroup 6 0x42c0a941ed95b207b203ec07d14fd138635b8aa483af04840eb444b88961382081c10308350fde24383f68a730c8c63544d9802231fa267c13d1189133606481d2884f10fc213400d845a0032121c0df0485132e75d8718876717fc1d985fc80eb3b1c03a44c5981a03fc0b387011c8d0e5e69f8396895b13bc25644af958e14ea1bdc37b094d12b63008c470c090956341866b09661a5a00ec01f002a007412a8b0e87c324541f08080892f020430689e2891f19b4042448d88d21c2c5bb44698e121c1c5b84467845e08ac5b043218d620c820f4c1e9010110ce4188bce869b004438d41bd837a0d320eec43303b9117e249841a88b72514389894688731a0c34b443590f202020eec62703b9075e2c681d6885b185438e44118aca32ea0e1c1270756070a207c26103e9102e2c7806887fb18e44aa43e588222d3a1eec08102be25921e4c72b01010ebe224877e872f13ec29d438f84822c3219bc05f00ba0cdc611436d8cfe18b21b4c32519ae33a4034434b95920f9a152c04300920a921a4c6070cee2e7a10ec70103063a44216821c868f092c22b8727068e1a943548bc30bc50d1e22b8727190a2abc42686a318550996146824b04c90d063378c2a86671b545638d9e8653190c55542cd8f720b32190c6bb0a790c7e23b89b485b31a1c3154207882a1b7c6a341138546044a0dac1b5040e3bd478242b78742336443b42778ebe265212dc41515c102f65dc8bc9075d002605e8008840f265464f89c2838f198c34841b592de270c1c989aa826710d408a83fc8207081455440e98c8a01a2025c683099e012c31e846681571bdc6bf40978dee1c6c35b8302811738a434a407d95ae2a12009c74700fa004c0b283c8802701f40e3816500260ee40ac8097173a2d7c5d9813d015603a4239813302e62a9c53d8b2b0182074c3dd88bd1d96022c568825d04c6040c5b6818f0ad62e9a099cb9d02b2062404c810300de06d2055c15901562a9c086832f0c9102ae1558b5f02b206245e980ab0c9103a65d98b5f027a05840ac83b9040e05cc5538a7b165603040e987bb0f7a22f44808133175a2a9c53d8b5f173a03a4081848d006a2fcc5b6840b164e098c7328ba8836b2b7c0da8b12840f06245ce815900de3b6408188ed036a2b7a055caeb176604f45ce83b90a1601bc56880bb12b6074c15f87bb16f61e7461e89331655025e0e380970156043415b40b594e2299c52f40ab838e004c03e816502b2025c0b98aa704b609dc05588d11b3502ae0e3801300fa05940ac809702e62a9c12d827709d202ac4938a6908b6042457d8080815701f40ac8161038e004c0b2809702e62a9c12d82771d8a02d4546820718020cbc055420784b601f40ac8097154e004c0b081c702ca05cc13b8ec5016a2a3418f84e902ba042457d8081040e12741a4844f05b238da18fce5514050b661c889630dca1d3c44f8c2f0e7627ac71689f284ef0ee428d8aad0cce09dc16c836317322d2453b8b1d151a04f4060818f03a62e143df8e83037215ac40980d3093e2da443a8b9485b327ac4e589f30dda13d422985a70ee622946db896084ef25144a085b7127109be5618b23031a2d5212dc09702e601f40e380e984a635f204bc07d02b2071c0b2801307720624074809717322d24572850f1db2096c5ca80d905b2124c29c8a6913b609bc0da849684df2c74546854b016612e45c7425b827a0324224895b03a62c543dd87bd0f3a24044998c2d163a0c2c61e8b7481d301f40b081c7055623645e980810bea31846a84097831201f40ac8165012e03a4600826f13c6280c4f586ed13e6040c5698db7113e30bc6de825b13ad09be1b189890b6a2612055c47701560d8c4c2425b802601bc66d89c681d301f404b818902c205740e380130a7203a4103c40f0052095c6cd4103924a241c1b1890c81d3056403781610a7204940b2851b155a199c6108961074a102c1d384cb0d5a2bcc1b1893a812f062403e81c702ca02644e38539012e315413b82970c221a6204bc07d038e0574129873104ee07fc587407d840e01f408181c704b603a4137847680fb040c0e3807d012e0ade1378648812f354408686c10312352c59b809707b901f6081807d040e004c0e3825b138e2e7432c826f865a18641f781071591096e3708d51021a1b041b682df02ae3182081c2070026071c18f810317f63384544811504b61eac324410380fa137c1038013038e0ee45ce8b490206062c02687c110e20adc32487050eca09bc56942b7838e0ee403e84df00262d24081818b009a1ef448087bb10a62e6409e8b9d063e11cc10389f70a1616f42dd8321056e0204649858904b62e2c21f8115171d0ade26f8a410d8a1d744f689ab13b2264427a86e908ae0a8c43d82b68643127c2718a791729040e03e84df00262e7410381c717b60c840818c010c9229a41f2824d04b6187421c8b8f1c860e8c1948eb884b70c8c76e410389be2ccc0818ab9124e2764050896e8207040c12d432180fa137c0098a4314120c7e03e84df040e004c0e383210ab6254c49f82a3049a0d046328899063e3584513431f80fa081c0e380130642146c61a8bfb0d060d1c3ae80810c860c7c348432189be2e7428d838f0cce0a8c1a58b9d071e271c55683a30d72040e3ae887d010103a64ed89e50bb2277203ec07d038e))) (q (q (ReplayFast.packedGroup 6 0xe94235866f04962aec55e88a3094225da162c335058a0e2c1d683e0891b16dc5f5438b858a1a045c642c5866a0e2c47f875f119a22ec6f788b70cde12341d588c707220b142d886f7008e232c460448d8ebe2334022832e87f31ccc21a4335866a23da1b6c74d1c45011e023804506d90d26125834887c302043b188cc871b1d2c1c5c435066b31bc133801900360cd468e86d9071a17446b6436d863a123219ec6df1a990cce280872f0dea0fe2157ca89022a173467041fb803e0abc31a81fa810719ec041432d97ba3a2a184c4f106290b5e7608aa684af031c3ad42498492243c12b83091c46343c1b6838b071a173c2e885c9124224344838275067a245c48f82a30d9e093416b89268613095c16ecc6f06f103c637086f10e5a33343c5831d05522aac6c180f118160c0c16e859484af095c4928eb3078e136212bc9250eea1362124c161065a22c4124836b11a6095c3a283330eea3aca124c91507c20c245f3824887c30cb467383e089b3245439988b107c21d7c5a08926865b0cb44588b4106f10cb61bc8309124a059448f892704ea1cc439984d909b6245419684f3122e1b1c4838c1f0baa282477f44f38cda23ca196c73309b2249c26d8915065a24341b18ed9120d0cb61bc873309b2249c26d891511620cb226dc3791c46343226cc92506d6245464e8be706f112fe3418e48892f0b3c71c448b82962a9c0738c1b181e15746bf448188fa136c3cf80fc88bb14c476643e580ee2fca1eec4b51a4d0b1e0738aa705de0b941638cf486d31b5437b836887070dd41c1825303fe30c21c1c09907062fe4620815d02c200a434683e4879304342c942878bb60a1a1bcc08106bb057c13a435199ba3a921a5c0eb0fd2185a1a0c72306810cf613a833d02be02046a2890f122a0d2c1c5838d121a241c1ae83510baa347426c8c770b92247448c85d7123d0d761c9890886a309340af8081197e245c6a2891517d220143b98d1d0c3e172448f434b82be388c040433d82be0c2404042758512279413a899f07620a244f28275133e13cc17ec28913ca09d44cf8be7092e09d44cf828913ca0dac5a542898512246c13a8159133d0a2614489b508ba09d46d2899e851309d44cf8cff13c60a244c288e10eba0cb4040428991c209d44cf816513ba17844f18965074a19ec3a58289138e1b1c49e864905fa020c23589db13be0e9c191834b1db90bf64b2824b05fa228c3f0828513be2c1c4e7868309c62e32144c5e112ca0e9413a899f1e4a22346b08ed9127909d619e89e50d021cb413a89850dc20ce41bc82890df630cc6bc428985120d741a8873304ea261424b83859a16341c6c14379867a3bc44f2435d867a1dd44f2435184ea26141be835105120cf44f2873304ea261415486fd0d021cb437088e1092e3bc46c18cd70ea618f418e80111d2a2f74034830305bb052c1fd82dc86a30a243998351092e09d41be898486a309d45558984867b0a2464c88e104ea261419e832d86fa0cb43708d8319ae284c5648c62867b1d2c14487330c910a264f1827504ce261213ac27509160a243998649078e09d2144c77504eb26d439482fd04ea0a244f2833d127a21cc1268c6506a2343c1b689df0c0e19cc65f85c90cbe271422989dc86a309d41448bfc867b09d4144837884eb26d447089e30ebe09d424b4289936a3bc4144808112360e5419e89cf06a227742ef84571b5e20143b989d30b450d464da8ef10512246c1ae88030fc2020419e89cf12ca279c1a8435d872a2c5c1a8c5c512790cf636482a3146e276c3748a3713b61bf46978c5712ca27742ea82868513246c1ca835105461bc414489cf18ee28dc69785d513b6277427a833d0b62343a144c91b0da20a24401872905fa32fc4e2845106da277c4bb824f12c90a261ca8b17051224f2182c6f51c2d087666788b08293052404085ef0bf217544fa821d13860c141ae838518de27921c2c991197e273430f885118ca12fa1aec5f9043a0c144c885d50bde17dc0a489f50102280c1ae85b10b6a279427c8bd70daa348c2b9887f05c10d765018081138627d44ec8339036a25bc64688cb100a19b43b989cd19921f7a182c1490652020210ec5ef0bf227d42fb89d9029202042ea8d45140608744f285b519921dcc44b8d4514061b2c350894707560c8c0ea838107d108760a48ce5010105260a485d50bf217dc637815f0e0a27944e7848110b60eac1e481d5070a3c744e2893d07ba0d5c1d08cc28293057c2fc8305029208742fc85d509ee1c141ae84a689ef1b94382833909be1d744c782b703d1052610e85f70bde17e44ec8a0313ea2644151835912b205245db89fc8293075450184ab0292251a255c6750c0e115c337883888cb18dc6588e390c2d087638285f910b6129a0c1c183009208721bcc38d1c462ff2184c3791c450a261c68742834b177c22b867d01420c24127839f08ca1ecc4018805182e031c3f088250f6a13dc1448a5309560694112843d025e21ba2dcc2a91b0633442ca45ad8dea1b5427c86c28b4f19fc6588c290d25167e1d185e1104d0d2e008858f0695162635389fe868f19e41a3456581d21a422adc55b12f60d84496455b86c60d7c49a454d9a620fe228cc2970a3114f63af859e84fb09f41f5453b83262c2a246c2a9060511a6234848d1735054e1ce89968217) (ReplayFast.packedGroup 6 0x204440587a51152000c0d9877901762832097c4470876291451a81330c4e097a003c101031603bc50e850b00aa28540a2860b0c12181c17482ed1462289400582150fa61f543ce88110f2a22a408e800700a206cc7438a0c8017014c304822100ae0894114811d14522914408828900161eec51c83b9099904062858055142a014c30586090c0e0aec6c882ed144a04043cd87a10fa2205410a8057023903be2858055142a014c502860b057a291412c8a2901de202c0978a330a56147c3088de905e628842338a2b14620b040fb8e1d111103be15e8a450a16015450a8a050f4a1f3c32b855d01de28cc29586111bd228840068a2a81df03bc0d38b51146a195c2a186090c0e04bc21d820e857b0b1c28582d7146604bc407881b05790b5e502860b0c0e14ac28f8de9145608cc165c215144a0bd417d86c2858f142c02a8a15140a1f4c3ed879d0f8e2044410812f146614ac28f8de9145600345108611148a0af632b813b8c12181c2a18567146a11042124139844a08a45148259148904be0a28609023a2fbc4d38447147228d452280dd0ace081c69f405580aa04bc09ac16b1439015602a8a2b028a28141108227045a289451082fb026a0b2c00c85210aba2f72097c0551456039c0298a050c161824303812f1836142c29785210a5a0bcc5198a31077e04d451282150fa61f4440887b9023a269c0288a350392062c5a8413585ea0bec3db412f828a28143058607025e1f4410a8a2505f635fc086855d0b2904be02a80ff0dc20aec515814500a628143f887b9061e0f441df8a29146208f414482f31472157406482d680ab281416382e905ca0bb417781270f6e0af41e44053940a182c303805300aa287409a813d027604bc50a8a3b1456285c17282ed05de1edc5128dfb025904de3038630825b182c096405580aa28ec09c846c825b0aec167813680ab01540968a1688df05fc503412d825a11b60b58a14826f07dc5104055834e03bc02a80530256281430586090c0e38845a88c0f0a86157451a8d7f084a207c3ec8215144a0bb417a8a2b0f6e04dc50a446192be2b6a22cc39912dd11563c385a4889f143c4994435873e115c2ef8e530d521a6c35186ab1be1003e0078e5e8827176c716440b8c861a52203c6b11bd90fe60a08c6c84f72ffc1fd827a87e31c0c6bf43e1885e1bcc31e86e110fe1c642af806717ba0cc455443d3996e053424d42fd82be0bf208bc12f117e045a1d0c357056d006e209801a871b227420041fb87a22ec200ac01503f50e0e00a838286d300541b4438b802a1592121c0150485053600a814c866f00542574335802a102a12dc01504b503a600a80e880270054009432f802a154a147c015051d01fe00a807e852b005414a4325802a11ba162c0150c950a9600a8c62852700543b84093802a024a144c0151525096600a8740849700544df421d802a1be2103c0151945077e00a8b40839f005448541c3802a11b20d1c015164905a600a8e7c811b005404640f9802a2b9a058c01504b101a600a8dd280bf0054282405d802a2b5202dc0151595012600a8324808f005445a4045802a2b22021c01508c100a600a8ac6803700540144019802a01a200bc1911535005600a88e30032006c47385d909ea005c10e88e90ce6181c376805f1a8a23dc022832f0646011c4638c2311820eac3668d190491006e02f80171a8a087400a801911ee238c474815b0492179c0b288c7074611ac44f8bc7008e230445588ba802f0de41628ee100bd005600b801500321d2c399801b03be10d200dc049008a00542ba80190eba2f5c39983d305fa239c63e84f1003609243ff8043113e30bc5e08c85089e0a9446d404380321d2c3998435043a23a402f805d00b6011423583910a71006e00a805f008607540e1401580be00540e781d5038a00643a584350492087447788e90dd6006c2f588db034622ea00dc01b0c06115422c4017839e23da00ac5d500be00643a581cf086a087400a816502b60fc400888c704920a4c1d188f711d222dc07c846a802b00643a581cf086a23bc058821d002a138c3018c7d02b223a445d86eb11ce231c1d0824a802b00643a581cf002a23bc21a40158162081c02d84eb096600542fb80170bd605a45fc805f06d61cc40e780190e96174c567873f0dc20aac6058d6b0869092e46d8019155e13c414441cf80be073c203421d809210ba103c05b0d0613aa02fc8cd0032017c3af88f680bf00641b68bbe808f1bdc0234019843a23fc058801918de23dc125847300b613ac63b84b300bd006619a88d50b9a017400c841519560f84580810d040e365404c866909390cd619a8ceb11ed0cd663788d6858b10d447b824b8eea0f8210ec379195602c41fb88ff00bf1cb402d805f0d0233344a18ea7075a09b414f40b1858a3c4410e80b104960fe446e82678d062e32125c0b111b61a0c5c6838c843b0b141258d030eea308c191838d120902c616280b1043a092e47b826706da0cda10ec2c51a061dd46118323086902c6162824b1e220cd43268733093e016c0228435049237bc477821d03aa056405888b705fa239c46385d50cde0d6c52643359e220cd428b85c7066b3c4424f805b008a09240ad81d50bfa02c2125c2c51e22193439984351e2201242178def11d222ec05087230092010c47f88b70bd2)) (q (ReplayFast.packedGroup 6 0x11c17782e500022894502860b0c0e039c0f38c1b0fd20aec51082231bf9003602382e91462050c0008a25000628ec30586090c0e111401d8a1501ce00341118229044a28845228a290fd2142c08e88170fb208641418791141900ee0018a3b088a011c1748a310002289430586070076205c3ec8215043208941418a290b962832023c001144a000c51d860b0c0e28ac11382150fa620440238a1500aa28cc05dc445007501565158001144a089c3058607042a1f4c3e38047142a01bc510800314761f6c4328055001501be30582c103ed011e0018a3b1456182c3038001144a089c10a87db10ca015452287d10f72281409f800d146600bc60d85250a6a0bcc518813500a60efc64d81d3145202dc020c24500d100be30880fe801b182c3038001144a08543e988110fa200fc0018a3b00a6182401884450eda04742868a3f0302061450e80c1140d00060018a3b140a182430382ed05ea0bec515802f0a16003409f81e71466111408e8817101e204442c881b0f76015452280010c1e1b0c27c8ea50db6062c51a84250a8a29040d881bf143a283405d89c88003000c51d82ed145600bc285860905ea0bec502800d03ce28cc222811d102e216402a8a4510221eec4058031027e0bdc5188053144208b40008a1d077e307405b8059039201040cb81a7146a15bc520400180a606040bf8a3f140e000405b8c1c801b00bc17b8a3105da28ac17d82f5000628ec0298a15008e1fcc431800d14660154522823b0c22288416085b311120efc5148a1d0282036c00c40558c0e1c34119844d0c65003600182ed05ea0bec0178047103a28542858a2b1476281430486070806111408e881710161f343d2800d14422fc436f86c319be13ec36d8a35084a108c2a2849f148206dc2ff4047942a142c5158a3b140a18243ce87c71022003451081e30dbe1b0c014804717c228ca023c4f90a46195c0388188805f0bdc51882ed1456000c51d80530c0e00bc522870d0466113431988650ff60c4c1df83bd143a28a40a080db14d900ee3048511023900be17b8a3105da28ac17d82f5140a182c023806f14520ef401786c31afe183c60d8a21142a16cc1608a8b0fe500be17d82f5140a1ad401d813300de28a4023823b05ee28c41768a2b000628ec0298041087e03cc51c80cb00aa28cc30880ff1442306c0178a15058238f2079c003147610fc020805312ba28740638055146634c43088473092628842a48a06807701bc514804704760bdc51882ed1456000c51d80530c12181c2a1856d146a010421f8425103e206c3fc88890576306c50a802d007607ac50e895d147101be08081270246023451c813b0ada28d407980bf018a01ba09dc00314760404091808d147211242a1804704760bdc51882ed14560bec17a8a050c16182430383f10d86306c3078a1514420b040fb87c50f8e206c3f984250b6628d41df8aa901b62872080c04705ee28c41768a2b05f60bd4502860b02021b0c6bf860f1836288450a82c103ee1f1c3f983c10b65040617d82f5140a1ad408080f3026715e451a410185f628140808a39019202fc50e8a0d035e2d5a080c0b70476257460e8a1d023e0402079c003147610fc020804705da28ac029860b00aa28cc30880ff1442306c0178a150ef20b045454055800628ec21f804100a61824303803118a201643fb88211016109408e85810a220c4450a82bb1835011e1bc82ed145603cc35a82fb00061c6a003c26d03860ffa001c1450006001c0238a2505da28ac0798233045a1ad42ae8a451442078c308859707fa18ea023c0070006281411382230452011c5158a21148a1c0c2ae82e51319011e11382291456384c5224007800605142ca860b0c0e001c51282150fb6208430485430ac6049c2b38a41146a10842148a39093e12a467d8a0c800f001c50e8657000e287417b8a3105da28ac17a800300aa011c50a412f8a2603be0b88a3e808f15740a28a05008e28a41de80ef148a1c442cd4047846e011a077c02d028a04ec077881f016e1fe400c85b3046a2882077c567146a0104029813b08823b0a003c2f7146201541768a2b000628540a283bf026603bc51980070ac629040cb84850f721ef440d8c4f0b66288409d800a800f0efc0a281a7000e165a077c14502660bb451582f714620efc0018055142a00b409781a70fea03bc38280411c7628d20d3c18b1b5103be099805301de314c2238a44826703240638a39145208dc144412f80aa285401680530ac6049c2b38a41146a065c020843b18a6040606080bb00df281c0378a0c81df30742cb80b7000f1c143fa400380aa2854502850b01de2874001852b0a3e37a41798a2b146203cc1df87a30582288400382d70017184452240078fa21ee47468a41032e0132001c0ef143a142c02a8a15028a182c3038a330202000c1768007144a002c10a87d30f3a204445489a701c62d4451a400394561b7c519800301e603bc50e850b140a182c30382f314620efc165814500a61f4c3e888110fe2269c1898a350e0a159c2cc40f3940a089c119822d144a291451082f505f62632001c0ef143a142c0a280530c1203cc2ae8d550316001c51580030442015c117811d1452204414487bb0b4a28e2001c55d01e63554003851d0d761b0435a80ef143a142c02a8a15005a014c304812f023a) (ReplayFast.packedGroup 6 0x28344108dd90076130c51a40598002285c016805900d20634506803f00a901a60008a1701ca00b401e80530c1618240e587b90f4e1d9c3e4806d007e283202cc0530f86033c0e5405580a6084201bca390892000450b8037031a063c5068a3102ee15ac51f8a2902e6281c015847d0866033a01fc0031466000450b85430a96399c51a4037806e28e201dc6090c0e152c21240378192112401b803b04ea057c04084cf0afe000c5198001142e28142a1854b146a0fd408a86d31bb60b4c1a58edc807709240e2857f000628cc0008a170a1614cc46185430a96004c51a85fb1a4d00de06484490002285c5208547099d000e0018a3b0c1200fc222811d0a1a28fc05d81771429000e01f8609007628540018a1d006e04bc08e403780aa28e40018a1d029e037400c822100762854223843b00d2291451a87d3029a00dc3e3804f945601bc510400380aa28e400180318002013c50b40038076285402a8a390062000450b803d00a6000c51581510486237c51487050e2a031c52284470775000e01d8a150002285c0018a3f0a26381a001c055147200fc304817b140e000c2398409088e291402c83d10d1e28a202cc609007e05ec503800308e610242238a4500aa28e424480c1007628540008a1701ca014c5028a0f01da0aec160825d14421a2c1c740038182015451c8001142e00ec50a80e50062000c223843b148a28d43478717145228341e884051921000e0008a17007a014c0fd8059145208cc00140598002285c01e83d515fd0156304803f0886102423d8a07007628545f7851302f628fa01dc03f0062182402a8a45088e102401d8a1d010e28ac06b8001142e00f40298607048628a411880c700b22194318408780762874304803f00aa29142238409029600c43038233020228a40658a3901be0a24536823d144a28843848a950c6621943ed403b8c1200fc02a8a45088e10240bf8a0708fe00ea02ac14b007e00c43048055023a142c0738a39011a28a40798a2b0202287406e80868203000450b803d00a6095a079c0e71472182401f80550812052c38a824b0a52036451f847f140d039e304803f00aa032c20440d79472032e23d8479140e061451f4087840e166a02ac14b0c16015c0288443087628e451a808d1452002450e806901ba1f4c01b87c7144207d4130846e8013000450b8009009f06340c88a0d010e2902004c009141a31140698a2b00e61f441664009829602345148001142e013c10e8c1d14560024512404f8c16181c06c8a07009e289413f85890425013e27381dc807f00c40008a17102e203c3ec88c9007e28740278057088a110c223843b147628e45228a3500aa28a40658a1500e6034c06c8a0d140e06344ff8ea904fe127c0ee8a2481971e9c0008a17007a182c30480e501ce1d9c0c5818d00d625ac50640738c16181c0a58c1d042a289202ac04f088e2914221868f1471013e01f8a1d01e6285406580f3142a00c4405803f143a033c02a8a3b10221eec0008a17007a014c02c8221009e28a41178231045628ac5228a210e2a0b3c72683b90905013e0008a17007a014c405803100b2088402a8a3b01e628540a5880f1036182430382891472013c50680d1155228d476984231482127c039404f80aa28ec0798a15029620343c4880f103600c406a8a35009e035c4228a0681ab182430380d481e700c4405803f143a033c40787a701cf00047318a1681ab129421140cf8002285c01e8053031a063c5068a310ad628a40638059045e089451582e71449015601f8a1d10161e940008a1700aa285407285111151032e060808982e6281a02ac03f143a203442a8811107e1eec029805502ee05cc51f8a0708fe03040e985bd0ec6324a02ac50d02ee28fa01fc03f00aa28ec288846c80ab205c3ec8069101a1e24405880f0062000450b803d00a6182c30480551472032c05b80db019e035402c8a29141a281c09c822f045602240368a251456288412e8767092e039450a40cb80aa28e40a788170fb201a4407881b0062000450b86090c0e013c51a8ed30846290424f84a5035a36fc506404f9016205c0008a17007a014c3038aa9044201640658a2914da08f4512804f144101560a788170fb201a401f850b101e206c42c860701ba00642cd8c3704421c142a1863307e6291402a8a3480d3181c2228443088e10ec51d8a39148a28d40a780dd00ab307401b8047944a2a54510403f90161e940008a1702d624cc50a403b830228fa006c0530b09000e3478a448003014c0008a25008e050c1748a31001a28cc0018221044a28a403480db01a2035c50e8a0d140e064c14188ce800700ec50a802d008e050c0008a25007e000c51d80530c16182430382150fb61f443ec882100aa08fc0738a2901e628e42248a6f0ef6281c05b80c9017e2aa450e8a0d146a06bc6ec849f084503ce06f88fa81cf011c02a823f0c16181c0008a25042a1f443dc803b142a00b41748a31007e000c51d805303d628e44ae88fb143a036406983c3140e28340c9849880ab182c3038001144a08543e987c7001a28cc0238143000628ec51081d104ba0154224844d147229140468247145226c41308a0680ab182c3038001144a0854023803b0fb621943ec8a15005a00345198143007e000c51d80530ef602dc1498a450e0e18ca01dc00d1466)))) (q (q (q (ReplayFast.packedGroup 6 0x940018a3307ea002c503800d0ae2290401084310a86034c2758473000a062c67d40258016281c006800314660fd42b88a410042281405b80c3017213ac5148a0d090e1e3c71740058002285c0298c27000a329c50e40218002285c0048a1501ca00ac006803d093e12e450680b900da066c01d400b8002285c0048a1501ca000c519800d00a6281424980d90042142c012854318aa12fc24f809b011e03f4005879b148a206c0168a35007e135a016c6090c0e110421140258042142c00680d9000628cc2498001142e002450a80e500a62814304860718aa12fc24f809b011e03f432e800b0f3600c440d8a1d0852053c0818a348043000c519800d001228540008a1717a20084092802510421ec401687c9006228740a7816914aa166a016c00d000628cc5e880210016124c09283f7140a150c25f85931d8e029a012c0031466003422f8a3517a200840058a45088218243038423093e3152005c00d000628cc092825d01b2002450a8001142e1844510800b0f961e8407d82c114560544125400b8012285430581d103e628945588a2a8013000c519800d0c16013c0a5852d00160024503849301b200b45e88019144200947428d5904ba358c0fa8df900e500260018a33009e14b40a5800d0002285c02980091452037c1448a6d047a011c5128a210fa61f643e387af1baa165415d8543021e038c08d400980d2000c519804f0a5a00340008a17001229142208a3507ea106c2b88473148200bc45e816b0f76001450e402f801a3b2c1f28a0c8013002c027814b0c1600bc3cc8009003201cc12087d314421f1c207402f80d2014400580031466013c296802b001a000450b803d0c1618243ec87cd00e603740698a1d141a00c4036802f0f7200243ca876b01c635640968a2b07a2120a004c04f00d20144005800d01ba28740048a350062034c50680031466281475489ff09520a0413f8a41146228945e2816f0ab20bc4388402f801a000c519800b009e1f6403980d3141a01b43e6852d0056000450b803d0c1618243b380e31ab204b401740698016013c0158003146600340008a17007a014c304860700d2206c3e880471452030c3bd885900ee291403980dd143a002451a8079084901de0058136808f013c0a5800d0c0e037c1448a6d047a011a034c00b009e00ac0018a330002285c01e80530c0e21843b680c101862874514825902de291438286328017000c519804f029600341108289145208c4115800a809f28ec01b800d0002285c0b98a0702d6287401880c1022d00de2a18036807f03642498d27096e12c4763809a806f00340018a330002285c2a3854b14820f7451a402d81b2052c2968a8300310036006802b805a00ac0448a14801b28e401b8a1d0192003451d80031466000450b80530c1201dc0348a41007e28540728b030396142c3dc87bb0f7e206c3d387c71026128c7278a350a86013a01fca39006e28740348a41007e281c0018a33001a28ec0008a1702ee28fc61d80798a862f12034c0690376092403bc069006e28740068a3b000628cc0008a170d46194c34d86a9031e0644518856b145201dc51f852707ae0de413a80790e0a14543e0883310e2226c3a7876480f300dc50e805300f101de0348037143a000450b818f146215ac514803f006e28745038a3908fa03240018a3300a60f5c26687bb0f7e22f44098c130896002e0058a20807f01a403b80cd166228e401b8a1d000628cc034800d147605cc50a8001142e039406480530b4a2c0c3dc87bb0f7e142c3d387c71026393c2a1803f146a013e693841b093e11cc5a68e5900ae29143088e13009d01a601b8a1d1472000450b8a0d031a021c50a80e500d201b45038001142e039401b8a1d141a063451c80c9000628cc0068a3b00a628142d28b030f721eec285881b0f4e1e7472780fb0a860aec0528a35011a164a052c43d01a90236693811508361b4c6ed8c0309820b644348130810f00dc50e8001142e063451c805302e605dc5038a3f08aa3b3201fca39006e287402985a50f72206c3048607087a00fc2114059893e10a451a403f893e137201bc055001a28ec0018a33006e149c51f850b0002285c0b58a1501ca28e4029845d007d00de0068a3b006e150c61b40378002285c0018a3302d62854072802d147200f43058609006e1f243d4876902e2016451a841b02da281c488806d00df329c50640598c12181c0f0403782e228fc01b8001142e29040cd803f8352283201bc00d147628e43048607186e05b42af8a07146a031423e843d0fda1094506881b194e20a4751400d8002285c01b8a1d001a0394236400d806e28740378a390892000450b803d0c16182401f8087141a003441e80590ecd021e51c8037143a05ac50a805302da329c503849f01de0314224850f090101be016802b08de285201fc037143a28e401f8a0d02e228fc029816b142a143c22e8054807f000450b8547007e2902034c0bf000628cc0008a17007a014c30586090ed200ec3d4849f094a046451a85431a4d0166036805582da281a01dc60b0c12029201bca390892000450b80c9006e285401d8a410a8e064402a403b805a000c5198001142e0164503803b00aa152c51a80690a16143c20d8495147d01a60008b09142d01560008a170f9201543d8403b8002285c0c5818d019e) (ReplayFast.packedGroup 6 0x42456e804d0f761e7408f830105d6026c53041318212386a06ac0d50eba23f2062cadd018a1af45304027875600b414e828e800b0eac14e8005001e0a3c1f44005853e0f1c1bc801902121a3c1ec83df023e05540ab817d09c6059c0c182db080e087c1fd853f004e0012097c067053d04b6191802c824b2cb457e818d154504861d2866f0e760d1a08ec35b0955046e27a8dea81df03bc62180d882330dc400140438086127208bc1d903b603a4102801880b30dc402c411583560dba089c78b17f502c605880c6821f26b44e6875f017d005e0cd8016821726443ae80ce820f1e5c052410382f20ea2080c355016101f603e815281ff01f40f440fd80fa3aca07dc07d0a1103e603e855481ef01f457640f580fa146a079c07d17bd03be03e8f0081db01f44e340eb80fa33ba073c07d1349039603e872081c701f44fb40e180fa25c206cc07d1381035e03e89f281ab01f447a40d380fa23c2067c07d131d033603e89fa819701f450140c780fa26a2061c07d13d5030603e8972817f01f44e540bb80fa275a05cc07d12d902de03e898a816b01f44bf405d80fa24a202dc07d1289001e044800700b6017403e8d93094d01760fe805d000e199402d82cf154e131405a80030a320eda05ac14702fe00c413c405d80b6080c05a8d93016e051c02e8d40816f02d414b831700b60fba05ac00700fa022425340758e02364455383b71819016e03e800701120dea003c6fd085638d439686810dc2001c27d8d78800f1cb4370842b0d0238d41c386fd03fa016c07b800701f2141c5ed405b8d021cb402d807481130c74044810d016a0b541c240b5863a0e1c07f40b180fa25141a989c0815f01f42f389ea814f01f426f40a580fa129a047c353049a316a046c671069101de0a2807681130e1c6c840878dee1cbc370877706a236e2028cbcb1a0201444118b5c80fb0db416e4079824e15da01fc03f15e22a5c0cc8b3a80ef1bdc752407383721d42038c3a3022501b637484f51bfe104a034c6e90d920a8c14340638d820acc07a81a280bb037400c405382ea0d9201fc661031a14ea01cc38706fa0a7a00ac355007d000e001805d00d2018c01c8cb7002a014c036810a80a701641b9805280d301641bc805d0556000c01c8cb718221a64074869719a606e40708071021a301416f82010c2200a419082d080bb01a4086805c80d3017401c80590556000c65b8c110d3213543708731180a0b7c5f2815105d200643c28c0b082239fc264861103723484417405d80b20aac02e8e5b180901760a5859a80b300e40018dde807300e43218aab007300e41b98081021a0bf201cc2ab180a00e4195804480731e4c1558c0506e62ca2001c36706e600e437e87310dc20aac36180030162184a001c00306f100e600184a6802b3044174813f13f1000e0018331020e27e2001c0030c52000c15586e10e62005437a805d060a1b0c281832f0e6205846cb88ad040e139c2384015863a00e43c5800313f2016406e801480b3000c103871e8073006415586e10e62139c06f80090b561b0c3788605037a199475340098bfa0ecc66640038012342c1558009180a054416f823f0032139c06c80dd0072090c0ac86e10e62166c2cc8c0b000601a43a1805902ca3bfc7598a8d0ea202d4131845a8013052c004810d0b3501a6034859a80131bdc0ac87310556043424586e101d61b0c0a581610b2a1b5c2088503001213a40e7406f81be3862036c31906360062035c249063e02040358ef1138501ae637888480d313e415c405f82da0166129827880af29fc56b8a7d032201f202ac58d0089014e17e808080a32864231825b0b22215a027c7570bf63b9a023c0b30d0601ea01fc66d08a6123201ec4c71dc500ee00783f8806f003c64b4031801e31b2017c6f50b1e048477b402d87ce003c1f4402b8de610b2012c591003100860ad85fc802b05dc009400f83b20112006c58b0e5a16b466682e309c1002e37a834c80130cd437a8c710afa2d6c281801500bd001626b8416800715a46ce4001801a000c0188a1d00aa001451d8009142a008451f850f001a000c0188a1d01ba002c01b8001142e0394015803d00a6182c3048607089e003c3cd806b00da206c506896b00b202ba010c00d000600c40b88a1c8017062c001c6090c16000450b8009142a0394015803d000a28ec01b89510f521da403580031466003450286070016127c2138a35096a12c45208021140e049422f817b1a9e30e41288028801718243058001142e002450a80e5005600f43b4879d000a28ec0018a33001a3154503844f00da28fc50684911dd10016004800d005a00140128a0d0016000c5198a591dd100b6002802500dd00160068025141a001451a8001142e002450a86090c0e127c25e8a410aa210a441087b10f92062c52d4025800a28d40058a070002285c0048a1501ca00ac006803d0c16182430380b900da1dbc3b487d9103a009424f803b005a108c0188a4500ae287410a814f01ba307451240258c12182c0008a1700122854072802b007a002c503806d0ed21ea4731800d0002285c0158009142a03940058a07007a1824305806d0ed61e240188a1d18d22172002c00b140e000450b8009142a0394015800d000628cc01e860b0c120fd42b88a41004210c42a18005141a01b40cd8842800b)) (q (ReplayFast.packedGroup 6 0x1ca419c81df0772020407d802701ae033c05d80d31dbe0a8c3648801100a1dcc03681a5017102de0138793018d02b6193836880c7018c032404387c60f4a00bc0170085018e37e8062814f05ac1cb40638e5a13ec36f86c300c6077c00dc5c30dbe0ad41598163003617c419240638b861cb427d86df0d8617b403140839bce377a00bc083002e2a3c0ca8af4813f09242df86010087010c137409b866a3a0204cc0991db2029204cc25306ea184a04ac0b9014202ea021c9e10831004e2e6809900262f2c20a810503fe010a014c029019d024e3c08e7a8107005c0cb819f150d017e1e389bd0c7a169c4ab402980be25f200dc3370052041400d853680ff19b41bf40758ebe25ba030c05b006e24da02ec55b016d015e2ee8724802b0e5400a4017833a005a01cc387007101462e6805080ab03c41964047874a020a022c7fd067e19441a14041805a00041f7403380061eb2011c31d00e9004e5e581ff0126319a007c00f00262ae40c98b84801f2d0c54c819f16910016002800e8027065c2a0400f853a0004147802c80030f1c1bc8bbd0756008c14b83c7075a1c4c4a3899106c60f6400083c7075a03fc0078297008a09241ed83910516020423b88f911fa00cc02b80dd16ea1c2c5cc400f804601141e38249075a01544c88081052e0eb41ec800f06ba11dc47c88fd128e0d8c01980130b861802019c3d907b611a400782ad053a0ee42a18033145a2ce45b88b6f008e04f44048e89075d00ce1ec83db08d2003c156829d07721c2c186830b168a28f45c880470b0e032455a8b87191e0634020812300650156011803f878e1c4a011c0cf078e0eb401180ff0cf609241e3829700aa008c1d380a701020d74063803f021a16bc08a4055875a032c2ea83c7074e020401fc00f07220f6c1ec83c7008a0a5c01f86e500b60e84063403f8182253401f805d08d22c5c1568c651c16229c23580e0808b0f1c04083c7075a03fc14b824907b20e44145810b008a00041ae8055074e015e1ae86c901f21ca443b824f100631943ee87e11132229c6af80570eba251c4ec86df0cde1a843d582690ac227344fe86770711015e06580830185011614b83a7014d00fe4a6835700b900f65468623057e015a011c3ad0195002e005802c8043025405d401f803e00841ce82488043008422c8248804333341dc8f110149007e0ac8ef1077206d2005c3ed000b0f1c005836b004200143ba804507be0f6400780c5052e0a6c1be80ff073e093c145834f132221dc40187e11abe276400f818b0046079425685eb0079008e07f839f069e008c59d8061165a2a6c04f803f15ea05d40fc846117ee2d6201fc24f073e175408881a1067d008e0c5803d0bd612b4011803f1ce62a9c0be85ab1a9e0de201fc03f024a05d44af82c1132100f6341834f007a040c0be81cd1d8a03d201ec18b00fd007e0c5872f09de284450f8603031a286c2b7817d0dba03d4528400b800a062c3ba804507be0f6400780d107020df401e872f0016180c062849f097a130c07f80ad073e007c50f8a4b145e29241488c251445002e359800b09dd008604d8020818b0dac062403d807a312a002c021000a026e1e38775008a17541a780810dca0df408582b701fd00861b583c70eea0312002c297078e1dd402280fd06d626ac0028149004101163ac811f013604ac0228da88137026c0a2812b823e0f64007829706d604ac1e3808106f2003c12480ff01f200d41cf813304dd026e08f83df07b2003c1e3837906d604bc098809b049104be1bc8131025e04ce2df85af059104be5d2868516f1047e1e3837902ea05f402a833c808b047c022412b800a313208ac5e901021d7405d410d8dca201c3ae80d681e30f1c69f40dd82ca16fa06dc0dd01b5039e1e280e701e20f3c5b3410180060ee408080c681e30f5c073cb35079a2d0a06dc0db087103565ee812e813712ec4b7839f1355025e5958ba7031e2d7a04ac0c701ae0c2405c40878e0631ea032c1df06f100de013875f128d009e0ef83ca80070f2c0328087004e0d841a783b90ebe000c4a38115006d0196043835f00bf1d7c4c8403b8532025201bc06500be00ec1f180370e3e05b431e827b012d021e013834f1695009e3af802706aa26aa026c7770b72021a013c36106aa24c401384d3009a0de43c583e101e10136026800d079501362698089079500e608684fd09fe07b401440278ec61894040401982ca39ea002c02707be0a7414d803907b20d3c00283c70d061e3414583790102056c08580d5003204cc151824f0136032c4a3866f01ce01341c58e39023e059a073c6c9061607c466540d58f1a03fa00cc02707be1e341e3837905360a7400c810903ae020401c810b0d92056c07383d9069e0014099811f0546059c04d820d13ea27b437484f51c1627f433b841d0c410136026878d078e020406a829d0536009c01c810b06f2056c1ef83d9069e0014341800f0772127c09980ff013623e41c5812b0212323c6418adc81370f1c04086e50eba0adc07985d50136030a099c3c7018b03e4040409b824e01546e387e4809b1e3414e829b004e00e41e3808102160de41ef80050d06003c02680c9013605d4062409b830e09c43208a0b013501363c6829d0536009c01c83c70102042c23b837907be0f640028683001e0ee40c5838b0f56) (ReplayFast.packedGroup 6 0x1bd434182c4802f052403c400d800e005c00c800d1355006638281590011005e3828019001100563828009002e001c3828009002a0ce400e801f036a1d7c06b80c301e602e437684f5177219ec12782b71146228444f80cf0fc220ec5e3833b05421bdc044831d00b6222c200820d013a33140e08303019a04440468557007e107c66d80ba803f0ce4021808901f500760038339036a03644dc89bb12ae1bb42ec867b0e9e227c5e388ab12fa00845e380d90cb6022449b8e0d0145005e00b801982b2265200bc0150ebe05640634015800e007c0038339036a001c00a80cb1386005c01b800313ea16d468889ed01c61b2c44986f7003217cc4fe824d111a211c65c88950fc21f74337818b12de0a3404686770719006600384f513220a8c6fb86d308ca27f200bc00713ea032c4f689c301c600ec4d586f7011226444a181ef002e014c4fe401785461b2c2da84f50006181c377878317c61fac1e082c2802b001c00b82750196270c00189ed13ea02244c886cd015a321c6b38014802f001c13a89f5002e1754643800713ea006401f80cb138600dc01189fd198a18f400e8eed01be071c31f4023800e25bc06589c300060234401889500fe056434f89ab036a301a00ec01d07f6250a00ec007004a006407a80230039009627380a90095008e21786d50436012417b82f1004a00aa00ec0070196270c01b896f051a007400fc1591355007600380cb00060e4c5b5817d16cd006634182af09ca331431e8eed1e19005e00380cb138600dc13a8159135637d400389f513da032c001803f01ea359c00b869f10da0e4400f40098102006400440159bea00fa004c01500121aba00ac249002a007406b80c301b2031c03e8071019e0bfc044808f00c1007600a824918e609dc1d1875f137201c417f897d0042224200ac007003a09d436a85bf0492032c4fa89c31356000c1ca8015008a00fc2d8823906d21bdc27480911b8500760038249003a032c4fa80c913850076124801d007a31cc29e80218112010a00ec0070b7e092406b80c3018e01f402a8071019a033c17f8023069e224200cc0070492020400c8275003a00c406b80d9009e00cc02a80cd19da008202ac0c701b20e7427886730b3e1bac235803f100e015c44f8043017630bc74785b10b4100ce0038031009e092401d86f500660334029c67f058900ce02d80d9073a11ac45187e10172279c03780ba80630924018803d007603bc019403d849203ec019c53d18e500c6124805918e614f45b18042803b001c13a8249019627d44e18033135600ec01b8007019609d400185b51a2222543ee866f128607bc132896e803302045eb86f519e100363af80c6800f019400380810eea0032003c7751de200642a18063000e3c7a00cc01d0df61c1400c8df3020d0066018801d00ca006406786fb09f227c437080630d021cb46bc40318eea1c1400e86fb0ec600c4124806509f20064031897d137627c44ca8a37135e014c49b803d0189014e37d806509f227c44ca8063137619bc0624031831637cc035401d8062030a00cc019003a00c63b187751371007600c87750062007201ec0650cda004c01f403186b21bec3828063020e1d8c0188cb3049226ec2ef8391008a1cdc062401d8eea1e4c00e40318ec60a9a00ec9950f2e007200cc0c3146e00c43ba80d8801b003400c40318f2e01b2013c17d00a500660038ccc802f20146328773113232bc34e84f500fe030a003c1df076a00741d88063010209241c8899506f226ec06c895713720304127806912fa001c0218da7023616c407b857b135d00263988009002e33340ac80190daa164403b86010062027c0138a5b0d06102a00cc15900aa056400b80091d02092466687310c0216fc504801901da025a00bc159002d00c66f3803115ee012a00bc0b70012017427184e7002e00ec01e80670b2a052c1a28ace80cf002402e84e70daa335c012403d801201743c584e3007901761338008807b39ec04986d50161005e00480db1d15002601d8159007a002400b81b9068a1cc436a80770b220924033811901de2a3200bc03d0012056439886d500ee1644124805d002e019e018808280bb056467d8c4b1bbd00f60ac803d199a2f7402a8e81013100f60ac806717ba026c0ac8249001201545ee80b3068a2a3408c815d1ab2044c3c5803b01aa01cc1e68ebb12ae00f405a8981125601740908978813302cc04f406f8c86250c3418cc700de2e3201dc73101321bdc158838304a60dd401d83690a9a32aa069c5af017503460678be9018d02be0578248819300cc4d540c5886a255a060c5db137102fe2f585ae80031b4c6b78cad025a0c8c3238001054900fe01f83b9021e00fc778801c807f02fc01f89cc817f1dd44d6403f817e1d2c01f810e805b0564016408b852a022a05bceaf07621802016c02d049102c66cf83b68087040449b80d906b62652016c8d306d60e9c0c5802d000a010c1f54027804e0922027c0eb019500e62878abe804f00d400b40078552001c1c386e2803b009c03686891b46031c0ef806d00ca0ee437e8d2f146e1a246d1804f0722315c2ea872d0492020406b80c3017213d403480cf085602e4127801d0162195409480be803b007401c406d83be02043b1806d00c602dc12480d7017610ac2768315017101b60318249016e))) (q (q (ReplayFast.packedGroup 5 0x1a0c6638cd313da006c124807b04aa029c10b862f0c8a0a3c07486c304e60e7c4d981e50016010408482f9004e200c40088cb0afe1f7442f883517aa0e24206870f04d610742a784d10b0500360038003000a29744fe860705460d642ce800d128e19bc08e89d90f5600fc5cf889500fd00360038013022e00fc07a8f1d0cda0e4404240098e260006004800306fa2ef400083788013001c06780cb0006001400483c7005a0de404080c70dca0a8c05c800f03aa0eac006805b074203940058cd3051d003e003804f0179003608b8f1c8013001c00180cf01960f1c01683790102031c37282a30172001c065815b017a001c2ea8249009e17a40694003800e02940038003001a25f400c80090e5e059405583b709f60132006c0070006255c4e18019049200344dc8047113e2f1c1d280d90012363423a400d80121ddc00380031386255c00c8249074a19ec06c800912fa00544ca824f1156200c63287e1114e1d7404086f5001a26bc6cc8bcd007e16c4247400d8bd211ac02f4003800e000c006800f0ebe27f2007c701000e19fc16280a48007001c00680750012056c0048165003a001c1db8009001a000c1248399003e2ccc00b80a11566001c124800d0012000c1cc801f076e2ccc00b80a1001e008c0ba802106f209d400880391501005e00380168047001c1cc8ac10142005a010c00702ea0024006800304920edc1cc801f1666003c2e080a4801f05f42d48171001d007e003824902ca3c2c2f58ca5076e2d0c007803501cd007600e80070d06029437b82c4803b00343af8007003209241cc86050592186c00489ed13b2107c00e8165076d007621b8ba08033056c00440178ebe2762006c00902ca001c00b80a5019602e41cd867b0012031c127800d01f603444018c650fc2229c14280cd0dd611ac0ad8249076e02bc5008019017637147858ca507ae2d0a00cc095032a3c2c6528b42802f002400380a5002e1adc15482b319ae082c4a1401786ee1bdc32186d30d5e0ccc265401582ca0022006c7770111002600380a5000e1c1400480150dea003419c81b5002e26ec4e189570cf60ca407d897d054621dc401880118ca1f84453805f0c0e1bac00e846a802f003400a87050012005c06b8019000e032c06686eb0c0e02e419c81b5000e093c0658339065203ec068802910020a8c15b801d8412175403c8274802f001c3af89f5002e006633f86f50589005e003801913b2115c0a4896f00061bd44fe802f0c0e005c13a84f10d9616d465589430c86049c201808705c207bc1fd8ef70afa15fc00886c10a2a2d94416883709221254183831d0682022c475892e8033) (ReplayFast.packedGroup 2 0xde45de800901021b144c8802d1356001452e89fd12de093c33b800d13ea014401f866d0c0e0a8c1ac800b13b2114441c400b800e0974000800306f22ef400480810d8a264401689ab000a29744fe86e712de093c33b800d13ea014401f866d0b8613ec397860705461b7c1ac88fd0e460ee405f815b0b5e)) (q (ReplayFast.packedGroup 1 0xf1c0038003005a00041bc8081177a1b14004899113561b7c0028a5d13fa25bc1278677001a27d439784fb0016251c1c0811704f9002e00380010006) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27509 : (runProg 6 (evenMask 217) (s27509,get4 s27509 0) p27509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h100 h112 h114 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u114 Z2780 114) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27509 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u114 Z899 114),(R (R Z5851 u48 48) u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z1706 u113 113),(R Z2450 u112 112)⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨Z1137,Z6892,Z1137,Z1137⟩,Z1944,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R Z466 u14 14),Z4704,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1390 91),Z7217,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2121 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z691 78),Z5351,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1540 78),Z7736,(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2245,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z6361,Z970,Z970⟩,Z1787,Z2639⟩,⟨⟨Z301,Z3883,Z301,Z301⟩,⟨Z1235,Z6943,Z1235,Z1235⟩,Z1978,(R u57 Z2919 57)⟩,⟨⟨Z526,(R (R Z5037 u48 48) u112 112),Z526,Z526⟩,⟨(R u91 Z1426 91),Z7261,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2166,(R Z3104 u128 128)⟩,⟨⟨(R Z728 u13 13),(R (R Z5552 u48 48) u112 112),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1568,Z7779,Z1568,Z1568⟩,(R Z2318 u13 13),Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z6557,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u4 Z1828 4),Z2701⟩,⟨⟨(R u4 Z345 4),(R (R Z4288 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,Z7005,Z1302,Z1302⟩,Z2020,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z5165 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1472 u13 13),Z7441,(R Z1472 u13 13),(R Z1472 u13 13)⟩,Z2188,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z750,(R (R Z5636 u48 48) u112 112),Z750,Z750⟩,(R u64 Z1613 64),Z2380,Z3473⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,Z6733,Z1088,Z1088⟩,(R u117 Z1903 117),(R u117 Z2743 117)⟩,⟨⟨Z384,(R (R Z4564 u48 48) u112 112),Z384,Z384⟩,⟨Z1340,Z7128,Z1340,Z1340⟩,(R (R Z2056 u48 48) u56 56),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1515,Z7512,Z1515,Z1515⟩,Z2221,(R u64 Z3271 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5771 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1646,Z2417,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3599,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z908 114),Z6009,(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z1735 u50 50),(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1155,Z6905,Z1155,Z1155⟩,Z1952,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1407,Z7238,Z1407,Z1407⟩,Z2131,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z704 78),(R (R Z5390 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1544,Z7744,Z1544,Z1544⟩,(R Z2268 u48 48),Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z6453,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1791,(R Z2660 u113 113)⟩,⟨⟨Z316,Z3891,Z316,Z316⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6977,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z1995,(R u57 Z2926 57)⟩,⟨⟨Z541,(R Z5071 u87 87),Z541,Z541⟩,⟨Z1431,Z7280,Z1431,Z1431⟩,Z2175,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u77 Z733 77),(R (R Z5570 u48 48) u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1583,Z7812,Z1583,Z1583⟩,(R u77 Z2325 77),Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z6576,Z1023,Z1023⟩,(R u4 Z1836 4),(R u120 Z2710 120)⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,Z7019,Z1319,Z1319⟩,Z2024,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u77 Z1485 77),Z7450,(R u77 Z1485 77),(R u77 Z1485 77)⟩,Z2197,(R Z3209 u118 118)⟩,⟨⟨(R Z779 u14 14),(R (R Z5690 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,(R u64 Z1619 64),(R u78 Z2384 78),Z3491⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3801,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1100,Z6779,Z1100,Z1100⟩,(R u117 Z1911 117),(R u117 Z2751 117)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4656 u48 48) u112 112),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u91 Z1373 91),Z7160,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u120 Z2072 120),(R u57 Z3002 57)⟩,⟨⟨(R u77 Z651 77),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1528,Z7649,Z1528,Z1528⟩,Z2225,Z3319⟩,⟨⟨(R u65 Z849 65),(R (R Z5799 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1655 u128 128),Z2421,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z6068,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u114 Z1744 114),(R u114 Z2602 114)⟩,⟨⟨(R u78 Z263 78),Z3875,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1203,Z6913,Z1203,Z1203⟩,Z1961,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨(R Z1418 u27 27),Z7248,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2151,Z3086⟩,⟨⟨Z712,(R (R Z5402 u48 48) u112 112),Z712,Z712⟩,⟨Z1553,Z7754,Z1553,Z1553⟩,Z2284,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z6533,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z1813 u100 100),(R (R Z2689 u50 50) u56 56)⟩,⟨⟨(R Z330 u87 87),(R (R Z4096 u48 48) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6989,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2004,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5108 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1436,Z7414,Z1436,Z1436⟩,Z2179,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z738,Z5603,Z738,Z738⟩,⟨(R u91 Z1592 91),Z7837,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2348,Z3430⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z6588,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u53 Z1874 53),(R u53 Z2725 53)⟩,⟨⟨(R u68 Z366 68),Z4464,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,Z7031,Z1329,Z1329⟩,Z2028,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z592 68),(R Z5234 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1501,Z7456,Z1501,Z1501⟩,Z2207,Z3257⟩,⟨⟨(R Z783 u48 48),(R (R Z5718 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,Z1623,(R u78 Z2394 78),Z3498⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3809,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1108,Z6790,Z1108,Z1108⟩,Z1919,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4665 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),Z7191,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2089 57),(R u121 Z3026 121)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z5305 u87 87),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u78 Z1532 78),Z7692,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2235,Z3331⟩,⟨⟨Z875,(R (R Z5820 u48 48) u112 112),Z875,Z875⟩,Z1659,Z2441,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u27 27),Z6196,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1765,(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,⟨⟨(R u78 Z274 78),Z3879,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u120 Z1224 120),Z6936,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z1973 u118 118),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨Z515,(R (R Z5005 u48 48) u112 112),Z515,Z515⟩,⟨(R u91 Z1422 91),Z7252,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2160,(R Z3100 u128 128)⟩,⟨⟨Z722,Z5520,Z722,Z722⟩,⟨Z1561,Z7760,Z1561,Z1561⟩,(R (R Z2293 u100 100) u112 112),Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z6545,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1817,(R u114 Z2694 114)⟩,⟨⟨(R u4 Z335 4),Z4184,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z6998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2010,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5131 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z7434,Z1447,Z1447⟩,Z2184,(R u64 Z3173 64)⟩,⟨⟨(R u77 Z745 77),(R (R Z5618 u48 48) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,Z1606,Z2365,Z3469⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z6716,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u53 Z1887 53),(R u53 Z2731 53)⟩,⟨⟨(R u68 Z373 68),Z4524,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,Z7050,Z1336,Z1336⟩,(R (R Z2051 u48 48) u56 56),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R Z5242 u87 87),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1507,Z7471,Z1507,Z1507⟩,Z2216,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z796 78),(R (R Z5737 u48 48) u112 112),(R u78 Z796 78),(R u78 Z796 78)⟩,Z1634,Z2413,Z3505⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1126 u118 118),Z6852,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z1935,(R u53 Z2820 53)⟩,⟨⟨Z440,(R (R Z4669 u48 48) u112 112),Z440,Z440⟩,⟨(R u91 Z1386 91),Z7199,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u121 Z2112 121),(R u121 Z3036 121)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z5341,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u78 Z1536 78),Z7702,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2239,Z3351⟩,⟨⟨(R Z890 u50 50),(R (R Z5844 u48 48) u112 112),(R Z890 u50 50),(R Z890 u50 50)⟩,(R u65 Z1694 65),Z2446,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R (R Z5852 u48 48) u112 112),Z901,Z901⟩,Z1712,(R Z2451 u112 112)⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1146,Z6896,Z1146,Z1146⟩,Z1945,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u78 Z472 78),Z4708,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1391 91),Z7228,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2123 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z695 78),(R (R Z5356 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1541,Z7737,Z1541,Z1541⟩,Z2250,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z6368,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1788,Z2645⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨(R u57 Z1242 57),Z6950,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z1982,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z529 91),(R (R Z5039 u48 48) u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1427 91),Z7262,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2167,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z729 u13 13),(R (R Z5559 u48 48) u112 112),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1569,Z7784,Z1569,Z1569⟩,(R Z2319 u13 13),Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z6560,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u4 Z1831 4),(R u120 (R u114 Z2703 114) 120)⟩,⟨⟨(R u4 Z346 4),Z4308,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z7006,Z1310,Z1310⟩,Z2021,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5175 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u13 13),Z7444,(R Z1473 u13 13),(R Z1473 u13 13)⟩,Z2189,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z756,(R (R Z5637 u48 48) u112 112),Z756,Z756⟩,Z1614,(R u78 Z2381 78),Z3475⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,Z6742,Z1090,Z1090⟩,(R u117 Z1905 117),(R u117 Z2744 117)⟩,⟨⟨Z387,(R (R Z4596 u48 48) u112 112),Z387,Z387⟩,⟨(R u91 Z1368 91),Z7133,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u120 Z2059 120),(R u121 Z2982 121)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1518,Z7535,Z1518,Z1518⟩,Z2222,(R u64 Z3277 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5772 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1649,Z2418,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,Z6044,Z911,Z911⟩,(R Z1736 u50 50),(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,Z6906,Z1182,Z1182⟩,Z1954,(R u120 Z2891 120)⟩,⟨⟨Z482,(R Z4935 u87 87),Z482,Z482⟩,⟨Z1409,Z7239,Z1409,Z1409⟩,Z2136,(R u64 Z3071 64)⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R u78 Z1545 78),Z7745,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2271,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z6493,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1802,(R Z2661 u113 113)⟩,⟨⟨Z322,Z4080,Z322,Z322⟩,⟨(R u121 Z1268 121),Z6979,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2001,(R u57 Z2927 57)⟩,⟨⟨Z546,Z5075,Z546,Z546⟩,⟨Z1432,Z7287,Z1432,Z1432⟩,Z2176,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u77 Z734 77),(R (R Z5571 u48 48) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u91 Z1585 91),Z7824,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u77 Z2334 77),Z3425⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3737,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),Z6580,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u4 Z1837 4),(R u53 Z2721 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4442 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z7024,Z1322,Z1322⟩,Z2025,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z587 68),(R Z5222 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u77 Z1487 77),Z7453,(R u77 Z1487 77),(R u77 Z1487 77)⟩,Z2198,Z3211⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5691 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z1620,Z2391,Z3493⟩⟩,⟨⟨⟨Z175,Z3803,Z175,Z175⟩,⟨Z1101,Z6781,Z1101,Z1101⟩,(R u117 Z1913 117),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩,⟨⟨(R u65 Z421 65),(R (R Z4661 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1374 91),Z7167,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R (R Z2078 u100 100) u112 112),(R u57 Z3010 57)⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u78 Z1529 78),Z7656,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2228,Z3321⟩,⟨⟨(R u65 Z854 65),(R (R Z5800 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1656 u128 128),Z2438,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z6081,Z940,Z940⟩,(R u114 Z1746 114),(R u114 Z2606 114)⟩,⟨⟨Z264,Z3876,Z264,Z264⟩,⟨(R Z1208 u56 56),Z6914,(R Z1208 u56 56),(R Z1208 u56 56)⟩,Z1963,(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨Z500,Z4981,Z500,Z500⟩,⟨(R Z1419 u27 27),Z7249,(R Z1419 u27 27),(R Z1419 u27 27)⟩,Z2154,Z3092⟩,⟨⟨Z713,Z5511,Z713,Z713⟩,⟨Z1555,Z7755,Z1555,Z1555⟩,(R (R Z2289 u100 100) u112 112),Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3707,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z6537,(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z1814 u100 100),(R Z2690 u50 50)⟩,⟨⟨(R Z332 u87 87),Z4136,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6992,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2005,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z555 4),Z5117,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1438,Z7418,Z1438,Z1438⟩,Z2180,Z3158⟩,⟨⟨(R u77 Z742 77),Z5605,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1595,Z7843,Z1595,Z1595⟩,Z2353,Z3462⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3743,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),Z6673,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u53 Z1879 53),(R u53 Z2726 53)⟩,⟨⟨(R u68 Z367 68),Z4468,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,Z7038,Z1330,Z1330⟩,Z2029,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z595,(R Z5236 u87 87),Z595,Z595⟩,⟨Z1502,Z7457,Z1502,Z1502⟩,Z2210,(R Z3258 u128 128)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5725 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,(R u64 Z1624 64),(R Z2395 u112 112),Z3500⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,Z6826,Z1110,Z1110⟩,Z1924,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4666 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),Z7192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2093 57),(R u121 Z3027 121)⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z5310 u87 87),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1533,Z7693,Z1533,Z1533⟩,Z2236,Z3337⟩,⟨⟨Z885,(R (R Z5821 u48 48) u112 112),Z885,Z885⟩,(R u1 Z1663 1),Z2443,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z952 91),Z6200,(R u91 Z952 91),(R u91 Z952 91)⟩,Z1771,Z2613⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨(R u120 Z1226 120),Z6937,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R Z1974 u118 118),(R u57 Z2916 57)⟩,⟨⟨(R Z517 u27 27),(R (R Z5014 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1423 91),Z7253,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2161,(R Z3101 u128 128)⟩,⟨⟨Z723,(R (R Z5525 u48 48) u112 112),Z723,Z723⟩,⟨Z1562,Z7761,Z1562,Z1562⟩,(R (R Z2294 u100 100) u112 112),Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z6549,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u4 Z1822 4),(R u114 Z2696 114)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z7002,Z1288,Z1288⟩,Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5141 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z7435,Z1469,Z1469⟩,Z2185,(R u64 Z3174 64)⟩,⟨⟨(R u77 Z746 77),(R (R Z5625 u48 48) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,(R u64 Z1610 64),(R (R Z2370 u14 14) u48 48),Z3470⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1070 u87 87),Z6719,(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u53 Z1888 53),(R u53 Z2732 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4528 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,Z7073,Z1337,Z1337⟩,(R Z2052 u48 48),(R u121 Z2978 121)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z5244 u87 87),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1509,Z7476,Z1509,Z1509⟩,Z2217,Z3263⟩,⟨⟨(R u78 Z798 78),(R (R Z5754 u48 48) u112 112),(R u78 Z798 78),(R u78 Z798 78)⟩,Z1637,Z2414,Z3506⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1127 u118 118),Z6878,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z1937,(R u53 Z2821 53)⟩,⟨⟨(R Z461 u14 14),(R (R Z4670 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1387 91),Z7205,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2115 121),(R u121 Z3037 121)⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z5344,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1537,Z7727,Z1537,Z1537⟩,Z2240,Z3352⟩,⟨⟨Z892,(R (R Z5845 u48 48) u112 112),Z892,Z892⟩,(R u65 Z1698 65),Z2447,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z903 114),Z5914,(R u114 Z903 114),(R u114 Z903 114)⟩,Z1723,(R Z2452 u112 112)⟩,⟨⟨(R Z249 u14 14),Z3860,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1151,Z6898,Z1151,Z1151⟩,Z1949,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z473 78),Z4732,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1392 91),Z7229,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2125 121),Z3052⟩,⟨⟨(R u78 Z696 78),(R (R Z5375 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1542 78),Z7738,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R Z2264 u48 48),Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z6409,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1789,Z2647⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨(R u57 Z1253 57),Z6954,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z1984,(R u57 Z2921 57)⟩,⟨⟨Z532,(R (R Z5040 u48 48) u112 112),Z532,Z532⟩,⟨(R u91 Z1429 91),Z7275,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2171,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z731 u13 13),Z5564,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1573,Z7788,Z1573,Z1573⟩,(R Z2320 u13 13),Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z6561,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u4 Z1833 4),(R u120 (R u114 Z2705 114) 120)⟩,⟨⟨(R u4 Z347 4),Z4372,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z7011,Z1316,Z1316⟩,Z2022,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5176 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u77 Z1476 77),Z7448,(R u77 Z1476 77),(R u77 Z1476 77)⟩,Z2194,(R Z3207 u128 128)⟩,⟨⟨Z758,(R (R Z5665 u48 48) u112 112),Z758,Z758⟩,(R u64 Z1616 64),Z2382,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,Z6754,Z1098,Z1098⟩,(R u117 Z1907 117),(R u117 Z2745 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4622 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),Z7134,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2060,(R u57 Z3000 57)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R Z1526 u14 14),Z7593,(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2223,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z5773 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1653,Z2419,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z6061,Z917,Z917⟩,(R Z1737 u50 50),(R u114 Z2600 114)⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨Z1184,Z6907,Z1184,Z1184⟩,Z1955,(R u120 Z2895 120)⟩,⟨⟨(R u78 Z485 78),(R (R Z4945 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1410,Z7242,Z1410,Z1410⟩,Z2147,Z3072⟩,⟨⟨Z710,(R (R Z5400 u48 48) u112 112),Z710,Z710⟩,⟨(R u78 Z1546 78),Z7750,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2272,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z6496,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1803,(R Z2665 u113 113)⟩,⟨⟨(R Z328 u87 87),Z4088,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1270 121),Z6983,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2002,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z548 4),Z5080,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1433,Z7402,Z1433,Z1433⟩,Z2177,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u77 Z735 77),(R (R Z5591 u48 48) u112 112),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u91 Z1586 91),Z7827,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u77 Z2336 77),Z3427⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z6581,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u4 Z1838 4),(R u53 Z2722 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4444 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,Z7027,Z1325,Z1325⟩,Z2026,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z7454,Z1495,Z1495⟩,Z2199,(R u64 Z3221 64)⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z5692 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,(R u64 Z1621 64),(R u78 Z2392 78),Z3495⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3806,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,Z6782,Z1103,Z1103⟩,(R u117 Z1914 117),(R u53 Z2761 53)⟩,⟨⟨(R u65 Z422 65),(R (R Z4662 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),Z7188,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2083,(R u57 Z3011 57)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1530,Z7682,Z1530,Z1530⟩,Z2230,Z3323⟩,⟨⟨(R Z859 u113 113),(R (R Z5801 u48 48) u112 112),(R Z859 u113 113),(R Z859 u113 113)⟩,(R Z1657 u128 128),Z2439,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),Z6129,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u114 Z1755 114),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,⟨⟨(R u78 Z268 78),Z3877,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u120 Z1221 120),Z6934,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1968,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z506,(R (R Z4984 u48 48) u112 112),Z506,Z506⟩,⟨Z1420,Z7250,Z1420,Z1420⟩,Z2157,Z3098⟩,⟨⟨Z714,(R (R Z5514 u48 48) u112 112),Z714,Z714⟩,⟨Z1556,Z7756,Z1556,Z1556⟩,(R (R Z2290 u100 100) u112 112),Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z6541,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z1815 u100 100),(R (R Z2692 u50 50) u56 56)⟩,⟨⟨(R Z333 u87 87),Z4140,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6996,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2008,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z557 4),Z5119,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1439,Z7425,Z1439,Z1439⟩,Z2182,(R u64 Z3171 64)⟩,⟨⟨(R u77 Z743 77),(R (R Z5610 u48 48) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,(R u91 Z1598 91),Z2354,Z3465⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3745,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),Z6677,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u53 Z1883 53),(R u53 Z2728 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4488 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,Z7043,Z1331,Z1331⟩,Z2030,(R u121 Z2975 121)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R Z5238 u87 87),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1504,Z7458,Z1504,Z1504⟩,Z2212,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z787 78),(R (R Z5735 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,(R u64 Z1625 64),Z2401,Z3501⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,Z6839,Z1113,Z1113⟩,Z1929,(R u53 Z2818 53)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4667 u48 48) u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u91 Z1381 91),Z7193,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2095 57),(R u121 Z3028 121)⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R Z5333 u48 48) u112 112),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u78 Z1534 78),Z7694,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2237,Z3339⟩,⟨⟨(R Z887 u50 50),(R (R Z5822 u48 48) u112 112),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u65 Z1689 65),Z2444,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),Z6309,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1773,Z2623⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u120 Z1228 120),Z6941,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z1975 u118 118),(R u57 Z2917 57)⟩,⟨⟨(R Z518 u27 27),(R (R Z5022 u48 48) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1424 91),Z7254,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2163,Z3102⟩,⟨⟨Z724,(R (R Z5535 u48 48) u112 112),Z724,Z724⟩,⟨Z1563,Z7763,Z1563,Z1563⟩,Z2295,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z6552,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u4 Z1825 4),(R u120 Z2697 120)⟩,⟨⟨(R u4 Z340 4),Z4260,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,Z7003,Z1299,Z1299⟩,Z2012,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5150 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u13 13),Z7438,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2186,Z3183⟩,⟨⟨(R u77 Z747 77),(R (R Z5633 u48 48) u112 112),(R u77 Z747 77),(R u77 Z747 77)⟩,Z1611,(R (R Z2374 u14 14) u48 48),Z3471⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z6726,Z1076,Z1076⟩,(R u53 Z1891 53),(R u53 Z2735 53)⟩,⟨⟨(R u68 Z378 68),Z4552,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z7076,Z1338,Z1338⟩,(R (R Z2054 u48 48) u56 56),(R u121 Z2979 121)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z5245 u87 87),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1511,Z7481,Z1511,Z1511⟩,Z2219,(R u64 Z3265 64)⟩,⟨⟨(R Z809 u112 112),(R (R Z5761 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,Z1640,Z2415,Z3531⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z3839,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1128 u118 118),Z6884,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z1939,(R u53 Z2822 53)⟩,⟨⟨(R Z462 u14 14),(R (R Z4671 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1388 91),Z7206,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2117 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R (R Z5345 u48 48) u112 112),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u78 Z1538 78),Z7734,(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2241,Z3353⟩,⟨⟨Z895,(R (R Z5846 u48 48) u112 112),Z895,Z895⟩,(R u65 Z1700 65),(R Z2448 u112 112),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z905 114),Z5989,(R u114 Z905 114),(R u114 Z905 114)⟩,Z1734,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R Z250 u14 14),Z3861,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1153,Z6902,Z1153,Z1153⟩,Z1951,(R u117 Z2844 117)⟩,⟨⟨(R u78 Z478 78),(R (R Z4914 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,Z7235,Z1394,Z1394⟩,(R u121 Z2126 121),(R u64 Z3069 64)⟩,⟨⟨(R u78 Z698 78),(R (R Z5383 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1543 78),Z7743,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R Z2267 u48 48),Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z6412,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1790,Z2649⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨(R u57 Z1254 57),Z6973,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z1986,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z538 91),(R (R Z5041 u48 48) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1430 91),Z7279,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2173,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u77 Z732 77),(R (R Z5569 u48 48) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u91 Z1580 91),Z7791,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2321 u13 13),Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z6564,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u4 Z1834 4),(R u114 Z2707 114)⟩,⟨⟨(R u4 Z351 4),(R (R Z4396 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z7017,Z1317,Z1317⟩,Z2023,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z5177 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u77 Z1481 77),Z7449,(R u77 Z1481 77),(R u77 Z1481 77)⟩,Z2196,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z766,(R (R Z5680 u48 48) u112 112),Z766,Z766⟩,Z1617,(R u78 Z2383 78),Z3489⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3800,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1099,Z6761,Z1099,Z1099⟩,(R u117 Z1909 117),(R u117 Z2750 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4624 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),Z7155,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u120 Z2066 120),(R u57 Z3001 57)⟩,⟨⟨(R u77 Z640 77),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1527,Z7643,Z1527,Z1527⟩,Z2224,Z3317⟩,⟨⟨(R u65 Z845 65),(R (R Z5789 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1654 u128 128),Z2420,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z6065,Z930,Z930⟩,Z1743,(R u114 Z2601 114)⟩,⟨⟨(R u78 Z262 78),Z3874,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1187,Z6908,Z1187,Z1187⟩,Z1957,(R u120 Z2904 120)⟩,⟨⟨Z490,(R (R Z4972 u48 48) u112 112),Z490,Z490⟩,⟨(R Z1415 u27 27),Z7245,(R Z1415 u27 27),(R Z1415 u27 27)⟩,Z2149,Z3076⟩,⟨⟨Z711,(R (R Z5401 u48 48) u112 112),Z711,Z711⟩,⟨Z1548,Z7751,Z1548,Z1548⟩,Z2278,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z6500,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1808,Z2666⟩,⟨⟨Z329,Z4092,Z329,Z329⟩,⟨(R u121 Z1271 121),Z6987,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2003,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5081 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1435,Z7405,Z1435,Z1435⟩,Z2178,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z736,(R (R Z5601 u48 48) u112 112),Z736,Z736⟩,⟨Z1589,Z7834,Z1589,Z1589⟩,Z2342,Z3428⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z6585,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1871,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z365 68),Z4452,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z7028,Z1328,Z1328⟩,Z2027,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z590 68),(R Z5233 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z7455,Z1500,Z1500⟩,Z2204,Z3237⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5710 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,(R u64 Z1622 64),(R u78 Z2393 78),Z3496⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3808,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,Z6784,Z1105,Z1105⟩,(R u117 Z1917 117),(R u53 Z2762 53)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4664 u48 48) u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u91 Z1377 91),Z7190,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 Z2086 57),(R u57 Z3013 57)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1531,Z7691,Z1531,Z1531⟩,Z2233,Z3325⟩,⟨⟨Z864,(R (R Z5818 u48 48) u112 112),Z864,Z864⟩,(R Z1658 u128 128),Z2440,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),Z6193,(R Z942 u27 27),(R Z942 u27 27)⟩,(R Z1760 u100 100),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,⟨⟨(R u78 Z269 78),Z3878,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u120 Z1223 120),Z6935,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z1971 u118 118),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨(R Z514 u27 27),(R (R Z4995 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1421 91),Z7251,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2159,(R Z3099 u128 128)⟩,⟨⟨Z715,Z5519,Z715,Z715⟩,⟨Z1557,Z7759,Z1557,Z1557⟩,(R Z2292 u100 100),Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z6544,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z1816 u100 100),(R u120 (R u114 Z2693 114) 120)⟩,⟨⟨Z334,(R (R Z4164 u48 48) u112 112),Z334,Z334⟩,⟨(R u121 Z1279 121),Z6997,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2009,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z5120 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1446,Z7431,Z1446,Z1446⟩,Z2183,(R u64 Z3172 64)⟩,⟨⟨(R u77 Z744 77),Z5612,(R u77 Z744 77),(R u77 Z744 77)⟩,(R Z1603 u87 87),Z2356,Z3467⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3746,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z6689,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u53 Z1885 53),(R u53 Z2729 53)⟩,⟨⟨(R u68 Z372 68),Z4508,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,Z7044,Z1335,Z1335⟩,Z2031,(R u121 Z2976 121)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1505,Z7459,Z1505,Z1505⟩,Z2215,(R Z3260 u128 128)⟩,⟨⟨Z790,(R (R Z5736 u48 48) u112 112),Z790,Z790⟩,(R u64 Z1626 64),Z2412,Z3503⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z3833,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1124 u118 118),Z6845,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z1933,(R u53 Z2819 53)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4668 u48 48) u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u91 Z1384 91),Z7198,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2102 57),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z5340,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨Z1535,Z7695,Z1535,Z1535⟩,Z2238,Z3341⟩,⟨⟨(R Z888 u50 50),Z5837,(R Z888 u50 50),(R Z888 u50 50)⟩,(R u65 Z1692 65),Z2445,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),Z6316,(R Z966 u87 87),(R Z966 u87 87)⟩,Z1782,Z2634⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R Z1229 u87 87),Z6942,(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z1977,(R u57 Z2918 57)⟩,⟨⟨(R u91 Z525 91),(R (R Z5029 u48 48) u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1425 91),Z7255,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2164,(R Z3103 u128 128)⟩,⟨⟨Z725,(R (R Z5544 u48 48) u112 112),Z725,Z725⟩,⟨Z1567,Z7764,Z1567,Z1567⟩,Z2316,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z6553,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u4 Z1827 4),(R u120 Z2699 120)⟩,⟨⟨(R u4 Z341 4),Z4264,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,Z7004,Z1300,Z1300⟩,Z2014,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5158 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u13 13),Z7440,(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2187,Z3203⟩,⟨⟨Z749,(R (R Z5635 u48 48) u112 112),Z749,Z749⟩,Z1612,Z2379,Z3472⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,Z6728,Z1087,Z1087⟩,(R u117 Z1900 117),(R u53 Z2736 53)⟩,⟨⟨(R u68 Z379 68),(R (R Z4562 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z7079,Z1339,Z1339⟩,(R (R Z2055 u48 48) u56 56),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z5246 u87 87),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1513,Z7483,Z1513,Z1513⟩,Z2220,(R u64 Z3268 64)⟩,⟨⟨Z811,(R (R Z5769 u48 48) u112 112),Z811,Z811⟩,Z1643,Z2416,Z3538⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z3840,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1135,Z6886,Z1135,Z1135⟩,Z1942,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z464,(R (R Z4672 u48 48) u112 112),Z464,Z464⟩,⟨(R u91 Z1389 91),Z7209,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2119 121),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z689 78),Z5350,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1539,Z7735,Z1539,Z1539⟩,Z2242,Z3355⟩,⟨⟨(R u114 Z897 114),(R (R Z5850 u48 48) u112 112),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u65 Z1703 65),(R Z2449 u112 112),Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27509 ok27509)
