import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s30295 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 95665967775790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646789) (lf 1022408385884373028) (lf 1646789) (lf 1646789)) (node (lf 15638241481) (lf 8560009908611962896406) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646761) (lf 8926494774) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 125351037239350) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756332327052) (lf 1022439175700070488) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023635) (lf 6789194540624220913696) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 94564442800156) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 119855224160346) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 7231979437793722482700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 8560136023695180660784) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 119854284357660) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 1022424877485293588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 8191291195521168441358) (lf 69825364418639) (lf 69825364418639)) (lf 3342661))) (node (node (node (lf 1204359) (lf 125353386082332) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 981880384600621102) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 1022431475763118118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 8191183113528157863958) (lf 2056431) (lf 2056431))) (node (node (lf 24740957921293) (lf 113258758373454) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 981886981670387770) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 6051198665889813790732) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 8560136014899087638560) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 95665967710236) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 8456732784) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 6493929531958414721038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522847) (lf 7969930291925018607676) (lf 3522847) (lf 3522847))) (node (node (lf 33537050976269) (lf 8456634396) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107381) (lf 1130506870629826582) (lf 12685107381) (lf 12685107381)) (node (lf 6510288977) (lf 7010483405318030360596) (lf 6510288977) (lf 6510288977)) (lf 3211609))) (node (node (node (lf 1613957) (lf 94566926483500) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 98962489393204) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1044959919931719728) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 6493974574551758274586) (lf 1941733) (lf 1941733))) (node (node (lf 113811198697611) (lf 125353251864672) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524477583) (lf 981897974907617358) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540187664) (lf 8191029985643268849676) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 135255501242552) (lf 6789194542823244169252) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 2214797335) (lf 6442893340) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 1022439170599796748) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107521051) (lf 7969687072256372719630) (lf 6107521051) (lf 6107521051)) (lf 3457325)) (node (node (lf 6375563287) (lf 94564442882092) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 1022418280818081818) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 7010609506107596963860) (lf 130307766132901) (lf 130307766132901)) (lf 3424613))) (node (node (node (lf 598041) (lf 981883683739484212) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 1035926877187604532) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1022439173955239998) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 7010609509406131847194) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 126452897906790) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 117656066457686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8560009903114404757516) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7010591501604692099110) (lf 3227907) (lf 3227907))) (node (node (lf 12416458905) (lf 113256140750876) (lf 12416458905) (lf 12416458905)) (node (lf 1515689) (lf 1022425976594284558) (lf 1515689) (lf 1515689)) (node (lf 53332690034775) (lf 6936768483318561112078) (lf 53332690034775) (lf 53332690034775)) (lf 3277113)) (node (node (lf 6509830169) (lf 1026915281362780204) (lf 6509830169) (lf 6509830169)) (node (lf 855787295642878112) (lf 1130494776672829472) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805189808295) (lf 6936669408524805292054) (lf 135805189808295) (lf 135805189808295)) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 9060614149) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 837765196658720814) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1022421580024102948) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 6936723451720333836310) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 102263641866298) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 1035953265466703926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 1130531064717836382) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056371) (lf 7969786161343779700768) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 94566321848348) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 126451354222688) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 8191210129628363997196) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 8191210149419573297200) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 126450683084828) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1022439171136667668) (lf 1548349) (lf 1548349)) (node (lf 122610245099727) (lf 6936651393026784149524) (lf 122610245099727) (lf 122610245099727)) (lf 3260743))) (node (node (node (lf 1597579) (lf 7516422151) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 95665833902126) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1044959919260631078) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8191201127926667378710) (lf 1859755) (lf 1859755))) (node (node (lf 9887652997285959254020) (lf 1026938371845161046) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 102262098362426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 7010429357724455305228) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023639) (lf 7969849211738563002400) (lf 2023639) (lf 2023639))) (node (node (lf 3691192343) (lf 963869282075574300) (lf 3691192343) (lf 3691192343)) (node (lf 103916265447589) (lf 1022401787203895308) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438467608) (lf 7305586271203111387150) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326241) (lf 8191237178713918963774) (lf 3326241) (lf 3326241))) (node (node (lf 2214813719) (lf 8043564137036567134252) (lf 2214813719) (lf 2214813719)) (node (lf 103916332548268) (lf 1022425977131155478) (lf 103916332548268) (lf 103916332548268)) (node (lf 12986944728738332016672) (lf 8560009907512451268628) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342681))) (node (node (node (lf 319495) (lf 95666572099630) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 8043618184630142189620) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1022431476971077688) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 7674566195271317061658) (lf 7584211047) (lf 7584211047))) (node (node (lf 927837190414786694) (lf 9060614240) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015105872015) (lf 113257214640206) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912791167120) (lf 6789095450437302304780) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007675) (lf 8560081973902582349860) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 8321941532) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 1022399588314824718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331868874) (lf 6493974567954688507918) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211569)) (node (node (lf 4228046863) (lf 837764096207568940) (lf 4228046863) (lf 4228046863)) (node (lf 12819308721) (lf 1130507970409906202) (lf 12819308721) (lf 12819308721)) (node (lf 1062977070778040484) (lf 8560136008302017871892) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457383))) (node (node (node (lf 1253511) (lf 1035926879402246196) (lf 1253511) (lf 1253511)) (node (lf 3959775267) (lf 1035926878798266420) (lf 3959775267) (lf 3959775267)) (node (lf 14027415749) (lf 1022431477776384068) (lf 14027415749) (lf 14027415749)) (node (lf 13577312605488510992432) (lf 8560136011600552755226) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 9060712560) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526761) (lf 117656066588758) (lf 97318524526761) (lf 97318524526761)) (node (lf 14161584277) (lf 7305649320498383061004) (lf 14161584277) (lf 14161584277)) (node (lf 3383707) (lf 7674701309857208188966) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 113258019799068) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 1022439170734014478) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690001999) (lf 6936804512115580141582) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 1335331) (lf 94566456623148) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1022420480244023328) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 8191048005539336503318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 102263641554972) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 8412643134799017001006) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 1022435873675477028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 6789194535126662774806) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 102263507877946) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 126452293746742) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 6051171644292049518604) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126035161941164210) (lf 7674674284960909033504) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161240211) (lf 837765192095219740) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 8456634464) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 7969930265536739541004) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293461) (lf 7010609525898806263864) (lf 3293461) (lf 3293461))) (node (node (lf 1946378253) (lf 1035953265466703900) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 1130488178931875862) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967062734) (lf 6789095454835348815892) (lf 14967062734) (lf 14967062734)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 8321728519) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1026916381008625710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 1022421580829409328) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 7969849206241004863510) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 774698310208405636) (lf 119855693693018) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 1035930177198932026) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 8559955859918876213260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023609) (lf 7969885240535582031904) (lf 2023609) (lf 2023609))) (node (node (lf 84023517546404981246148614) (lf 1035926877187244060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777897163571364) (lf 1022413881831981068) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777879) (lf 8559964868217642598414) (lf 1777879) (lf 1777879)) (node (lf 3260709) (lf 8191327250706466537534) (lf 3260709) (lf 3260709))) (node (node (lf 2214780943) (lf 783720901618548780) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 999881587292880918) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 6789149498030877360148) (lf 1892579) (lf 1892579)) (lf 3244381))) (node (node (node (lf 1368199) (lf 95665833492485) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 837768495193604148) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1130507972691607612) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 7010501423015074758682) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 8456503303) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 113258154295374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151123) (lf 6051252709085342334988) (lf 5839151123) (lf 5839151123)) (node (lf 8389500989) (lf 7010609514903689986084) (lf 8389500989) (lf 8389500989))) (node (node (lf 5973155865) (lf 981886979388424220) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 1022405085873045518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 7674566188674247294990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 10551960982613844508694) (lf 981879283209945132) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1564833) (lf 1130517866014703642) (lf 1564833) (lf 1564833)) (node (lf 57731273252903) (lf 8191237155624174780436) (lf 57731273252903) (lf 57731273252903)) (lf 3457387))) (node (node (node (lf 1253509) (lf 117656670355510) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 102261024309302) (lf 11611234443) (lf 11611234443)) (node (lf 14027366541) (lf 1022431477910601798) (lf 14027366541) (lf 14027366541)) (node (lf 958515) (lf 8191210137324945391642) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 9060728956) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 119854284406874) (lf 11879702673) (lf 11879702673)) (node (lf 118761350267028) (lf 7674638245168773726220) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260681) (lf 7010591507102250238000) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 1026938369496236060) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 1022401787740766228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338127) (lf 7674692289463813898254) (lf 6510338127) (lf 6510338127)) (lf 3309885)) (node (node (lf 12013838499) (lf 7600869301964008489006) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 1022424878290599968) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273498665) (lf 6789122477532624715798) (lf 57731273498665) (lf 57731273498665)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 6442680325) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 8043744282121173909550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 1022420480646676518) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 6936804516513626652694) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 963883579015348302) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 927843786141843514) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 7674485122781442850828) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 7010609512704666730528) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 1026916379263352860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 125352782299236) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 7010429358823966933006) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 8191237175415384080440) (lf 3277079) (lf 3277079))) (node (node (lf 2214830101) (lf 126451354222620) (lf 2214830101) (lf 2214830101)) (node (lf 68723570810925) (lf 1022408384944848918) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338081) (lf 8191048004439824875540) (lf 6510338081) (lf 6510338081)) (lf 3293521))) (node (node (node (lf 565253) (lf 94567060471852) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 95665834033198) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022431476434206768) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 7969885235038023893014) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301985295) (lf 119855693922394) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 8043744299713359953998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 6493929530858903093260) (lf 62128917192783) (lf 62128917192783)) (node (lf 1908953) (lf 8560226086891635212320) (lf 1908953) (lf 1908953))) (node (node (lf 117657945956486) (lf 102258474139676) (lf 117657945956486) (lf 117657945956486)) (node (lf 846777897163456660) (lf 1022424876948422668) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777817) (lf 6789095451536813932558) (lf 1777817) (lf 1777817)) (node (lf 3227943) (lf 8560226107782356140102) (lf 3227943) (lf 3227943))) (node (node (lf 6375612431) (lf 810742498443296812) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1130491477735243802) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 8191147083631627206676) (lf 57731139018789) (lf 57731139018789)) (lf 3375457))) (node (node (node (lf 204817) (lf 95665967710215) (lf 204817) (lf 204817)) (node (lf 15637749925) (lf 981883682330198068) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1130525564877914172) (lf 1663171) (lf 1663171)) (node (lf 8523735087) (lf 7010555466210603302938) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 125353251962980) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 981902374833176662) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 7010483400919983849484) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 6936768496512700645414) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877015) (lf 102262098051100) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1022413881966198798) (lf 12416622745) (lf 12416622745)) (node (lf 8389402653) (lf 7010501416418004992014) (lf 8389402653) (lf 8389402653)) (lf 3522871)) (node (node (lf 1318945) (lf 1026915279752134700) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1130525562596212762) (lf 1548449) (lf 1548449)) (node (lf 131407277777095) (lf 5903651740395191353366) (lf 131407277777095) (lf 131407277777095)) (lf 3441009))) (node (node (node (lf 1384593) (lf 9060483126) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 117654187327542) (lf 12550758563) (lf 12550758563)) (node (lf 114362766885004) (lf 1022435876628267088) (lf 114362766885004) (lf 114362766885004)) (node (lf 679987) (lf 7010501426313609642016) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 837764092583575580) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1026940570130219098) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7674692288364302270476) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7305757426680649449520) (lf 3195149) (lf 3195149))) (node (node (lf 119859250946194) (lf 117656200593436) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399583387) (lf 1022413882368851988) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376087639) (lf 7969849201842958352398) (lf 6376087639) (lf 6376087639)) (lf 3195205)) (node (node (lf 1351717) (lf 810743598894448686) (lf 1351717) (lf 1351717)) (node (lf 1459221259681832964) (lf 1022435873407041568) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282128667113555558440) (lf 7305631311597431685142) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 837765194645454894) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369576645) (lf 1022413883442593828) (lf 15369576645) (lf 15369576645)) (node (lf 15638241449) (lf 7010501420816051503126) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793767374980) (lf 8321941511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 7516979254) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130525566756962392) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 6936768493214165762080) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 1026915279751708700) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 125351842578528) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 7305766414088694906892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 119855089664028) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 1022425976996937748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054863) (lf 5903633724897170210836) (lf 6376054863) (lf 6376054863)) (lf 3162439))) (node (node (node (lf 1597575) (lf 126450682527751) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1026916379263762478) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 1022435873809694758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 8560117995003019984918) (lf 1958091) (lf 1958091))) (node (node (lf 80999653353768227677749252) (lf 981902375437156438) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 981886981804605498) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 6493920523659648335884) (lf 122609439695047) (lf 122609439695047)) (node (lf 7986798647) (lf 7231979448788838760480) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147957909) (lf 98959670804508) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995749) (lf 1022395190134030348) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 6789077437138304417806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211553) (lf 8191291220809935880252) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 8456732700) (lf 1946329101) (lf 1946329101)) (node (lf 12685107373) (lf 1022421579084578838) (lf 12685107373) (lf 12685107373)) (node (lf 6510288929) (lf 7674566191972782178324) (lf 6510288929) (lf 6510288929)) (lf 3227993))) (node (node (node (lf 1105927) (lf 810743599498428462) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 98964368441396) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022420481854636088) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 6789122479731647971354) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 125353386082400) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155279) (lf 981897975981359182) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078722576) (lf 8559964867118130970636) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1024123) (lf 6936768495413189017636) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 125351036895260) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 1130525561656688652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 8191048001141289992206) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522861)) (node (node (lf 4228079631) (lf 94566321930284) (lf 4228079631) (lf 4228079631)) (node (lf 12819316910) (lf 1022420479841370138) (lf 12819316910) (lf 12819316910)) (node (lf 128108474179749) (lf 7674692292762348781588) (lf 128108474179749) (lf 128108474179749)) (lf 3457381))) (node (node (node (lf 598057) (lf 98964972765236) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 98964368785460) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1130525565012131902) (lf 13893197963) (lf 13893197963)) (node (lf 131407076245678) (lf 7674692296060883664922) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731956877) (lf 126452763705446) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795126800) (lf 117656200675414) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 6936714439023520940044) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 7674674288259443916838) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 1026933971449659420) (lf 14563942553) (lf 14563942553)) (node (lf 1515673) (lf 1022431474152505358) (lf 1515673) (lf 1515673)) (node (lf 53332690034767) (lf 7010555459613533536270) (lf 53332690034767) (lf 53332690034767)) (lf 3309881)) (node (node (lf 6509830161) (lf 1026915281496997932) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 1022413883174158368) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 95666437472284) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 7896134300734210031662) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 7010510428015306260502) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 1026922978548154426) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 125352647884854) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 5460875833932270125068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 8191147090228696973344) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 94566456066076) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 126452159529056) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881943) (lf 8191237151226128269324) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 8191237171017337569328) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025429) (lf 7516979228) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 1130525562193559572) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610177982670) (lf 7010438369321756573716) (lf 122610177982670) (lf 122610177982670)) (lf 3293511))) (node (node (node (lf 1335443) (lf 9060614172) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 95665968119854) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1022418282294476848) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 7231979443291280621590) (lf 2056395) (lf 2056395))) (node (node (lf 9887652997286160605188) (lf 117656670568534) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709976289488437388) (lf 102262903668794) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 7674512144379207122956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781975) (lf 8191210140623480274976) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 981883680853491740) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 1022405085738827788) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549287205854838808) (lf 7674521152677973508110) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3178789) (lf 8191246185913173721150) (lf 3178789) (lf 3178789))) (node (node (lf 2214813711) (lf 783720899605282860) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 1022431474689376278) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 6936714443421567451156) (lf 827491) (lf 827491)) (lf 3391835))) (node (node (node (lf 581639) (lf 1035923580867362862) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 837768493180338228) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1022435875017654328) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 7969714100451206758426) (lf 8523751535) (lf 8523751535))) (node (node (lf 927837190347636870) (lf 8926494816) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458745999) (lf 113258019946574) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 6936669403027247153164) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 6936804524210208047140) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 8456159260) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1130485979371716622) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 6789122473134578204686) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244337)) (node (node (lf 6375530511) (lf 837764097012875308) (lf 6375530511) (lf 6375530511)) (node (lf 12819308705) (lf 1022424877887946778) (lf 12819308705) (lf 12819308705)) (node (lf 1044961022799544484) (lf 7674701299961603538964) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539303))) (node (node (node (lf 1384583) (lf 98964972896308) (lf 1384583) (lf 1384583)) (node (lf 11745468587) (lf 98964368916532) (lf 11745468587) (lf 11745468587)) (node (lf 14027415693) (lf 1022435875822960708) (lf 14027415693) (lf 14027415693)) (node (lf 13577312605488510795824) (lf 7305766421785276301338) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 8456634373) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 117656200806486) (lf 11879702701) (lf 11879702701)) (node (lf 14564237461) (lf 8191093036038052151308) (lf 14564237461) (lf 14564237461)) (node (lf 3178761) (lf 8191210143922015158310) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 113258154016796) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 1130525561790906382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 7010591488410552565774) (lf 69825498701911) (lf 69825498701911)) (lf 3473723)) (node (node (lf 2617548835) (lf 94566456721452) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1130506871300915232) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8559982887014198624278) (lf 1908841) (lf 1908841)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 113258757996572) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 8486430111093989425198) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 1044959919126413348) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 6936768487716607623190) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 102262903357447) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 8322416694) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945547) (lf 6493893502061884063756) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566565) (lf 7969822190140798730272) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 927837185984806940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 8456732768) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 8191327223218675843084) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326229) (lf 7674701319752812838968) (lf 3326229) (lf 3326229))) (node (node (lf 4093878299) (lf 125351842578460) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 1022405086409916438) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967029966) (lf 6936669407425293664276) (lf 14967029966) (lf 14967029966)) (lf 3457359))) (node (node (node (lf 106501) (lf 9060712476) (lf 106501) (lf 106501)) (node (lf 1035923583082487942) (lf 1035923579323858990) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 1130507971886301232) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 8191210135125922136086) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 119855827910746) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 102262903799866) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 5682272791614206427148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577798361) (lf 8191246169420499304480) (lf 16577798361) (lf 16577798361))) (node (node (lf 118207768879251) (lf 98963563118620) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163571348) (lf 1022418279878557708) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384969) (lf 5903651735997144842254) (lf 14564384969) (lf 14564384969)) (node (lf 3309861) (lf 8560262132181328658494) (lf 3309861) (lf 3309861))) (node (node (lf 4228128791) (lf 6862999537914772619308) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1022439171270885398) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 7010510426915794632724) (lf 1859779) (lf 1859779)) (lf 3277149))) (node (node (node (lf 1630343) (lf 95666438111278) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 8486430114392524308532) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022425979681292348) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 6494001596149522546714) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 9060728928) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 113258154393678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761491) (lf 6493974566855176880140) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347516) (lf 7674701308757696561188) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10268893333) (lf 102261024309276) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445192728) (lf 1130491476929937422) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389402715) (lf 7969714093854136991758) (lf 8389402715) (lf 8389402715)) (lf 3473717)) (node (node (lf 10551960982613844508686) (lf 8486484153190006341676) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1548473) (lf 1022435873004388378) (lf 1548473) (lf 1548473)) (node (lf 108203214782563847118798918) (lf 7674737328758622568468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391))) (node (node (node (lf 1384581) (lf 119855693643830) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 102262903357494) (lf 11745452195) (lf 11745452195)) (node (lf 15906513037) (lf 1022435875957178438) (lf 15906513037) (lf 15906513037)) (node (lf 974931) (lf 8560145018799807512602) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 783720896249823260) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 119855089713242) (lf 11879686313) (lf 11879686313)) (node (lf 14094467220) (lf 6936804511016068513804) (lf 14094467220) (lf 14094467220)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868939) (lf 1035945568885194780) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124557991190806554) (lf 1022405086275698708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620447) (lf 8191201123528620867598) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 12013854883) (lf 8043591159733843034158) (lf 12013854883) (lf 12013854883)) (node (lf 1459205866317692932) (lf 1022425977802244128) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129454243913) (lf 6936696430122569564182) (lf 62129454243913) (lf 62129454243913)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 6442680327) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 963865986091106350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1022421580158320678) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 7010591492808599076886) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 981897977524863054) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 963872581281824826) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 8190993956846249820172) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 7674692299359418548256) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 1035923578652311580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 126452159610982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 8191020979543525720078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 7674701321951836094524) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477261) (lf 126452159528988) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 1022413882503069718) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690018385) (lf 6493974571253223391252) (lf 53332690018385) (lf 53332690018385)) (lf 3342673))) (node (node (node (lf 1155205) (lf 1026915281966759980) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 95665968250926) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1130522265537675312) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 8191246163922941165590) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 119855828140122) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 963883576398102606) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 6936651388628737638412) (lf 62128917192777) (lf 62128917192777)) (node (lf 1908921) (lf 8191327234213792120864) (lf 1908921) (lf 1908921))) (node (node (lf 117657878806662) (lf 113254932594716) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638441930791) (lf 1022425976460066828) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 6936669404126758780942) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 8560262136579375169606) (lf 3260711) (lf 3260711))) (node (node (lf 6375858209) (lf 810742499248603180) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 1022407285701640218) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 6936804515414115024916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145))) (node (node (node (lf 335889) (lf 95666572345390) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 981883683135504436) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 1044959920737026108) (lf 1794251) (lf 1794251)) (node (lf 7449731119) (lf 8191147086930162090010) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 125353252061284) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 981902374967394390) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 7674566187574735667212) (lf 14698602707) (lf 14698602707)) (node (lf 14093884496544365527102) (lf 8191147093527231856678) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805780629) (lf 102262903357468) (lf 10805780629) (lf 10805780629)) (node (lf 1515701) (lf 1022418280012775438) (lf 1515701) (lf 1515701)) (node (lf 191323345518682) (lf 8191093037137563779086) (lf 191323345518682) (lf 191323345518682)) (lf 3178809)) (node (node (lf 2214830105) (lf 94566322274348) (lf 2214830105) (lf 2214830105)) (node (lf 1515697) (lf 1044959918455324698) (lf 1515697) (lf 1515697)) (node (lf 135805324288199) (lf 6051225692985136201750) (lf 135805324288199) (lf 135805324288199)) (lf 3457393))) (node (node (node (lf 1646737) (lf 125353251864630) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1035945568885194806) (lf 12550758539) (lf 12550758539)) (node (lf 1062963874826322060) (lf 1022439175163199568) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 111830139851395718072385586) (lf 6494001599448057430048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 927836086473162780) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1035947769519194202) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 7969840193544191967244) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7674692308155511570480) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946186) (lf 119853210615836) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911276699) (lf 1022418280415428628) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 8191210130727875624974) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 55528894341157) (lf 837765192095285294) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 1022439171941974048) (lf 1614019) (lf 1614019)) (node (lf 13282160193960348811304) (lf 7674566193072293806102) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 113258757996549) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 8412553062806469427246) (lf 95119098552483) (lf 95119098552483)) (node (lf 1876165) (lf 1022418281489170468) (lf 1876165) (lf 1876165)) (node (lf 1049465172316979368) (lf 8191093041535610290198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 9060712502) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 8322285622) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1044959922616074328) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 7010555469509138186272) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 1035922479140667420) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 125352647884896) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 7674701295563557027852) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 7674701315354766327856) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477275) (lf 119855223881756) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224218816401005428890) (lf 1022431474555158548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604055) (lf 6124994653782087483412) (lf 8523604055) (lf 8523604055)) (lf 3211591))) (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1035923578652721198) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 1130522264866586662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 7010609507207108591638) (lf 1958059) (lf 1958059))) (node (node (lf 9887580933094851559428) (lf 117656670437462) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 1026922976333529146) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 6789068428839538032652) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986667575) (lf 7305766425083811184672) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 837768490630152220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 1022398488668962828) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 6936651389728249266190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 8191327249606954909756) (lf 3244321) (lf 3244321))) (node (node (lf 4093878293) (lf 783720896786710572) (lf 4093878293) (lf 4093878293)) (node (lf 103916399665325) (lf 1130507970141470742) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510223393) (lf 7969714097152671875092) (lf 6510223393) (lf 6510223393)) (lf 3277145))) (node (node (node (lf 122887) (lf 95666571755566) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 98964502659124) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022421581366280248) (lf 14027399365) (lf 14027399365)) (node (lf 1941677) (lf 6936696432321592819738) (lf 1941677) (lf 1941677))) (node (node (lf 927820697673220230) (lf 126452763508832) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131403519221903) (lf 981897976786665550) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 5903651734897633214476) (lf 14027448521) (lf 14027448521)) (node (lf 1040507) (lf 7010555471708161441828) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 126450682740764) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 1044959917515800588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 8559982882616152113166) (lf 122610245066907) (lf 122610245066907)) (lf 3457327)) (node (node (lf 6375563279) (lf 94566456148012) (lf 6375563279) (lf 6375563279)) (node (lf 12819341473) (lf 1130506870898262042) (lf 12819341473) (lf 12819341473)) (node (lf 130307497435301) (lf 7969840197942238478356) (lf 130307497435301) (lf 130307497435301)) (lf 3408231))) (node (node (node (lf 79791760605869320014184452) (lf 1026919680013271092) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 98964503003188) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1044959920871243838) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 7969840201240773361690) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 126452897923174) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8486529212276024311894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 7010501415318493364236) (lf 14564352197) (lf 14564352197)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 1035941170838618140) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1130517865209397262) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 7674638246268285353998) (lf 69825498701915) (lf 69825498701915)) (lf 3326265)) (node (node (lf 10625756950164750401552) (lf 1035922480751755308) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 1130500274231050272) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 7674539171474529533974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 95666571690012) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 8043708253324154880046) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1022425978070679588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 7674593214670058078230) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 102263507779642) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 125352782102582) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 5534662810227242549260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859763) (lf 6936804522011184791584) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 810743593928343580) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 126452293746784) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 7674737324360576057356) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 7969930285327948841008) (lf 3227925) (lf 3227925))) (node (node (lf 1946378261) (lf 8322285596) (lf 1946378261) (lf 1946378261)) (node (lf 33539064504349) (lf 1044959918052671508) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610177982670) (lf 8191029990041315360788) (lf 122610177982670) (lf 122610177982670)) (lf 3342663))) (node (node (node (lf 1597587) (lf 8321728517) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 8486529190285791756334) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 1022420481317765168) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 7305766419586253045782) (lf 2056363) (lf 2056363))) (node (node (lf 11610988683) (lf 117656670666838) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 102263037886522) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 7969660049559096819724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023657) (lf 8560145022098342395936) (lf 2023657) (lf 2023657))) (node (node (lf 47832447000599) (lf 98962489376796) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 1022407284762116108) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 7969669057857863204878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 7969930293024530235454) (lf 3195173) (lf 3195173))) (node (node (lf 4228128795) (lf 783720900679024684) (lf 4228128795) (lf 4228128795)) (node (lf 34638576148527) (lf 1130517865746268182) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 7010501419716539875348) (lf 843875) (lf 843875)) (lf 3490139))) (node (node (node (lf 1171591) (lf 95666438012974) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 837768494254080052) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1044959920468590648) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 8191075029336124031002) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 9060712544) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 113258154164302) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 7010456379322219577356) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 7010591500505180471332) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 927843783054671900) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813337) (lf 1022401787338113038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331803290) (lf 6936696425724523053070) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260721)) (node (node (lf 6375858199) (lf 837764097147093036) (lf 6375858199) (lf 6375858199)) (node (lf 1564857) (lf 1022425977399590938) (lf 1564857) (lf 1564857)) (node (lf 1062975421309026468) (lf 7969849205141493235732) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309929))) (node (node (node (lf 1646727) (lf 98964502642693) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 98964503134260) (lf 11611234467) (lf 11611234467)) (node (lf 13624713357) (lf 1022439174357893188) (lf 13624713357) (lf 13624713357)) (node (lf 974965) (lf 7674701303260138422298) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 8456732677) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 117656200904790) (lf 97318524526737) (lf 97318524526737)) (node (lf 14497235140) (lf 6936768482219049484300) (lf 14497235140) (lf 14497235140)) (node (lf 3211529) (lf 7969930279830390702118) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 981902372551442460) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1044959917650018318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338135) (lf 8191183109130111352846) (lf 6510338135) (lf 6510338135)) (lf 3506491)) (node (node (lf 11208532131) (lf 810743594062610478) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1022421579755667488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 6051252714582900473878) (lf 62129454243941) (lf 62129454243941)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 927837188266770478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 1022413883576811558) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 7010555464011580047382) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 102263642095674) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 8456634422) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 6936615359831718608908) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 8191183119025716002848) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 981880382318559260) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 1035953267077333092) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 5534689832924518449166) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 8191210153817619808312) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 125352647884828) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 1130491477466808342) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338137) (lf 7010456383720266088468) (lf 6510338137) (lf 6510338137)) (lf 3211601))) (node (node (node (lf 172037) (lf 9060728860) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 1035923580129165358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1022424879364341808) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 8560145016600784257046) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 1026940570734198874) (lf 5301739535) (lf 5301739535)) (node (lf 34637770711055) (lf 102263038017594) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 5903633720499123699724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577798329) (lf 7969930276531855818784) (lf 16577798329) (lf 16577798329))) (node (node (lf 83573018345606) (lf 98964368424988) (lf 83573018345606) (lf 83573018345606)) (node (lf 828761849185206420) (lf 1022420478901846028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384921) (lf 6125012664882062114830) (lf 14564384921) (lf 14564384921)) (node (lf 3162407) (lf 8560289153779092930622) (lf 3162407) (lf 3162407))) (node (node (lf 6375612439) (lf 8043591158634331406380) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 1044959918186889238) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 6936768486617095995412) (lf 1859747) (lf 1859747)) (lf 3342685))) (node (node (node (lf 598023) (lf 95665967710213) (lf 598023) (lf 598023)) (node (lf 11879653541) (lf 927840487606960180) (lf 11879653541) (lf 11879653541)) (node (lf 12175256455500754599946) (lf 1022431477239513148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 7010510430214329516058) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 1035953267547095140) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 981902372954128470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794259) (lf 6789122472035066576908) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529118) (lf 7969849213937586257956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 1026922976333217820) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 1022407284896333838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510305309) (lf 8191075022739054264334) (lf 6510305309) (lf 6510305309)) (lf 3522869)) (node (node (lf 10551960982613844475918) (lf 981879284283686956) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12685025441) (lf 1130522264061280282) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798886) (lf 8191291198819703324692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473))) (node (node (node (lf 1646725) (lf 8926265398) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 102263037575222) (lf 12550791339) (lf 12550791339)) (node (lf 15906414733) (lf 1022439174492110918) (lf 15906414733) (lf 15906414733)) (node (lf 974899) (lf 6493992592248802672672) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 810742494416699420) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 119855223930970) (lf 11879686289) (lf 11879686289)) (node (lf 14497120404) (lf 7010591487311040937996) (lf 14497120404) (lf 14497120404)) (node (lf 3326217) (lf 7010609521500759752752) (lf 3326217) (lf 3326217))) (node (node (lf 102264984453258) (lf 117655261069340) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 1022407285298987028) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 7231979438893234110478) (lf 52232909938767) (lf 52232909938767)) (lf 3547567)) (node (node (lf 12013887651) (lf 810743596881182766) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1022431475360464928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 7010483406417541988374) (lf 62129454227529) (lf 62129454227529)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 9060483100) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 981880382721572910) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 1022424878693253158) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 7674674279463350894614) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 113256140750855) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 981886979791339578) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 5682263784414951669772) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523800663) (lf 7969840204539308245024) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836931263069331460) (lf 95665028186140) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93091568025196665124454420) (lf 126452293828710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 5682272792713718054926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408159) (lf 7969849227131725791292) (lf 3408159) (lf 3408159))) (node (node (lf 2214830093) (lf 126452293746716) (lf 2214830093) (lf 2214830093)) (node (lf 68723570745373) (lf 1022418280549646358) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018337) (lf 6789122476433113088020) (lf 53332690018337) (lf 53332690018337)) (lf 3424599))) (node (node (node (lf 1220741) (lf 94566926385196) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 95665968349230) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022439173015715888) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 8191291199919214952470) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 119855693938778) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 963883577471844430) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 7010438364923710062604) (lf 62128917192721) (lf 62128917192721)) (node (lf 1777849) (lf 8560262115688654241824) (lf 1777849) (lf 1777849))) (node (node (lf 1253401) (lf 117653515976732) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1022431474018287628) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087579) (lf 7010456380421731205134) (lf 6376087579) (lf 6376087579)) (node (lf 3309863) (lf 8191327260602071187536) (lf 3309863) (lf 3309863))) (node (node (lf 1812127759) (lf 810742499382820908) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1022408385213284378) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 7010591491709087449108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795))) (node (node (node (lf 598033) (lf 98965106638900) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 981883683269722164) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 1022431477373730878) (lf 1663115) (lf 1663115)) (node (lf 16040911055) (lf 6936804518712649908250) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 125353386279012) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 1026938369496318038) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 7969714092754625363980) (lf 14430134467) (lf 14430134467)) (node (lf 115457101795695841518534718) (lf 8560081975002093977638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393365) (lf 102263037575196) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1022420479036063758) (lf 12416622761) (lf 12416622761)) (node (lf 191321466421276) (lf 6936723447322287325198) (lf 191321466421276) (lf 191321466421276)) (lf 3211577)) (node (node (lf 2214830097) (lf 94566456492076) (lf 2214830097) (lf 2214830097)) (node (lf 1515681) (lf 1022407286104293408) (lf 1515681) (lf 1515681)) (node (lf 135805324288167) (lf 6493947550754970746902) (lf 135805324288167) (lf 135805324288167)) (lf 3482023))) (node (node (node (lf 1384601) (lf 8926396470) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 119853210615862) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 1130525566220091472) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056439) (lf 7010510433512864399392) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 963864884028997660) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 119855089844314) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8191201122429109239820) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7969840213335401267248) (lf 3260685) (lf 3260685))) (node (node (lf 981886983751221386) (lf 1026940568519524380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 1022420479438716948) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 8560145012202737745934) (lf 6376087631) (lf 6376087631)) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 95663954509870) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 1130525562998865952) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 7969714098252183502870) (lf 15638257893) (lf 15638257893)) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 126452897726469) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 837765196524503086) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1022420480512458788) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 6789149499130388987926) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 9060728886) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 8456503350) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 1044959923018727518) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056403) (lf 7674638256163890004000) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 94565516541980) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 125352782102624) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 7969849200743446724620) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303))) (node (node (lf 2214830107) (lf 125351037239324) (lf 2214830107) (lf 2214830107)) (node (lf 9224227823600260169882) (lf 1022435872601735188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604047) (lf 6789077440436839301140) (lf 8523604047) (lf 8523604047)) (lf 3227975))) (node (node (node (lf 1335435) (lf 7516422149) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 95665028595758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1130525563401519142) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 7674692293861860409366) (lf 1859787) (lf 1859787))) (node (node (lf 9887652990688889487364) (lf 117656804655190) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 1035930175722487866) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606491847) (lf 6936642381429482881036) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023655) (lf 7674701306558673305632) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 927840484519739420) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1022399588180606988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 7010438366023221690382) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 8560289152679581302844) (lf 3277089) (lf 3277089))) (node (node (lf 4093878285) (lf 6862972516317008347180) (lf 4093878285) (lf 4093878285)) (node (lf 12685058221) (lf 1022424877619511318) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 8191075026037589147668) (lf 53332287299617) (lf 53332287299617)) (lf 3293529))) (node (node (node (lf 188423) (lf 95666437881902) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 7600896326860307644468) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022424879901212728) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 126452897726560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 981897976920883278) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448465) (lf 6493947545257412608012) (lf 14027448465) (lf 14027448465)) (node (lf 1007707) (lf 8191147092427720228900) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 7516635164) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407757334) (lf 1022398488803180558) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610245001371) (lf 6051252710184853962766) (lf 122610245001371) (lf 122610245001371)) (lf 3522863)) (node (node (lf 6375858203) (lf 837764095133827116) (lf 6375858203) (lf 6375858203)) (node (lf 1564861) (lf 1022421579353014298) (lf 1564861) (lf 1564861)) (node (lf 1062977070778040516) (lf 8191201126827155750932) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424615))) (node (node (node (lf 1187975) (lf 1026919680147488820) (lf 1187975) (lf 1187975)) (node (lf 3959808043) (lf 1026919679543509044) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 8191201130125690634266) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 8926494832) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 1035945570361720918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564352149) (lf 7231862344203410636812) (lf 14564352149) (lf 14564352149)) (node (lf 3547567) (lf 7010609516003201613862) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576596) (lf 113257214492700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 1022435872199081998) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 8191147080333092323342) (lf 6510338139) (lf 6510338139)) (lf 3359035)) (node (node (lf 10805772432) (lf 94566322405420) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 1022418281220735008) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 7969687076654419230742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 9060139036) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 927837187193028654) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1022431475628900388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 8191102048734865047574) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 102262903357445) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 126452159529014) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 5903597691702104670220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1728691) (lf 7010591498306157215776) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 95661135872028) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 8322416736) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 7969885229540465754124) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 8191327243009885143088) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 8456503324) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1022401787874983958) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967062742) (lf 5903651739295679725588) (lf 14967062742) (lf 14967062742)) (lf 3244363))) (node (node (node (lf 1597603) (lf 8926494748) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1026916380874407982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1130506872374657072) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 7674701301061115166742) (lf 1663147) (lf 1663147))) (node (node (lf 11611021453) (lf 117656804884566) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 1026922978078392378) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 8191020978444014092300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023641) (lf 7674737335355692335136) (lf 2023641) (lf 2023641))) (node (node (lf 5838921751) (lf 1026919677798285340) (lf 5838921751) (lf 5838921751)) (node (lf 103915996881045) (lf 1022408384273760268) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054346862616) (lf 8191029986742780477454) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3227941) (lf 8191291221909447508030) (lf 3227941) (lf 3227941))) (node (node (lf 6375612443) (lf 783720901484331052) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 1022435872735952918) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 8191093040436098662420) (lf 1876195) (lf 1876195)) (lf 3195229))) (node (node (node (lf 1237127) (lf 95666572230702) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 837768495059386420) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1022421581634715708) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 6936714446720102334490) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 8926511200) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 113258020077646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 8191048000041778364428) (lf 5839151171) (lf 5839151171)) (node (lf 8389566525) (lf 8560118002699601379364) (lf 8389566525) (lf 8389566525))) (node (node (lf 5972959257) (lf 963872580610506780) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1130488178395004942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 7010483402019495477262) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309873)) (node (node (lf 6375858191) (lf 963864884700430380) (lf 6375858191) (lf 6375858191)) (node (lf 1564849) (lf 1022431474957811738) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 8191210134026410508308) (lf 1892455) (lf 1892455)) (lf 3391851))) (node (node (node (lf 1187973) (lf 98964502642695) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 98964503232564) (lf 12550774955) (lf 12550774955)) (node (lf 15906513093) (lf 1044959921273897028) (lf 15906513093) (lf 15906513093)) (node (lf 958563) (lf 7969849208440028119066) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 8926511228) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 1026940568519573594) (lf 11879702697) (lf 11879702697)) (node (lf 14497235092) (lf 7010555458514021908492) (lf 14497235092) (lf 14497235092)) (node (lf 3227913) (lf 6936804530807277813808) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 117654187327516) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1022399588717477908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 7010609502809062080526) (lf 69825498701903) (lf 69825498701903)) (lf 3522875)) (node (node (lf 11476967587) (lf 6862999539014284247086) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 6493974572352735019030) (lf 57731273498697) (lf 57731273498697)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 119855827861532) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 927837189072076846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 1022418281623388198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 8191147084731138834454) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 102263037575173) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 8456732726) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 7010402336126691033100) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 8560118000500578123808) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 95663954444316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 125352647983204) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 5903624714399380570126) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 8560145035292481929272) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477269) (lf 125352782102556) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 1022407285433204758) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 7674539170375017906196) (lf 6510338129) (lf 6510338129)) (lf 3244369))) (node (node (node (lf 303109) (lf 810742499852582956) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1035923580263383086) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1022425978875985968) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 7674737329858134196246) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 1035947769988956250) (lf 3154239499) (lf 3154239499)) (node (lf 91277957943850287122169894) (lf 102263038115898) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 6051207673089068548108) (lf 1712209) (lf 1712209)) (node (lf 16577667257) (lf 8191291205416773091360) (lf 16577667257) (lf 16577667257))) (node (node (lf 963853893275631750) (lf 98964502642716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846776247694688404) (lf 1022421578413490188) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777865) (lf 6493947546356924235790) (lf 1777865) (lf 1777865)) (node (lf 3211559) (lf 7969930297422576746566) (lf 3211559) (lf 3211559))) (node (node (lf 4228128783) (lf 810742497369554988) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1022405086678351898) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 7010555462912068419604) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 598021) (lf 95666438127662) (lf 598021) (lf 598021)) (node (lf 12416524453) (lf 981883681256456244) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 1022439173821022268) (lf 1695947) (lf 1695947)) (node (lf 8523735119) (lf 6936768489915630878746) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 981902374027870294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728707) (lf 6936696424625011425292) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 6789194543922755797030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 1035930175722176540) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1022408384407977998) (lf 12416622761) (lf 12416622761)) (node (lf 8389353501) (lf 6936714440123032567822) (lf 8389353501) (lf 8389353501)) (lf 3424567)) (node (node (lf 10551960982613441822734) (lf 981879285223211052) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1548465) (lf 1022439171539320858) (lf 1548465) (lf 1548465)) (node (lf 108203214782563297027211302) (lf 8560289130689348747284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408241))) (node (node (node (lf 1253521) (lf 6442893319) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 113258019799094) (lf 11745452171) (lf 11745452171)) (node (lf 129756332376260) (lf 1044959921408114758) (lf 129756332376260) (lf 129756332376260)) (node (lf 811091) (lf 6789140497428692369440) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252850316) (lf 94561624227868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 1026940569324912730) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 7010609501709550452748) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 7231970450385677025328) (lf 3178765) (lf 3178765))) (node (node (lf 119857170497674) (lf 117656066375708) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648923) (lf 1022408384810631188) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 7674701296663068655630) (lf 69825364451415) (lf 69825364451415)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 810743598760230958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459221259480481796) (lf 1130517866417356832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454227497) (lf 7231844335302459260950) (lf 62129454227497) (lf 62129454227497)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 125351036682247) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8412697177994545545262) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1022425978204897318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 7969822184643240591382) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 113258758144078) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 981886980865081402) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 5903624713299868942348) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 8191201133424225517600) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876947) (lf 95665833492508) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 126452293927014) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 5903633721598635327502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490079) (lf 8191210156016643063868) (lf 3490079) (lf 3490079))) (node (node (lf 4093911069) (lf 8322416668) (lf 4093911069) (lf 4093911069)) (node (lf 11658900734477227884572) (lf 1022420479572934678) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 53332689952801) (lf 6936696429023057936404) (lf 53332689952801) (lf 53332689952801)) (lf 3178841))) (node (node (node (lf 1351813) (lf 94565516541959) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 837768490630168628) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1130525564072607792) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 8560289131788860375062) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198713999) (lf 119855828156506) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155303) (lf 963883578411368526) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632502259728) (lf 7674521151578461880332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15638143161) (lf 8560289137286418513952) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677910037) (lf 119852807667740) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 1022435872064864268) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586587) (lf 7674539167076483022862) (lf 6107586587) (lf 6107586587)) (node (lf 3326247) (lf 8560262142076933308496) (lf 3326247) (lf 3326247))) (node (node (lf 4228079639) (lf 837764092583657516) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 1022413882771505178) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 7969822183543728963604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845))) (node (node (node (lf 335897) (lf 927840488345157684) (lf 335897) (lf 335897)) (node (lf 15637881001) (lf 1026919677798645812) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1130522266477199422) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7010591495007622332442) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 125353386295396) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 117655261151318) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 8191075021639542636556) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 6936804525309719674918) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 981897974504865820) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 1022424877082640398) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8191102044336818536462) (lf 1826911) (lf 1826911)) (lf 3227961)) (node (node (lf 6509830173) (lf 1026915280557473836) (lf 6509830173) (lf 6509830173)) (node (lf 1450145) (lf 1022408385615937568) (lf 1450145) (lf 1450145)) (node (lf 128108608413863) (lf 6789095455934860443670) (lf 128108608413863) (lf 128108608413863)) (lf 3391859))) (node (node (node (lf 1646745) (lf 8321941509) (lf 1646745) (lf 1646745)) (node (lf 33538393350187) (lf 119854284357686) (lf 33538393350187) (lf 33538393350187)) (node (lf 129755929673868) (lf 1044959922079203408) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023651) (lf 7674593220167616217120) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 981879282806915100) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 119855224062042) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 8560136003903971360780) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 8191201142220318539824) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 1035947767908483100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1022421578950361108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604059) (lf 7969930266636251168782) (lf 8523604059) (lf 8523604059)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 95665833558062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 1044959918857977888) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 8191075027137100775446) (lf 15638257833) (lf 15638257833)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p30295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c6d04f2b9af63cbc2428f2aa0f3007c0108176a0ef0d6c19c46e98d861ba283ac5ad0caa1a8c83a5073876a41ca83ac2230ba941ce32c86d78d861b5a838c1491f7141be349863b0da71b0c36947418fba1d02836c189176d3d3601e803f1ed11fe61338f4c85170a2c31846d78da61fe436b47938fba1e4a835c5770da941a63b38cd7031239123b3c181032a332a374c6e90ecd418e01e803f20c5419e18586908f871b2413383ad06d51d4e3e187dd0ea541960fd8c06a0a708e461447c780ca414c05547918f8e1f943c8506386b60cd2830c5310a35417e3ee87c2a0bb19442e946ef8fc61bbc0325037a06e01925cac6930c7616ac19a833303f20e242de86d3057f1f043f287f0845f0afc1174b4b972a2dac5a7851703522d2a5cac1b103562e4428b8bd88fbf2ff45dc8b530a2e06f45ca47158fce1c5233dc7ef0fbe19ea82dc48509fa226282cc7a10e171fa43855057937a0e3c4e65055886614ba829d0430dd9414639281e4a09f413c2b085630aca2afa827d04f159a15d4571504f8aee15ec55d504d9582160456a4ab98ad615bc55c46f982b204d2083c1070df1412e21084b48eaf1f943ab50498d2e1f863f287e10cf51e8e3f187a28e071f9c38150478d361944290851f0abe101c36e8fe30ba51dae3e4876aa08b0eb454b50438fd21be2820c3b1076a27fa81fc0f30105230e46088c3010540f629786f180ca1bc43d25037a06e1bba81dc437029e169c29784c320731e8c81bc7e30f2d1cbe3f1872ea06b03a4041417b82ca020a0bcc17b004a05e2819c24103f940c61f583e709d940be184830708b9408635290208f3b1f943ce502d81ea020a3b7c7750edd1f263ee87c89f931b241d88fc88fef1b2417f83af06d51b5e3fb87670d8a1b5c33a836aa0573ddc3f550299fc218c27e5c5ad1f95409e34d86510da9409607380c4a047189c345854ea04304bc1a4501f8812174a80ec30709da0fec018501b830e06646ca5019880a11fa80bc45708ed3fae22480829e8b1b347a183851e8a0c1c1848feaa02b1bc40324f438d9a18bc13c827b1e85404e392875f8fc61d7a808c7a70ec71edc3b147d18c961b52309c7d10c253fa6366868f060e0c247f485508fdb1b342a5868f070d1b8e37187ec8dd31ba43f586d2a01f1b3413a83c10705403620284769fef3fdc3ce500b8d1e13ba36dc6c50db54026366827b02e60e12803c07b00fe079a802c6570db5400e0978e328f771a7c36c46e58dca1eea7dbc0651f6e0d52800c10902ed3ffe084813a9ffb192c7bd4ffb86960b641f0452389ae1364018451d8a461a0428e4ff98cb21b1434f83bb0dad3fde3f287fc88bf118c22f80309f8b11847e24ff58d8a1a6c32886d68baf16b42eb4ff38b62197420d86ab0bd13fc622b8fd89fdf094c12685c89fdb16c42da822e9e933d2436a47ad8dca1eb23d5c7ef0f553fae2338fe988ca00c222ec45d08b200c27b7cf6f0f553f9e01681769fcb17b42ea4fe39f9e1ff27f0c5b30b6a00c27efc69d0b021b527eec24b048a3b327edcf470fa93f663228fa09faf192c7eac6c50dad3f4e2d786431f413f4616d866a8e8f1fe43fb46e78dce1d1a7e7c7e50f8d3f3613182db056d1f3e3e786129f9710242eb4fc18dba3f0415b4fc985fe0daa7e3c26705fe0dca7e2c4db0a911b5636286d49f8711dc25b86668ff31fe43f547458fba1d127e0c7450fba1ffa7dfc22d0cbe08c27dec051045a197c7c04fbb807604140924fb986a601947dbc7610de31f4c3784fb587ce107a7d9c03f049a07b410c40b180760a5c05841078fd21c8a082c107020a1a427d8c30106fd3ac6341868f0a353abe7578eb108563ad2757c42d086e3aba7d7c03d02ba020a7c8c5df08863e427d6c1ed042d3eae02983e908ae10727d4c3930ed13e9e752842f1d593e9632086049f472fcc2158bf48947128c1f4841c884b10947d184230842125c1f384769f4710f421f8476884b128c2124fa18d9a09bc3184f9f8cba115c3184f9180a23e427cec05104a2020a7cdc10302493e660ba817706fa151c3184f97820605740924f9584d6191422d86309f2701ec03c80671f2308c401784209f1f10fc24b84c89f1b014c22180829f17044426a81769f13040c19681249f0f3e0c7c2c64505453e0e01d80b08e5b1fa4396401b80a2006a7c0c24d00a207b41184f7f857e3dfa00dc2310036020a7bfc051049e08ca3c1c7e70f053df61b0836301053dee362869f077a1b727bcc44d01053dde3fc87669eeb1b1417f869f06e63d5436b4f7388b63dc636584d50a913dbe37187fa9e833d042a84f518d963d427b6c6cd04de0e8c1c14f6b8d8a0ed432c82670db63d541b74f6986020cda2e3c5af0b8d3d9e26a8f658d96116c2a74f6386b60cca7b0c16f06e51ee67a387b89333266458d4f5f825e07427aec20f01053d3e3658f4e9eb71b2c26d858908c215427acc5af080a17327abc6950c7e0e643694f5189aa153a7a5c6c51ead1da63628f510dd21fac7a587690dc61fec7abc6d90db619b430386d29e970db43388f4a9eab1fec7a9c7ef0ed13d4636287670fee0db433a86d89e9f136c23085890a913d3617e836a933315644cc4f4b86de18243694f498c261fec3e7c7ef0f9d3d1e3fc87f69e8b153c34783849e87153c7a0c4e109c600c2212c3e90849) (ReplayFast.packedGroup 6 0x1a5c2de513b877a1eda308c61106e544e61df86d8a26f0efc89b47d3871e1f4a89bc6590db544d61d190e2a26709ac153513184d60b4a897c26b0c610c6e0fd831a93bf18ec31f89de89bf0c0426f8fb0a25b16dc1fa512b86ee1a42894c2232041449e3a591258ebe0d52891c08b0061448635385e89467196451951098782442288fc6571ef544760a98134a237084c2e451199fc641d288bc5ad0d461f8288ac3010701444e1d78ab4a22309ec1c1510f8bd61792886c3d91cc1442e10985cca21309d4868465b8172196c15c5107835206b4718510582763ffc0858380a2070bfc81051018c5e0a9a87fc3af21fb0bfc1b650fb82b204e287cc0eb08f529365268a6b071a2aca526c39b072a293287bc251046543d603c807d03cd26e64dc839b072e279a4dcca6b073a26e2814c17302e20df481450f389a613ba878c3fb09d943be0b5836ca1db0c0419950eb87ae0b3a874c1550269439e32185cc95072a0c5494fbb8cc218c2541cfbb1505439626a8f6702e63d82871c26f06fd43861808690a06f40dc26050df86ee05e253fca830aa629fa86ec26f21a1436e13c90d984f6148a86bc08f1f05435610482a2a1a7116c2a450c78d4e431a868c3a11f61433e2fe904a9fef0f0485445019fee1402863c5fd1fdf178c2f386150cbe3fbc863822ca19b135427650cb8e8e1b4a864c1f10429431e0f685c8a18b0f9c20e50c38da640ac1b650c189a613b205ec277017a0b4a85fc253045942f61f9878100c942ee26a840109d9100e32084030b8d42e633d87faa16f09d416b50b58126030a859c1092163055c09a50af84be1812856c74f0dd942ae0ae8124a15309d41bf50a785fa0db2852c30b004e05d2065c0930195428e0828124a143037484fc6ed0e9e0b922eac24b047a175284ec4d521371014276509988ae4036320900ca10f024c0625081821205d283fc2f105de020a82ec2fd06e5412e32084050b8d411e07480c8a07703cc0f35033848e3ee280fc25d0c09407617a82f301053f36084813485cf1bb43a782e69f8f136c2a44fc184ce0dca7ddc559128d12b631184ac9f130f9c2104f758d8a411a7b0c30920391f1e01987c6972b1b0c5ca4f418d8a3f0204bc04d012d2d2e00f904a8fbf2d2c3ef47f982b63eea3f7c6cb1e811fa606f903a8fcf1a8480f442580a610923f2c6c91ec11f8e1d88f748fbb1b1484345d58b5a17523edc6cb20fd1d9e0cb87668fa71b243fc47cd8b5a4172117c051045d1f0635490808f7f00dc81947bd8c9e3f323ddc3ad1f8d1ede36287ba8f6b05747c4436f8d920dba2ddc5ab0b75045e01a81168ba716b42e941ff806e07fa100c037040107f601b81fc87ef00e41fb43f380720fca1fac03907e9029e01980a6815300cc05440a38066028a052c033014902ae01980aa8263011c098411b806a046a05dc0450175089e0248226844b0124112411d806a04721fcc03907f1080e01b8202823300d408c440d80961032207c04b081d102e025840a8823012c20846d98d8a1b623c4c7ef0f7d1df63e9877c8e771f4c39d47318fa61cc237ec7d30df91d363e9874c8f0f1f4c3c440158fc600523bdc7e30ef51ce63f187388e1b1f8c38647758fc61e1a3acc7750eb11d563ba87548e871dd43a147218eea1c8238fc7bd0e3d184e3ee86128f5f1f743ed47518fca1d423d4c7e50f811dce3b987b48f031dcc3c0479b8ee61ea23c7c7730f351e363b9878c8ef31edc3e647718f6e1dc23a7c7b70e9d1cf63db873c8e671edc39947358fd21eba37ac7e90ef11b7e3f386de8de71f9c39a44558f1e1152032c6f500c91bb637980648dd71bb403246e18dd6019200ac6e1002940160fc85be9fcb19242d68fe48dbb1b14802436b8d920daa1b9c6c906e50db6364836c86e31b241b846c78d8a1b722a1c6c70a8516f62d585bc8b7f16ac2df50838b66420a37cc04f0df1409602690249f8b1b2c7e24fbd849a3ef27dfc0511f7d02c607680b09fdf16bc7f74fb580a63ed27ffc04f1ffd3f7e32b8fde9f631b347d844a380a6128a7d6c24d1f593e5e01e8f969f23094c7c84f9b807a3e6a116c051045908c60288230846b014411a442180a6108220fc053083d1076029841c8847014c211423380a208ca10bc03f042d1536365854c8a971b2c2a543878d9a0e1a2a8c6cb0aa1152636585488a9f1b2c2a741f78b6a07da1f6c5b307d9049601e8124818f013406340cb809a032a2f4c5b10bd104de02781368277013c09d4139809e04e2064c04d0191030e02680c2818b01340624135809e04d22e4c5af0b91172e2d785ca8bcf16c42f345e58b6217922f1c5b10bc5085601f8214843b00fc10e4219807e086210dc03f04350dfe366837e87031b341c043838d9a0e0a1c2c6cd07093d5e3618f568b9b16bc2e6508f809a423a844c6c32111408e36590229fdb01447f65087877e161484346df8dbe005284bc0e11f71025e0618095012e18c284ac4210b660fac34844df8c5209ec13c869109bb137426f8030a12718a4313809d1fc1424676c8eef067e384a2eac6510ba9423e0748495012e0312846c04d00a20b42845c63d03f60a22579c5730afe2bca844c6c70d8a2c02843c6550d361b72825c02908c6412a842c5310a39420e220844707d9420629a8520a0ff1354348507d83320674657507b99b2)) (q (ReplayFast.packedGroup 6 0x15c1fb85050d220c8c15682b1045a39f2282c0530d1e14142fe909487ef004c73c82590a2a00fc7c684311d4e03a46a7805700aa368404f84272302085c2e785df04fa39f483d8a0f23150c8e18680551b42004c73c806106463a640d09175023a1c343a543f180a609646d0803f013e0254754806100ba2fb45f784e50b860f9c83d8691023a07c4387821700621bf413e8085014500460098e7904b202547548bed17de004475184e50b861a441f1c1f1043100460098e7904b2145401f8f8d00aa368404f84311d4e03a46a780570432085413e907b0b6e021c030805d01461bec386877b023200441fb4057810e01540098e79013e0254754805d00c6109c5f68bef005e07a40f681f11cfa1a44158850520f610842e780a50e6e089a02ac0131cf200fc04a8ea90a2a01742138bed17de0154723808909d6139c7518435085206447568ea5014a096402986fb01061dec02b85db020a1a44101c327024907fe126822c80ab004c02a8e7880af46042db83f707c614c421040558a2a00fc16c87b51f360cbc1f04013812a3aa402e842717da2fbc1418203231236848c98ea3085210c47528ea700ae004c02a84e7034e029c74c8087064a353c348849b0bb6143421140558a2a3e6c8cc4013a3263a8c1018283002646246d0919104a639f40f5806300a9015e8c98ea304060a0c00991891b4246441298e7d03d6017403180ab00ab1bec37b872f0f7e07fc18683f10a2a015c02a81251f3603e436f80891c8d464e8c48da1012a13ac7545191807a025475485151f1a3a9421484eb1d45462604f811520f646228c7c0fb22f5283e030805d0016003c507518984060a0c04a8ea900c246243879190a31301748ca42038506027c04a8ea900ba3ab47d384351d4613ac83d82030df602aa101c09f012a3aa421a8ea309d641ec6d0851500c21c3408c80f901f637d4287813680270a0c0098ead1f4e10e421a8ea71d4603a46a78087012a3aa421384eb2312368407d8df50a1e131c86240138506464c75184311d4e03a46a780131b42467c8ce80951d52018c8c78202a33f464c75184311d4e03a46a784291d4a0a0c21385b72302173c2ef8e7d03d6462a8cec087013e017439786fb20f6028a009d1931d4610c475380e91a9e021c141805d00261cbc37d80a6802701e48c98ea308623a9c0748d4f0026003c2148ea50506018c21381ff0b6e46042e785df231639f28c0c0790c09004e04384291d4a0a0c02e8063233a028c37d86f70e5e467c0ff81e9002607ac73e85df2301467e2148ea500ae015421385b707e21b7c0f58e7d0bbe18128cec0951d5214545f68bef09ce069c0c88e991c8e3e6c192919b8d661a428ccc1911c8d464e14191930012465e04f80951d52018402e84eb1b4241ec08c870f232b1bf405551938506027c04a8ea900c201742758da120f6028c37d870d232304748c7c3170d7e3a3a8c4c09f012a3aa4030805d09d6368483d8a0f814607be8a28118812b10dc753809501de33640748d4f01ea3a1403c8a0f1bea10cc7518041085a3a941f3805308763ab42138bed17de11a423784c7083a107c35585cf0bb2177c3188e7d03de462c0f481eb1cf2170c10b8271037a134c0188691021e391a0f7c27d050639e42e181ef042d02565078df508663a8c2168ea507ce014c21b8ea708763ab428a842717da2fbc7f5825304b2097c12e8e7d1cf23a3c74281eb067e11c4234846f19b20a0c8c48d4f0936107c2ec80950c61462602e80630562021c8c48224a31b03f40c48118941f10b4752805308663a8c21b8ea708763ab428a805d084e283c7da84830936353c23884c719b23fac043825304b2097473e8e791d0a0ac4141917722fe029a04ac0950189462e02e80630562021c1139189814e1cde8218736941f10b4752843b1d5a109c21b8ea708663a8c1f391891d5616540298515141e462c2ff8feaa31710dc2638ea6941f10b4752843b1d5a176421384371d4e10cc75183e72312177c73e8eab099203a407a8d4f05aa3a141588a0f0b0e28aa8c4c4970a2e107228ac5390a2a46240a984eea313109c29c8ea9085a3a9421b8ea700ee13246fa849709363aac0e58d4ea307072c6fa45158a723aa42198ea309d214e475484331d4610dc75385151bea10b475284271b4203ec8bd8d4f0936460a28ac5391d5210b47528515230f043409d518588e241ea8c1c3e721e61072399c09902ed08060308063040204743998710a303015c02a86df03d608c473e517fa0861c128becd4f22f73684030805d08e2336483d8087023245140525179884e10ac2188ea5218a3a8a8bbc087017545d602e8063050a0b828b9c08b01c603128b8cfd522df3d541b5516d84aa08627f5c0411fd545ae80a80650e321e340988011081545a626d851ea2cf36d46d58283194d0afe15f85ba8ceb19d41b5516581a60344743516381be03546a45161886e31fa7facc731846174464247cd8d363fd47f187cca2bf1a0c347851ea2bb099c15c4f89887a3e228adc1eb03f9456614a8216a2af00a47c1515580f6079a8a9c1550271032607280c8a2a31974318514f811a05da8a6c09302ed452e32c86c6a29306f46a7511785f6445a8a3c387061204ea8a2c6fd0e1d450e0848136a283098c32d4f418cb23d0289fc65d0d56106c2f1513d83f6) (ReplayFast.packedGroup 6 0x1b2c202904b0c8242742e684f3064e466a488c2050c6e24441c486d30d2a0e844fa4911840a18dc2ab89110da61a544fa8a2306021014320910b143a116c804847f08ee03bc7c14911873a0e6c4fa89111445245638f81d092231904202910b135524361098643054523ce3c487d69087084c3218f58840b210c1028389143d202e320847708fe171c07786030c02020a102c8f31086154c2ac880d1016244448a8919217613547b3906f09da13bc8c5838f07f6040c322890d06b6048c80e891b015e02b40418031040a27ce181833092370aac153820904e200c2479c63713e63f0c42185590aa61b3c4868f57101a202c48a88f3123213547b3845b21ca05c40b984ed0a9244d47f083ef0abe0eac3ed890f0f6e1a9c3ff891b20be40162f685ba9f871b4c2ac8695121927ce42189f3143f41bc2ac85531233246484e891493e715644f949a9870a09bc4d449f3871227cc421864b143e1ffc7ea8f4d8d3e243a50fc30106b60cc40fc8333101a3d3431b864b20be1ebc50f89190d2616fc2de83ef0bd613b47aec6810d81287e09084052096190410685eb08ba3f0a50cc695071e1b4a421c55913e6210a505cfdb0da927ce1de890e9087154c2ac864b0a62282c36d87ff0f5e3d7431b89f30da641bc34a8a1f108527ce2a985590c9614c450586db0ffe417c7ae85370a7218dc1c486cf13e60c347ab8a19122a1354279804107de101440688f31232407413786450b7e07e41514a19922a3e6c7b349f38d9e0e242a985590c9614c450586db0ffe1ebc82f8f5d0d9a18dc4f98a1f121a3d3418090050242203448a90091fc22862802c4f31ed20fbc8024a1f89aa24524f9c8430d1e139c26a8a1f13e6412c4f8c6bf0665210e421918509e5210e48c84eb007a1b342d7904b0c8217ac359919b0b9a199c082830103e212dc25c884313e2117c23b4a198d5e1a42505c55f0ad615bc2b28a0b1432463e2308f70a30b101448c4f5d8c6e192c2ac8553230a3d748c5c911072623ca7aec9151eba0e3c4884f5d9222192c7b38169071214dc29c8f5d04c21f8c4874f5d8c8a2034405890d203a0a9c15180af1eb94616369866d0ce23f543fd8f53230a24424d4cf671351462620284f2a30b0db40b48f671229446e321911a89bf1b3426f4b099fb6199a4ccc99916111d6683a82230f961d641a45183821604348cd5151862e07f27d5c421083a3eac8a8517d826e45ee086810b0d2145e604580e31f0645cc061917588ae1984248512f9f4a1b82890c0fb02351206890860488f3120430d8478a12b0c1c13c838487e310a41f2811907e20fca7d3c5d1044d1e3606f8797097e120c8b9473f8ba2089c208878d0e7d3e963798225055a030a507c49508de18c2286c5db0a1a10823dfc0d70066011c07d86eb0e161cda3dac61d0c5e11f239bc1950231188e07e8181023114563c6871a89670f941f944ad895a12ca282c0ef0991108e221842289cb1a0427744a38c2a188c23e44918c8a44ba1f8c7810e250c8e08486f8840310bc37740f788d611cc3184095848600dc02381432029018e0a580fb09fa04c2030c6a70d21004e272869080230044742801301ea3a9c21c8ead08623a8c2158ea501da33640738d4f010e01e404a8ea900c2017421380630a0e128c27584050d7e368483d847d1d1e029432286fb0e1a04741868317043a39e2031c0111d0a004c07a8ea701ce353c2158ea5012a3aa4755806322f2143c8c1406380223a1400980f501da039c22b84b10c2a11f2009c0111d0a145421380131d4610d421484311d5a3a94753825d1f1a00ec26484990936124423f861d1f4a19142ef82d705ed004e0088e850a2a01040098ea7085610e47528ead04ba3e32009c04100223a1404a8ea90a2a109c009825d0106013c0268df51a9e13ac8c78da080273e9c0088e85084e010428a80530106095473c824f1cfa07ac12d8e8f0026336475680951d52018402e806309d636848c28317040204742f787090e1e1bcc37e8227014a0ab404280871a9e015624d80c68023004466c8013012a1ae475440139d5a10e421a8ea708e23a8a008c055002639e401f82d90a2a109c008802b004203e41918259010603dc6a780e91d4e10c475185c3232e09f410b40f78042109c01f851504b2020c07c809f016603dc1f88ea5085245ec75143f189b2109c5f68bef07e2141236fc10f0d21141612c802b005a10842ed85fd0d220c1410c4323802203e402a80131cf200fc04a8ea90a2a109c7568fa7087210d47538ea322fa009401080e90936031c04190c51f6a197c114850d0bc9004602a80131cf2027c21380111d5a3e9c21c8ea720f60c8c03c824d0a0a353c24d84c88a0b39f475684351d463e9c02a8da10a2a018402e8427010e0fc415890c5090602ec38381370e1a37d41fbc0fb02310c8e7d38ead086a3a8c21c8ea700a600fc28a84270646020a1f8c0951d52141c28791831d550c8e0748d4f1b4202547548427098e45ec86280fb0a1e37d2008c0131cf2096402a8da1013e0254754806100c62fb45f780111d4a10a475184e50b8641ec359869103e20864186831f023a3a3c02bc7110ec60d52008c055012a3aa400886810bb614347c484f28023004c73c82590a2a00fc7c68055012a3aa42138bed17de004418683f11d4610c475380e91a9e))) (q (q (ReplayFast.packedGroup 6 0x8b4068925c8ecf16dc1f2813f008e00d42ee80650f020fd228ac42d08523bf44f88ef680c736d409f8047006a17740318efd089e27c477b83e50a2a13fc77f876700ca1e04896802b250208623b3c02500420064066808302c63a0c06f80d11df6358424f80c48e2f48cc72b451587ca113c02385dd01f2008400c81310a2a1c5c38c85cf0dea4054066808302c63a0c06f87671df54a066da806323e63bf228ac1310a2a103a8f9c305004a008400c802b185a30bc291919a93e300ac2e18219060a27c2031c13f01f200ac03187170e1647cc77b85c304320c3408d51f380c61c5c385813f23e644842db830d043149de22484b31ded177693b8eef04963c0411e8ed9046e00ac6168c2f2502177408251f387ca018c8f983f4a50b058c91a5281a4ee4a04941c30506654a0601592771dde090c761823d1db208dc10c823124ee3bbc12585fd1e0149de93b8f01048a3b0c01582372502412c10c5281846e00ac93b8f01047e3b641188021003200942918c2d185e0c140305277985a30bc93b8db50d7e045493fc021003200ac012927d8a4613ba93dc4fd0a5549e69318d608bbb177411852778d6a04122efc5df046149d62d3859d1df63bfc21f8497083949ce1168ed8a4e307940ca9257a4ae33b2937c18924c149b625480c4a4bb49746b0526b81d63e0a934c0c51ac1499e1ee8e82a4cb08c476c5263836206ac70981091cad498604480a4a4bf10ac205525d85923bd292dc1651f39496639181e4a4af30b461781b124ab45e46b05253820602347b98176a4a306bc0da8e132476395a927c04b0401493600c80210105492e0f8830a802f005c00f8082863f0c7c34852498896125c283841ca48f1aa43538420a17b012c1f290bc8c4719742f2432b828e188a048c32b1f2d023e04780910c614916285923a800b00d40f287230e4a1c2c377800502314046297901106a946ae12691aaa48701f409c5215806a4852920c035029610dc90a523f92aa24bc1c78994881b0f942e8840ca47b021c053523b82b2450a91cc0e31f0548de2698524a46b00ec0758082892b12542508630858b10a41f2840b07e61bd43c242bd857a0b14318523381fa06341f844b3884e1ddc259523181fa0c5c08b522f8506029a916c1590a1604da915c14b02324164294522989521072913c58f0b2611842a752258952421a3c3c4d30a6213c2001c787202a000c20550c5887a12a48624f7981ea3de23b3c44d225a18120c2c767193a0614653522389fa2ed2910c5bd0f121f1290fc0931fc147468e88986a43b48246028c4306322dea90dc0d116c548663328bf494a717445295205862a052408b5053a40a414c60952178632456a90ad0150e1e0462909c0e30116030a908c03f00760aa2905c6290d1a16bc2da82a70546470c905520f81ae0224051520d8b5e16d48b6520b86660862904d20916fa0c4c5ba5209862a0c5c603520798320c545bb5205848a08fc6004c0b807200dc6055203a406065c0c28b70a4072df40c08bc2a403035c06f8b3c865b0cb48e351ffa3fe310411d8c28a3ff092411f8c14a3c311048f051fd830e2f5a5c3c141028e2ebc8d98b86a3f73e6c03491c2a367054c8d951c78b5e16d48e351f997822eec18b8b70a3ef126c20f51f58b722fc28f9c77d0e3147c60258047175147be0128124a3db19fc34585b10b66148428f8497083d47ae2d285a318f147a62d785b523cf096410c51e5893e45ca8f1c7790dd947862d885b30a0e10828efc33f1725470e01e91c2a3bb304c5c683171899476e032878107f147662d785b1126624c42f6892ea3af16bc2d8806d00d618128eac199033a2c928e9cc050b72311a8e8c9890bda262a856d0ad05c1472e0b2808304b6472a8e7c223128147367d982cea397095c15251c98b0e2aea8e3c25704314136827904ca38b2f9c5ee831716e5470e081808d1fc147062d785b1237f01fc03e8604a37b11348ddc0f509911bc63788528a373185430e82d2a36f3ecc8d591b58c86171a8d9c101024946c623084b0a35f094411851ad8202054c09b51ab83da08528d4c2b51db13fbe34185c707ce3fba8d1c30704f20dfa2f4c5e9217e178a727c5cd04b2171a6d5d1a31ecd338e7278ce3031236aa8d3c645055146960b99110a3470074180868f21ca0fec27991a182be3e6a87cc0f321f1467e075847ca33b039485a519988b615322a8c68f0aa1465e34f8fd4a32b16c4355919389a61a428c8d0cb0da91f9e2d687e6840b081448e518b839235328c2c68f0a8a3d0c1c3510b82ae04e286cc7f30f5e199a7f4c0770269081610289208aa315442338fe8840b081448b506b89b6146a828c69d20d5402637790509e9b12dc2f58666840b3d3432585730daa1fec3718205123d3e7e2d88f9e9f871dbc4018fd48e93036417080a320861d227afc305020a0cda4fac26506d526a62f582d90cd124462f5904a908f1a3c84a90d907091096102891120de0e241ce839b072a155c50189f5060226a450e830109aa40240b88847109226ac1ad8fe108b6191419887db0a92082435386a9006210941fd83ec940b09643024919877a3d7a488c91112320e741cd839513de281442189a6943f1a0c19849199222081431b86d30aae1a544fa8a1d09aa3d9c22d891902d21524502855f076e1da248cc5af09aa) (ReplayFast.packedGroup 6 0x2d476185b907ea1bd43d0852a80c736d40318efb08e21d9a031c00d1e02018477e80551b6a16dc03f80628b6f10ec2ee871488d7384c235843f087a3bec77b871b00c23bf46da8047001a3c0421d8055006a177401590150dd61c3c37a912107f20c342db85b904323b0a38ac047006a1c548c1c1e71d051c5606f87148e3730b461785c381b6170a235cdb5033211ac74147158b4e1bc2235c71b09ee384c031c047001a3c040308efd087601546da80350bba03e40128021005630b461781a319da45e491a80eb1ac23e0c295879f0f4a1c5480a813101aa018c77d8fbf045a11ac248471b9c26011c0068f0100c23bf421d80551b6a00d42ee802d083a120c38d91830dde1e5c8f98eff092e3bec2d084bea3e7018477e805501f2008400c84fb036a07040e581cd02623a0c72b8d611dea039485a82c900c6020a8c1c71b00c23bf402a80f90042006401680cd03ba44b40418e831dfe13ec0e081cb039a04c472b8d611dea018c8aac2c921691c6e0168047001a3c040308efd087601546da80350bba1c6438d90150f3644b477f84fb0a5544b620e849724521c5e77d850781aa3582030c0611d061c5c77c8441005a141c20e912d24f1141e28785071c2606d477f512d9d0612a477f81b51c26143c928471780c23a0c02a800d1e0236d42ee80f9009610bc38b8efb089606648968e1302b249340669214a25b018474187171df627c601281b524c63bfc6b08781893e03a40624717809617740068f01085e01546da803500c23a0c06f90150e1e493c37d871702b205947098eef0332018474180df00aa36d407c802b022e0c3418b8ec3042a09f405592568e2f36d401a804b001a3c0421785dd00aa018474180df0dd61bd438b924d088e3bdc1f283f5009617740068f01085e01546da803501be405438780f9005616dc2dc8ec304320c340cc81168e2f01ec02585dd001a3c0421780551b6a018474180df01f21c5c70983f124291c5e6da805500c23a0c0068f0101be00d42ee924f0e4a018474180df00aa36d42d2927080c3008400c816300c2384c38b808301ca35840e483d11de91c5e0b191548b8703543c04061805a30b4617810d0216170c77c844100c1170e0848e57001a3c040b180551b6a00d42ee80210032170c77b844707e248d40418ced019a022435ad24f0df602922e1c1090e2d0d7e35b917a80ab36d40a48eef028e499a006cdb50042003402a814702963a0c2e18efc80c705540b0909080ab018c02a8ec31b6a177407c81190e221d8c1af8efd0d7e3bbc2edc31706a90d7e293927e801b36d46168c2f001a04fc0a5912d1c25003667680631b6a03e4010801902320034066805d01ae036c0678e831df63584226835f01063bf40aa86b50bb63be235ace130e261e6c93d45db804a0aae24d80c4801b33b40318db50d6a03e408c870f0dfa30b461780a5001a02240438e571ac20424088810f1c261a44155919b1df90aae07c85dd242a109c08c8035005a49041558efb1df2126c2ed841e8b87113c94240639b6a018c0cc8e8280c736d403183f11c2601542e18767834633b2155c42d0ecd0a86150861d0555170e09f8ec30bba03e40128021005648d40758f8302c23e1c13e8eef04d60c5c08d870f0e62456c93943f18042042472b818103123a0c67681552469018e2138443089a113c2248ef91df63bf477b814b07e2018c70943f1889e3bf42248ef708863be41f2844d1df601ec01284fd24ee1e0c92f8483090a49a2031c0350bba30b461781091cae0624676917907e2358202acdb500aa384c0848e57031a018a1f8c0d52179018e6da80551c26460c35a89f11d06055403185dd01f200642e192151dee03347c683f11df1460e6168c2f029644b68c18efc8d6b00ac35a45c3985a30bc2e149f19b6a015470981091cae06040a380630bba03e40158c2d185e1ad490a80d701a21e0692a8cec8d6b012c0248ef90bbe3b6228ac0df0302051c2ee80f9004a48540258045035e3be46b0926d1dfd018e02a8e13021604340168c2d185e109c28a8ef90b863bdc2198efd00c3143c030842080ab00b46168c2f00c63be422185c31dee015421984311dfa3bec9248eff06be06d474145c1a08602921afc16301e6493202ac0631df2110c6da813f008e00d42ee8021005601542e08077019a1bbc37d86bf06be3a0c91a80e519da358491e827d250608522e0c0191f1a058c741835f888600b40da8eff0a0e48a493c4055985e30b40318ef90b863bdc6da802b1dfa0d7c2db86b5042a1e042e085b7088604fc02380350bba00940168c2d185e0fe437a87a10dd601541478fab09ee14aa02acced054e036c067826b1df601546b04781827e011c01a85dd019a476a35ac35f0b6e36d46178c2d0b863bdc09f830d22421c3c3be83f886bf018c77c8db5027e011c01a85dd00560864186830522421c3c80a8333003203347c6802b06be08622e1c0250042006401585c30a46086418283330d6a1a42031c02500420064015806324f902d627e813f008e00d42ee802500560f943b39121061a08642db83f50eee1bd43c180b50dd51d9e27e80470bba0094384870f0f06405405ac40b019a120c05a926880c714540318db50056113c4f88ef70f021d9c8f982188f03049c010801900560334041816502c63bbc8488e83067a)) (q (ReplayFast.packedGroup 6 0x3d4c87e45e78a9a153c26d85928b87170c48c45dd86020e847b145c38e42200c7bd44738d9611cc0469023011d04360868476897b161425e45c189c615222dbc39312a514567f083e70d220c1c018441d883a074a286c6352009141e3e887b90b5112f689d8919083b1c7c400440f805200b427081750a9d102e07583f7811a3e0a1f8c3d923450d4631b8a188267099c3f1410d8c8a3e0c23c4057827e0fda006c00d021a13dc02b92431c2504360868ef900ae384c0068081005a30b4617924722f5043602b8e13021604346168c2f026610b42178efd23363c02099c0571c2604046da81091cae063402b8e13020236d4099800d06a23b641268ec304a23bbc0848e572462015c70981011b6a177409987110ec600341a88ed904a23bbc12685db1d850d46025813300ae384c0808db5006a003403e80790bba00942838d61018a120c1a8849f1df60fc476182591e021744208878b0f061de43cf86e10bf604e425e850b0a5a3bf21f8c5071ac2012c205800d00f200940628351093e3bec1f88eef090604cc02b8e13020236d42ee80f9062e045c387871b0005102e02b8e13020236d40848e57185a30bc207435187e23bbc2838d610266015c70981011b6a042472b800d185a30bc1a882591d86102c918840f831245e4676440b801a0d4412c8ec303d60fc477785071ac201e401280c5018619841568483080e17746168c2f0e121e0c379840b044a0f9419d8ef71dea0b1c22b8a0f09550d462838d61001a01e401280c509063c042e884110f0a1c2c1a8813300ae384c0808db501f204621f8c5071ac20094006807901860ab406284830bba095c12f8ec31e0207ac39f435f8a7a25b21a8c0571c2604046da8109031a395a099c0571c2604046da8c2d185e052c0a48efd06be3bba02bcc2d185e015c09f8143028a36d477781331df9015e2868efd0d5e1454777800d024e01e42ee8025185a30bc02b825304b23b648488ec3020a04440f58db51cae0c5c1a8875b1f4a0fc202bc5151dde103c27b800d010200940108019005600b46168c2f00ae10741268ec30b6e3bfc2e08e57020a3d7c291854b1b6a14f40c68317125516de006802d0102103c27b8057245217046b081bd1cad015e28a8eef001a177407c8c2d185e16dc1268ec3020a36d418b8057023517066168c2f022116de77c8c2d185e179c0888f011db2174428a81272122395c6168c2f020a36d40c689448a2b143435e8efc883b107431184208223044436f450d881e13dc0068081005a13f427d8ef91dfe48a46b08507801a498c87a8e8289f3068c235c08708d512ce3208f5888d7033c052428f851e18c2218c70f0235103e2078e8321ea0032207c047024e003403c85dd01f2009401681410352395c088810f020636d401a89f11df6037c20790150dc21c643c18131036a06cc9318eff1dea358485a82c9018a489476c909109063be412f84110ba23c0205ac03908624052006c00d0206040472b8e13016a06a47414413804200640af844b0105103e213843908563c0477c8c2d185e10dc2098efc816b00340ad80b5081e4932209c50d0d21103e0818e570202384c07283f1837a3582155c1bd1c2504ce35b8104816b01ec006806382b6079a030c77707e50156072924c801b018c0848e571b6a0634031813302aa02d40068f0100c23bf421d80551b6a177407c80210032485408c804b008a001c3878ef91ac21df40728083087a0fcc77b4133816a018c0848e57001a3c040308efd087601546da85dd1d0606040998efb0b4e0012099cdb500c6042472b8e83030202d40068f0100c23bf421d8055006a17741558ced01120fc422281330b821baa099c021003200b402580451df2358424d80e9083a04cc04143f180c6043403084f0855736d403181091cae3a0c0c080b5001a3c040308efd087601542ee80f9004a03bc90a804b008a3be41558d60816b104c77c80cd00c6003478080611dfa10ec02a8db501f2008400c80b501060fc40aa8e8301be034406b846b1df6358467684f923ca3bfa05ac50700fe104c77c800d1e02018477e843b0056111477b83e509661e0c28a80b5081d14560128db500aa018477e800d1e0210ec03181091cae104c77c83e50a2a33b406684f91dfe47946b080d12305145606680cf231a358438480c50f06120c24f840b09f23bfa283cc2d185e170c77d4413819a018c01285150266493421f84131df60314283451580c6042472b80551b6a03e46168c2f0a2a04648c683f119da45e421f87168a2b0334031800d1e02018477e843b00aa008400c802d0e261e6c28a8ef7087a020c0aa8e8324ea14ba28ac0cd00c6042472b800d1e02018477e843b1b6a00b42db8e830a2a034477d8d61087e126c20e45b78e261e6c01680630b6e3bfc06680611dfa01540aa924d087e3bec2cd90548b6f145c37a4063801a3c040308efd087601546da85dd01f200b4709804700c648542db84f709f613f477f8ef90deb44b421f8efb01b603546768d610b9f12a48b945b7887611ae08c90590a5502d62e785d124c9018e7098047001a3c040308efd087601546da80350bba00ac2358ef909fa066474180b51dee018c06680eb01ca03cc92786e119da358477d87070f0612148bb8411055a174493940b580c23bf427e800d1e0210ec02a8db507ca) (ReplayFast.packedGroup 6 0x3eea959c0fb242948c634692b287eb10d41fa4f958d963e526d5c2792461008e0118daaa27b0e9c9634fc98d3a3f222ebc69b0bad44be31e913c946b0124897451580a6145250dc2eb25cd285e50d8a350812285a83ed07d1b4e068c66f5309875e0dca983c7af260943be17f83af21dd4c1632684b90ccd4c0e3248666a6030eb44fc52ff9d5206c46bc52fd8dce0aea3e1c2ff0f854bee133836a8c233d4c3d586109fa312e47e852f9897219aa97bc64b0ccd4bd636585b10cbe3e52510c55f1ee526a62aa8a20921b446c4d4890ca5d313b4277840125d11f9613287e4a5e710bc80452b185460a9c1048031256202342a746118c22150a978c7ad02654bbe0d3819f19b14bb622384f2a5d7111427652e98246020a973c26b0545200e33091308f5b05a47b3460b8ede200c3b687ad099a15dc363860b0a854b9628f86ab1df918be31782d0a5bb09949724fc98cae1604363417b85fe0ec40bd86d31f924b72972c64b1df127de1c689f68267196409952e39b42067c6e0514185b64502970c62d05a50ff6320845d07fa00c296fc0b90b0e35ea1fec3fd08ed4b760bd90ca9f931fac3068f771f914b6e2a39028a5b305ac86152d785fe0dca96ac10b027513a632584e8a5a7096c7d752d180ee0bda967c30902e20e020b0c16103cd4b1e17592c6a59b099477c52cb805605d23b5c7bb0ed641d2964c39921954b1e135890c9edf3dbc828475383f644f43a9831ca58b0efc7ea49f5876e27d2961c76702e94b060dc8d6ea57f1894153520ba3e6482c2a445d78ca2175a839c39304ca18fc83952bd84ce0dc295dc2a10c86086295cc6350c254ade1d987d2a56b039406252b38b5e3bec19852b18c5e1194233921100611fde13287f6a55f00fc01e8336a55b106c355865d0bd14aae7428e150362358a954c58515a94a9e11185d684e7408c139854ea39316148e452a5a54a161c2bf8ac0a54b2bd42be8acc814f021c06780a684e7138427182730c614a8e22b847a9e1b1694786417f8ece05fa950c1a119894a7e93f847e8feb010401f85cc8eab1d543fa529d8e1a1e5a94dc6070d214a6688d89968a9b11842a6529782de05ac4c24f358cca3cd294ac6a922d14a4e320847a87eb16e41fa52918ec61bfa4f1c9e30bda2792947c417251b1a9c2f1528b8d061b02944c6410b91419e11187bc805b00b4017906684e709dc1398030a50f136c34848f391e6199a887c1270a490ade3a287af056e19a410f910ea5031bbc3c6527f8c3618bc154527d807e00ec150527b82d605bc4c15279805200b40ba527788ae11f20bfc11102fd49d67458e41038237ba939cd4d1be6072c74f4e959d2a38a40dc8d249d2b06d40d88d728e331c6474a8df10396352a38cc7191c4206e469152719b06369c0e58d16a4db337c64781cb196949a61378301074a0e12933c1b91a41499613a838288db11b423a8630a2ff45fc7de526391e619a292fc64f0cd149762fe92578d4e17927f3c0291fcd4956032878f097d41ee83d8199033a32a220cc053083200c2928c0ef07ed49262f68b1ea48712dc23c5241859e0b343309086a47b026c046847c8fdb1fb4317854ca4731a3c1bb854ea4673ac437c8524a4630c1c8b28386a45f17347278214a1ab09b486a5229a0be1ebc2de82810cd1488688592178272054c199520f8c761a4c2de520b88ce00c28f9c4e108ca15228d3c64508fd465e22d8fd8845709d4180822b041207da3fbc6d320561fda8c1cf5306e545de13782a2a12b459484a508b84c6422a8b8c6d30e8e44ea8b6cf570e8e44da20ec6590b0e02e420e86c6a2d719148d3916d054d4596013802b02ed458e31a85ed2442456a3a1c39904c60b6c7ab908b0e861fd2865d0cb1fa91f4e50c902b0fa5456e2f69074a2b30bf41c690ee93eb0bf41c589f4800b051c002501182a24042000c047000140a636690289eeb16b47ba4f618d1e3d82274c63709d142f621490bca2a3185c9054ef98d3e3be2761c43b1d85170e2c285c29233161448c47bf82821efa896c10122391d6635187588e430bfc39051218c96465a3bdc43b0ef527c60a489f08e2f013c38b511f81b248ba206c4350819103e232840ea1c308e490b4b87829e2e1a39bc1470e6d3e9e11f8fa6a123090c8a850598ae644ea82ac49f208d126622184988bbf094c2ef503f8472456a7e1c183241d1f9e32987e69f7b033c8bb4fb584aa45627d6c0d522c93de607091628bab1a6c2ea49df8c6e277a7acc587223d08be127822e8f771b243dd4f01811648e20f6c1ed1f793bf621e8fb49df700fc7d64ef987623f0c7e4472184ca0ec41b54719836206d46b64607860a1c82274d0cb232d05ee303860922e104c612d817a800713a43484001a2d6000c000871902613bde02381450ddd171e2e382169ddf03a424f90869db319842574ec38496384e0a886ee8ef70544297400780721dec377800707e530be07683f6941f039c85a49f1862e04723dcc19d19751ece08381e48f3f1bf43d9474d8c2a189415147278e9a1c9a3c2c25d1ef11d9e04d80990c611cfe07a825d05ed12662ec8499083d1c86181803083ff07b40ff471b82e200c238bc155207d1c5636690e0857b0af407380968a3716cc2d8868b0cfe146c16ac43f083d0b3616a862505991bd632782b88dbf200c36d46238ff6)))) (q (q (q (ReplayFast.packedGroup 6 0xc257dcbbd171e0cfc5e04a3b947a28241ca892091cb16bc2d882d905d628c451e8a3b274e18ec9bb88e490b716c47c0861f0c5216bc2da806b009a216c10b8a9185d60b424f2d1df17bd2396931920e91c716c458f8a8d146e215c3468a911886238c4728333246244b49a048e58b6227942d78b150b6a086c8328a6891c716c442b8c430d1a3fdc4ab88e311ca187c31485af0c2e16d42d982eb05460a9c7c08c1905a20cfc8b9808b173e00c4896810906662f0c10c816f00fa2bec7ad8138952316c43468ff7163a255a546ca8d0b6216d415682350b5e40a41118c1b079e0f441e38bdf20ae2abc55b8a910d2607e48b18ab4a0af306460a86290d1a0e149039057165e0a140cd890aa0af306442b8c170d1a16bc2da905726960ccc10d89bd050230029a5d1c300ce0fda903c68d0c520e1460c8857182e185c1539057240e065c5bb912d23862e6402681b116ad481e3468629070a215c49b90ed106a470a82bc30d23f6481a814ca8d0b62187c31386290d1a185c47288e312ae2c7c8149056a6832e7c19f8c18a0af16c42d78b150c521a342da90d1226a29a44f2821b269540a61e38385205226742ab8afa951b415c1b285b10b6a0ab411a82231519415e17f85b10b5e2c5458f905726824bea82bc5b1163b0e544ce4a919802215c314868d0b5e185c60c82a30662415a546c3c31835215e9cb83cd151a215c9c883ad1522306a42bc8570d1a0f4c31483cd06fe16bc2d88aaf12ae2a562f68ab495232a3434683d30c520f341bf861f07b64e5c16785b127224ea46279391151a088c2d8861f07b618a49cb83cd059e1a341e9837f110e215c58e835b27260e3c9ba4a8d90ae16bc2d88a8d152217b454a53a9875a221a9c8c8570c3e0f6c3149397079a0b3c9d3488792ae088c50448578d1a0f4c31483cd06fe187c1ed9397059e0f7435d85b11852316c6208bff18ca221c1578a091402215c1b3834117b62ed40848fe1011a4e4449053a78b5e16c451b8a3b0bda28c29d2d1b317694e8e5fd8b8916821efc5d953a198822f8c5df8b3103064dca9cdd39b18e14e669cc8bf2a73f096c313868b0c2e11f427780ed1f5d45868b0843b087231e28b0d16119094e76217842d19094e6e63f85d118414e665ef85d117fd4e5e2d885b5235d4e5663385b91819221e44388e50446216a9b9d37313414e4e2d785b116314e460cd8b44a3eb47d45ff538f8e0602ea980d30114a14e369c589eb12160e544e6538ba7162adc1ce895ca7170e4c1c889a2802f005c7c1506da0da06540c18b70a6f316bc2da936aa0af415c9bc8a6ea0af415c1cc839314a14e265958be305062f72194c21706520a9a9c3cb8f169a06c45db538597762efc1418b28a7072f745f3831317d141b68368b72a703090c1238c0296ff3024622831716fd4dfe2d28c70a6fb16c42d9850f08414dee60085b918394926313861708ed47d68fa8bdc9633492458c5379963207ec4f553758b5e16c49ba53778c9e192451b537594ce17b453453738b5e16c49b8c99d0bda265a98ed31d0b754dbe0718082a6db094c7f651818b5e16c403dc07b2301278e2d785b113c50a4e2d785b505264dae12a8216a4332ffc90c8be28e6f002439b5097848e425a90fc109243d4da622584c889bf4abc26f45d78a3e14842af84070bad40d622590348baf409c7f185d6a6cf190c2fe85c8a1a705e40ba84d5004e482a44ac4db21a5222644a88890ab22042983c63b204e17b498387fea6cb0e6c9ac47558eaa0c723e7c63f0f9d1e7e0d180a50f3e1572568d36515a215cc2c38f4f15914d9656885850ae62b7a568cad126ca2baa568cb110ae23d3c56852338d0648ca9b2c56d1621443e34d82231ff20eec3ff87fd0f921d5c88785d68b37166c753441d877e1072993c301264d4d8e32c866ca6c30edc3b4c16b072a1da2881c3af220544460ca8cf68c23030c85a91108c1706ac6bd43738aee1334305861106e61fec30686c6a6bf10fc21052b98d3a16143634fcb8d423f2a94dc6cb0c4e119c94d516f8d361b1a374c5ab25710dc63748370a027404c0f246d7864e13ca336c6d70cda19c48b7466d9faa19b436b535d87261c829adc3b122414d6631b86d2a6af096410b53558242044a9a9c30704f20e1a9a8c2831c054d3e6b481b11c314d361ff84f2a69707ec6044fcb8ca63f2a9a4c08d00614a1e3659286a68f00fc01e83348b3f167c7965345a0564bea9a1cd53039237f27c2c26f074a3e1294fc645253d4d06815906ea67f0e5496c4ac78ae22b1a99ecf471ff14b1632c92c4a677040c0ba5339829a0794809834ea66f0e444e153358c8a11da999c573226d1b6e3a386daa6630ed436d47cf84c61f3a1b7c265076e0dba33ac6db0db2183433a532f82d2153a887c349080e443a7d4c3b71f514cb632586daa65717b43f353038bda4c0a2f4c4170bd14ca634f817aa64f0e841c051e38ab2264a2fdd1e30bf54c9604990809563192c2c2869d0da92a9e220842092af2a9c4ab855915614c8e0498174a6431aa4360531f893a18c2584c64b16121f4298ec3ef09d94c6e2b593198d3a1f4298bc4d30a62147a98ac297185d4c4e14991aaa62304e409a86a922f54c3e2238041009a039c098530d82b63e6a985c309070d4b1e96383f6a5cf33540d18d9ca58f01dc0924fbb84ea) (ReplayFast.packedGroup 6 0x470c5e585b50b662a540568031020206a45d34a95967227945c0881723862f2c78081ab16bd2396313861708fe31b454a8bcb0a7a189c345854913ca2e0401e867f0c2e16c42da85b315f60134045803108ee04045d388e515aa149421f91f695ab2b544b6855915b12c760f38bf0962b4df42764afb952a2f2c63681c516bd2a56313868b0a9227945c08a9516722ad683c91c2955f189c30b847e952b189c30b8a8d813e11fa536c04d18c929a62d885b326bd299e07281e694770a7410d4a378b6a16cc01d93488583093c1608fec946316bc2d88237049631bc226860493f3092492749e9858642d2436c0fd10d9279608a89e38d1613ca472c4f70b6216cc27d84ff18d62a9c63348df809208fc37542938d1a0a4c199920c910f022c058486d828e045a112c23d067e089242dc0d101ba2d6242cc1b11699215e7bf8855835206ac5a443238ade4c1a040c85510b602041d586290c2e0c8c42b91e9075e0ee446f8a0905d6221c15148578b5e020442d832310da21541d588570b620ebc1dc8a0914a2255c42c8a951519237e04083ab10aa0c8c42d83b9075e282442c85b112ae29442d7886d10ae27340fd8a9513c921b61d78aae8647215442d80810756215c30f86290d1a16bc2da837f07460e1c10d83b90646237c5188a67132e0f5c1ec8b0705a6077c63291c486471a3404083ab0c520dfc42d885706460cf40d983d917cd0c8e040885b077218a434683ab070e0dfc42a885710da27e4443832326ea29b2443c61f0c522392436c08110b60ee42da88550b5e1a341d5862906fe0e8c10d838710ae187c44389e510da0c8c472c7f721d50c8e33f86c106462ed2443c5b510aa16bc3468081075618a41bf83a304360e1c42b867f0bd61b0419189e303f62e5a42cc61f0c5216c47c0920d059d21562d885b513d208d442b885b01020eac31485af21a2221c51d833b11ca30545348a3710aa28c442c8a3d156a27a42d885b5046a020442d8a3b06760cf45cc804f14d22c5460c4ab5848e1a3419783d916ee2e545ef81490bde17b48504a6990b60ee404048e583f2216c04085af0b624de447283ad156e255c5578ab514bb1a4c8b14a3b93d216c431480810756434442d85b5046a215c60b93a914764e9c52e4a3b8b6227a42da823510ae305c31480810756434442d93a9110e16bc9ab83a71476310a443c62901020eac86885b10b6a27a411a885710b629a460b83af110d29a642b808110b61a3419a85b10b6a27a411a833d067644b45cc49e981020eac42b861f0c521a342d885b5055a29a484682cf05a608c47c087f7046e0cc419a83a718ca3c041ec885b0102215c9d08afb26e6278c9c481872709278e4f189e895f727945ed8b4517fe022414181830e9129a604083ab10ae0bac1eb8a68951b31348ee833d274929a630f86290d1a48c41989379059d2976626833b185127966028c1306761fdc60040818102216e5438a970ab2252a040c08107ae216a471c5b10b6a093c118486f93ca2f9a42dc6290c3e238c0408b7f14ba238c0408a8d10ae30b442d8c4518622d746048fdd006e0f645f6814d01ba21bc88483a715f521be2d785b114d2299c4378b1c90b702044718c2d07820f1442d8afb8c52187c471908d0102215c34683a91e020cd48968c6515f6415c4ae9023252d415e0b589cd271206a40c18b2690b7020447183c114ba216c1c485af074e2944533893705fe18ec34992d8985b187c31485b11f020f1c167485b94ba238c0408a6f22120e9c55b89a313d630b4780885b02d62f1c9c28b29078a0cbc836485b8102238c6168a5d14de238c314861f211a215c34685b118ca216c19a4f7f972606f45a84afb98ca2f1c1648afa98cb00f42da85b30126040c0184c2d8c3e18a45bfc3c705a5216e7c0885b059d2d7630f8629059e1fdc6324a5d81020c3447188570c3e18a42d885b5078e0f641678bed04623e0403e8b7f1f3646cc5e381a91745238e5468a3d14561564490486d946207ec4d8485b878e02023fbc5b10b6a094c1184081951a238c42d8c4f0d1a02041e88be91fee24840ef8a2a8103215c346886d173e02048968332810302044368b9f14a20f3c61687f701ba034c06c8be916ba2cd40aa915322e604d40848bc31eb629723fbc857188602044368b9f079e30b41238a6f0b5e299c31d869314a23dfc3a587f705c13dfe42b8c43079e30b4123912d16fa0524892486d8102215c621868d0b5e16c42da8047067e050c60c8231046a0b247bf8f81046e094c5ae8c2d0662316c069886d14ce2c769ba85ef213d020642b85b10b6a0c340408c19046208d41648f8100fa2d7490e8b1d173e06f47cd8bc2963b040409a408190ae310c18685af0b6a0cfc5cf8081026a01f40a98219241102061868857188619fc2d785b5020248248f4821918b602042e88c5326fa1b0242dc85b151a1a3458e8ff720532f045378a51072a24da52ec16f14b92f065e0839b071a2ada5e0c9a3071e257258eca3d13f20e6c490485b951a215c346833110b62c5658a8b1d17820e541c889ea97832f044d8839d14792f063468ff72716273258ec68d163a25747fb8920963f2e645da85d117512c7658a89a30726242a58ac5b110ae1a341988f8103f20ccc9a3861f0c52185c2da85b3041e23941539151070a28ec168808b0242)) (q (ReplayFast.packedGroup 6 0x11405d87052086029448984710e1a16bc22485b10c0a42bc11b825916662cb401b89f10eea2c942758b3e92cb13040f349138892187c3138629095e2cf440984c11226283491a496388922ce237bc449055a4db437b8c2105622ce461c46f7855a4db4224847116721bdc0198b2f05622cc237bc6f701e60ab49b68045182a0acc60d83cb182e091c3ba8b7f18451bde15882b50ded1dd62168e128def16bc22485b1203e0f4461844118b5e16c45fa844508e22cac0198087019e029437d86f70e0602ec156841126da2f7c158901f17c510463868775008a2ffc217896317f213ac5b98057172610445f3814904961bba208d39717fe10bc2039399082213dc8854963885e011434585271d8613bc5f3832d17ba091477b912d1725121e203842b00020d4c24389630c4e12dc30b847d0c4e101c30f80b3096e12bc34589650a9e257c4b0855312d1259631384070c3e02cc257881323862d7a4b1c6270c3e02cc25b84af01aa01142d785b1176e2a5455a8b9312c6259440991c3146e2dcc07c813f163a111c90a82370be218145ff4a95896e2b52506c25305a1121e345862702d2153c203861f016612dc25786290d1a070c2438389070a25340b7895e890f121c1ec83c717d9121e5f483d1189d000605983530c3e189c3458001090e2edc506847117ea153c0c68b7309d62fe42d08a17095e2fcc242816d1581285e059861f0c4e16c477e8f890962145c42b4a0d976e064459544878002121c1ec8a0d1652069c5e14a0d8326064459a44c180821a2c03e806900ee058c260448781660d4c30f86270b6203ac23884871dfa12c48f08a0d03cd121e00083530c4e11c430f80b3095e121c345854f15f62b042ab8aca941b0104345807d00d21306974868b080213bc0ad924d0249121e2388487179e064c1ec8c54890f16c42418efd090a2f340c983d918a5000605983530c3e189c2d880010982121c5ca847109623bf454a8b95156a1a2c2d883530c3e189c059847109623bf42a48ab90cfe2ad43458525171231d40d28c57262a0f1461e80b30c3e18a42d88c6105a60acc50b855714192ae61a9868b0c4e152455c4b95972a2c940d383d916f92e560d181a507b22cd255cc0810cfe1a2c2d88efd0a4a413c55c904c952b2a5463d848518e92aee0aa9142890f130400080b306a6187c3138bfb16e6054c2588bf5090e16c477e8b7302a62fd45fd86270d1615240d1859715762caa55ac04f15692aee33f868b1576227c2928ab5821228da0a9c47102a5130600083530d1613042778471156a2e060798b7f82c6079a260c00109822d7e34584ef0c4e185c0b1847d16bb03ac0f34b398b5e16c480f44c180020114313861716e62fd406a8b3923c249147d18bf3172611f491e81a5090a04fc07d8be901622f8c5ae879709821ae490c4b5d806a16bc2da870d0dde046c11b8241061a08645ee4b3980022c7634584ee956b2dcc0a9c1a3165500061a980410c2e13ac081815300022ad458e923d1fc12c765fa8bf90166187c313804f00a627945c984af20b62fca55ac1030c4e185c0ad8f9b08fa48f49a5817510370f4486e451ba25a1482000c4eb0b62111423880011dfa011433f868b1036146c5fc8b2b17e613dc2908033019e069c21691b317d20cbc0488bdd17ce090c0a880650f3614aa28dc81b17f22cac5f980cf034e2fa428d870780ee132228dc81b01222f9c0a8842d1f36450c1978b9317ba13f404a87a50a55000623884eb0906131c28d8497156a018c33f8bf916562fcc0198087019e069c5f4809100024704360400181222f9c0a8842d008a16c42da8f9b22860cbc5c98bdd09fa090c37780010e0e0cfc05d8bdf055a08d255ac1030cfe1a2c88e85208a37018c5fd41538abe189c3458549156a0d4c56a844509d616c40a98efd0a3612245f989ab81e613220a9c4450abe13ac02280b3008219fc30f86270d1618a430b85b1096a131c0298f8909ee147c0a991b3010608dc0f38bf91656165401980cf034e2fa4048832f17ce0544378843b17fe1e143fb8be3054a4e241688bdf056226aa28dc55f0c4e1a2c2a4851b163a2aee55d857915812c762af86270d16152457dc5590aaa2b1256ac6270c2e11f254ac487091231c24f2c67f0d16013c029852091cb01348914353952a2fc44f28b8106a61a2c313854f14da2d7c08188e503622e9c91684ec952b27945c086270c2e056c87c81e694630e9c8fd48bb874e4d2a40dc15b2075206634584ec8e7704047f0435386a6020440c918123821cec58e4819917616bc2d88c6f23a2154c4ca899b0bda267a39dc8e50abe16c435c86bb18d6311c0a88a3118d210dc06f85a71036206480489890baa3f8c8134353952a31bc45d85af0b6215542ab8b0b160a17b4587422582860cfc11283530e761d8254ac6b90d7631ac6239249146305448e0918123ae23944f28b81007a16bc2d8844d1f1e1e1451884c90c0a319c61a849f04a60964025842d16be307460580d30dda3ee43b1833f06aa2e9c546c30d236522ee45d88b312f627945c086270d16185c276815f08ee11fc07791c315aa2f2a45dc6270c2e2a344f28b810d1613b40af86270c2e2ce454a85591176470c23b8bcb01de2b560c38b1c952b2ce434584ed13ca2e040af86270c2e11dc0778b1d102e27945c0803d1672) (ReplayFast.packedGroup 6 0x423891eb0b6217ec0a78a1700a63bf47c491c3090613dc7ad8a35179e061c0d4897b175614f428b8c7a946b10dc25f90390a51285e00085fb029e0d4c2248b1d08e247ac50b8c71086e1304035823704a609648e18c1f181a2f340248037030e402250bc5fb0b5e0d4c2248b1d000211c48f585b1142e1814216804b029e01ac11b825923862eec01b86f109ee13f48d68b8e942f17ec000835308e247ac0c3842d009600040a785af06a6112423885b1142e181411b8259146a303a50bc00106a61124216804b029e16bc2d88605046e096429787a50f4640543c681ab006e2d522fdc5af06a6112458e800108e247ac313868b0b6231e48eb91c30a9e2f4c0c38a1718e6012c2158605215e08dc12c85fb182228d601b9008942f00040c383530b623e244bd81a90a7a2ebc28b8c808e4f079439382e0942b00040a7835308922ce450885b108222cec025842d2011284e5918b2714da2592508c0dd01ae2cc2506c5a3167d27c69ce8c73087631da4e9c14f02822eba4b2c1a9165120fe29591f116da2d9c5aa8b2316922d8421d814f0b46091406b84fd0de11cbe3328b59090a30da379c04b0092307a2fdc14f029a312a295c03700662cb2244c1ab0001121e06f921a85cf00d401b8b7484bf2f6c0d48bb4849b32149118c7682bb127c26440a9976a10bc5d44001890e0002005c92d0aa624aa000c35300022d44054800b0d161ae427740a98b66002c02680410c4e185c2da84eb17f202a45fa847d086e038c04580310202047c0908b931fd647a40a2823704be094c12e8bdd17ce2f7c5f18037067e07ac0708a34815316bc0058a6d176e13ac5fc84490b6211c420886bb16722cac3028bf317ce2f8c2448191046e012c21681510a55002e02682e7088a03a400580a925a627c20a9c67f0d8102a612682e700162ffc345868d16e613bc0a9930f238a0cd48ec400b888a03a4238824d17ba1a2c9c480a916e613bc0a9800a815311c45958be301b218a430b824d054a4e245ff85b1082211140748bdd048a0104313868b09d629b40548bb70a9e2f9c0c8808902ba02947ce86fb17be4e6439c81eb044e274c156853d20aa2fea173cbff049a2f741228037009a01042d885b517ea10e417384eb17f217ec5f1921914220384379872f1dee2e4c0808fe101164e248d78bdf151a40fa379c0e10f2e13ac5fc85a1098517ee17384eb087b19fc1ed86c085cf2ffc5fa843916e610f459580db05ce17ec0a4814b17ce4c3c5fc45fb849a2f741608bdf03d601245ff8245006e010437590430bf649bc5db45fb85822f7c073804d0126487c5c98a35068227a45f642e797ea10f459580db16e62ffc21c824d17ba091401b804d008218a430b8be324324e24152883f0bf6487c5c9813f05cd17ee595906d120d10f65b9843d0292052c5f386bd17f110f602685b30b6a0104045803101f22dcc5fa8bff049a2f74122868b0bf603845f182c117be07ac90982ad05861dec90f8bb7031a259408b87090de63e9c21e8bf292cb0f6c8e2477b97da2f741608bdf03d603e404580e316e61a2c314868d1726044c1a093151f4a2fa419b837f0e121cac18c90e1022e0e4451f45fb97fe09345ee8245006e2fd421c85fb0dd61c2c02685b30b6a0104045803101f22dcc58e811b0d7a47122fdc68b0096011c5f98b93087b10f49be84ee849b2ffc02686270c2e1dec4b28be7049628345b98293006a052423e80e314222fe42238bf517c6038490c8bff087201042d885310a723e240418bf3049a012c9cc85fa942319fc29386c0941b25944f8c67f09d61b024b2cbff0ef6095c1968b1d009a01043138617088e05949b7847c8ef70134020868b088a03a43bd8257238e020c0b292e88ef716c42088bf3085e11c459580330b5e16d45f3877b04fa4de410d8efb17c60c345ef80d9050a2fa41978b7302a6052408e870b11bd1dee5f3824b0b6210445f9842f009611c459580a909d62dcc149815302922f8c295c0d90f8d02a62388b2b0d162fe4277843b02a229b45db8f670322022405486fb0f461dec295859509ee2fec24f858c801713ac5b98b2b0082259438786fd0e6202ac05480d900162f8c848930f17cd25965b9804d0c52185c2d8805713e22e4c5f3937d02b2472c7ce93991209258e12f8fae92270cbc8f444898b5e16d413e93572711104624d8efc80030d4c0008411090e12223bacc7f090a31da244c5b109063bf45f9848509122fd45fd8471165611ac37d870d0f461dd42758bf9085a44b45c984fd028a14aa3bac68b16e613bc02b8b93248a2edc8c681490d7a2f9a208c3530822121c5f987750b623bf402980b30c3e189c34584b123c22b5427791c3142e2eda3bacbf3087a16c477e868b092e2fec0e58b9326fa44b4277448786a61dd42438352898316bc2d88604890f189c30b919f12c910460008353090e104426087750c4e101c30f80b3095e18a42d883d118ba244c471939b18420b5c15a8a129227317463f80b30c3e18a42d785b118720b4c1598a11142617b450a470582aa079a37bc13f2565130620384490dee033c06984c108e22ce459846f7880e1bdc37d846b0eea130622480b30c3e189c2578b3d0982204c91a825d04a6244c61c82b118411bde20380b30dee258c382808712261dd607989648e0b02cc20389630dee))) (q (q (ReplayFast.packedGroup 6 0x13404582c11fc203e4089815926fa020c379937f046e097411c9215085610bc63f42398002051c194835300ca0134020808b1fc203e408c87110ec64c3c2da85af1f6a11c406f85f1181e0c5c6244049866e4c541a9847106520194275800100821a2c346804901be121c5c28bcf009a022c1958fe10e26044c3b981590aba14f42608c7a80930cdc98a835300ca13ac000835d16e201240d58b46809316d42d78fb506a60194275835d16ea11c45c28337262a0b9c223800100821a2c346804d01160b049878fe116ee2dec0898049047205349be8b8308564a021aec337262a03b41a9847100ca111c27580410c3e189c345868d06ba01340458fe1022605649be80c509561306285813886bb0cdc98a80ed0b6a16bc7da835308e20194223800100820d7409884c10a5606ac5c785b50b5e3ed41a9806509d603b4020844702620cdc98a91f908e22f3c34683350c3e189c2d8815926fa020c257825d049e2ef45e68bdb090a294a295c001028e0d4c032844716b62d345b18b551692090c9be8b61009610ac05d44c18002049c260435d8002013c1ae84c190aa21621aec001169206ac5c7433781da16d42d78fb506a611c41948065088e13ac00080410c3e189c346833706ba14ac9878131090e013c02984af0e761dd42608ba916922e5c5cf84850632217a260c001028e130402b47758eea000239dc04f00021cec3bacb6303622eaa39dc5a5000114ae000852b0b4a00041ae81470b6a16bc7da835300ca13ac90e8329023a1c443b1852b0be21c3c1738471088e31246078599048631ec8f08b3911c61bcc6388c7f0d6b10bc80a45f181da0d4c23885f1000117ee16180c28a570d4c032835d065200040a385b50b5e3ed4275921d023a1c443b180ed08e214ac2f8c05b01be121c624808b05820d3c610833b01860b0c62e452b86a601941ae83290002051c2da85af1f6a13ac90e811d09831c2c92c435d86a6019427585b50b5e3ed417380ed08e20ca4223800100822e142d280df06ba013c0ac937d0262020c5c18b7b046e012c215814d20110d76000835300ca13ac2388b8501be16942da85af1f6a2dd41948b6f06ba48745bd88e304862ddc19f933886bb00041a9806509d64c3c0d88b4686530d4c03284eb0002475412693150652067c5be432983320002126c35300ca13ac2fd800082a716bc2da91ff1f6a414a083c6290b5e185c2da8c030652471a07ec18324c102ee0c080fd2429022604480330d6901960008065020e02ec0ce8a0c8177041c000819d020e1a2c1a9873b088a13bc2d98065000201042d885b5167e053c0c3819f16522cd4536810301222c8c599804501a2054c59c87f7122613045988b2f0a564e04035807d056200c47cd8085061a40f41aa842d0eb62cec3818efd090602ea083c3530e7611142d780650b621dd412687f7020e18141a984450002168c597804916722cc411d8a11029e09642958a1520122c8c21682b106ba2cea083c00100ca1cec1a98445049a2ce43fb87750b5e16c4302823704b2168c3148617054a16c42f88107131117c660a8c0105062402083c033000228440a78353009240f42168107239e0d7630f86290b6210441688916820f30dc606828303ca041c055424d8eea1cec03280010b6216d4126807901ea03a440382310be21e32126c67f049a4e5c360424d849a1dd434583530e7611142778065000219fc2f88b310f1a013405986c114263ebc1ae91b28be347fc000806514221dd40a785af06a61cec222868b09de01042d885b5006644b48f68f8913e21bcc37587c7208609f4052846b010a02242f88fe10242040c10d93848be316bc2da806b009a085c41f424d8eea01942d785b111c6207c027805313ca20944108815163e093427e85f110122cea40fc68b06a61cec22284ef0cfe4b4c360480991c600043ba814f06a61cec222868b09de01942d8803301ae44b48f68f8913e21bcc37587c7208609f4052846b26f2022441f8a6d17b6168c54648078b5e16c407a8c410b464742402c5af0b6247423f4c5af0b62011440f882316da17b4414478d8c52187c16c82d116462cbc2d182b1122d1dd634584ef00021e345b381b10ee91e3634584ef000229b45e981a90eeb44b45d7473b95aa01960008353008211c403280cd01be03742438c39009a022c7f0873b009a11c433f8401273e1b0239dcb1d04ba047c7f540658d16019427745fb830e06645b8425f83322e12032c5fb06a611c4000861f0c4e097c5368ab52386014c4f284af0e7601945b6824d0eea2262397c4fd0a5101960298ab513a645848f580650f1e1e6c2978c7916ce31cc24284be80cb189c30f8053095e01440218ab513a645842d8878d23fe01944028809100e1cbc9cd478d956a274c2d785b51f6a4c548298065033e00dc603473b93ca014c02885af0b62209441088151fea4e6c12685ed0fd1097e1a984710bf6458400091eb147e0cb439d8b872366097c5468bda84bf0d4c23891610002097c3c687a30a5e2ebc6088047006e0914377478d835221543c68baa951b16c45e98bbb171e00dc12280470de213dc27e8f891799285e0c38a168e770d6c51f4489809e1cea12fc353008216d42d9825f009e0404244803101162db251fc5fb02a5285e0cf8bc284bf097c00047538d2e1d4a2fdc353163a) (ReplayFast.packedGroup 6 0x11ac35c820197b62db47778c8682cb1ae45a240bb800a000402f814700920d4c032844708e205949be8ab526fe093405d804b014a0cac3ae870f0b4a30e41178c49048e08041aa416586a611c40b287110ec61c3c002800100be051c02480650b4a166461c8bab18f6011c8f0937f045e31241238201069e06c40d981a9067e2d8c62e80bb1842038c8aa422f8002017c0a380350d7631fc12f86b484030c342d785b5062a0c5c62a8a3b181d0596002805f000206642d28057175502961a9805f00021c2c19580050112015c052847101762ad42d28baa8177001400085a5179d0296002806500022ca45938599248a2d02002c00100be051c01a804906a60194275800508e228448ea80a506ba02ec391872501122cc44fc8b3a817700041a9806509d6001423891d50092284402f814703c90296000835300ca13ac002847123aa0124508805f028e08e4052925900020d4c03284eb23aa0124508805f028e1c2c044811d16660c3418b91e916590296000835300ca13ac002847123aa0124508805f028e2d1492c8089a0861c2c39b80a4800b0124313861708fa03f41008239000a31fc62080bb048e3132002c23900920224002824b049230aa044c3530b6210e4217816518e21c9402980891df9001611780fd00be0014000422f8002066402f40bb80be00041178199009610ac05d425f809216c42da8237046247fa05dc00100be051c05d86f717b62ad45da422f86a60194223800118ee47849be822e84731af403242018d7201920b2c0fd0002017c0a3835300ca13ac12f81e481fb012400080df01ba30e2044c70d0c2e0d4c032862708fa000402f81470082187c8f084b101163f8407c81990231017e1a9806509d6111c000805f23c24df45c481b516dd017e000835300ca13ac30b86271706022423e805f049a2ad45b7808d00922de406e8b850856169407e84c30f321d3c0d88b4701c6030c78082ad04fa0b8a02fc35300ca13ac000804916f203745c18089170a10ac2d280fd09861e3c39487990e9e185c313847d03ca017c0a082e516de0ab455a8b710356484c5a340fd80920d4c03284eb16f2199435c8b8c81130004024835300ca13ac5bc80dd0b5e16d423891d5164a02245c686bf16f6053407e81e50e46410c055827d05064d5c5ba40fd86a60194275800108e2475459286bf16f6053407e8b472302111c2cc815d171103f6000804906a601942758b7901ba11ac821872303ca16640d881ab04722e22044c35300ca13ac2388b25006600048ea804b00922de406e861f0c5216c4124842f01fa2dec9cb808916ee03a42e882d1168e11ac15886fb144a078437740fd885e01241a9806509d62de41248471164a00cc00091d5009603740a6924f20121bec2cc846b01fa2e245a38eef16e10226024835300ca13ac5bc8471164a00048ea8447008218a430b85b102ca3e745bb85d101122d1c02690352396095c5ba8283120902261a9806509d6111c0b280411f3a2ddc2e88b25000247540248b790c3e18a42d880b308d60ac416886fb10961ce40418fa704ae07ac5ba404986a6019427584470082189c30b804908fa03d459c82e7171a0d745c18089049608fc5bd925b16ed022600082e706a60194275820116f605340248b2501ae00cc2238b39171a0224194804b25e50806000804906a6019427582e7164a035c01984470c2e189c23e8b39171a03d41948041261e04c45a3804f0086014c2358b6f17061bec0a0820085cf02241a98065088e185c2758627009211f459c80010d1a16c417380d701a22d14591841105824c3c59d8b2f05260cd459985d1165a0c5c53042e786520b9c000814701121eca1aec35300ca16c42988f8885cf0224194880505cd0cde03283530b620d74208833717990d765b091e116d10cde2d884111dde31d2173c35300ca111c30b8627009211f459c8329000201045a284c108d62f6c5b6804d1dde487c117cc87036a2ed2044c35300ca111c30b84eb0c4e012423e8b390002076402085b10b3208bc026841105824c3c149905301123bbc90f8c8718ea10bc9d1408986a60194223861709d6189c024847d167208bc160930f0526414c2d8841100021664173814701ea0ca4264849f190e2f5c5a08c7501ae0222117c00105ce0124032835d23c20cdc1178b23169a130606b832b228a03f2117c3530c2e0194313804908fa0ca42238b3900021fa4173814701ea0104068822f009e0564849808301f208dc08c92150e1e1bf42358b45085e2cea1aec0010b320b9c30b835300ca189c024847d01ea0ca4223861f16d22d0423584c90df612d4386937d00ae2eca19bc2e706a6019422386170c4e012423e8b3901ea000402091e1248a08bc5918b6d16c22d2421787bf049608fc5ad925b16ad08be173800101a2051c01a835300ca111c0248b39065216c42da81b1036e2c9c0548bb5174611ac117904311be2e62173c61706a601942758627009211f407a8447000216645c484c9093e2d1c0d881ab04732dbc9228b7080930d4c03284eb000211c402482390b4a2e1211cc04900021694000835308e208e4243814700920cdc98a85b50b5e3ed40328447181e2d8c5e78599008a31ec8f08b3926fe31fc122842f017508e6000814700920cdc98a80ed06a611c41948065088e13ac020868b0d1a)) (q (ReplayFast.packedGroup 6 0x13544398553110108be020803d0f0e08bc16a87fb05c50b56020803d09e61a3c265824d0d3e16ac36288cb0d2641bc33d838905f64abc431422f849a1a7c36282d50ff60ca401e8041065608bc45c432b8aaa20ba194c5ab007a0104349906f0aa60e2427984cb0d1e135433d92af05f6218216ac24d0ae60b52173c88d11ce44247ab886a85830b04020803d0f0e1fac172cf4705c7093416a85850ae62292161c2c3114a159445142d5a2760932161c56b0aee22c2160c041007a1e1c3f58f47049a21c443e864b20a2093c439429790ca4424445425f85a63efc166424f807a0104117424d807a010411788bd119e154c47742398b564122117c4d509e508061d1810683d707140de8dfe82cb35540e08d1e82b300f4020868109e504c672391491be9047632282a4822f329c6cf81831b25044e0a68dbe820f0bac93e40f98afe161c44d40bb85620b82030c07900fa47bc7c1405989ce1a42002c00500b201845c940a98042049202cc05900c303345bf805f80020fbc40c405d86fe05e202dc6170c4e00041f7847680b300041f786270c2e11dc0028059176e02ec03280cd0c4e1a2c34680f9004200940898f830a9e017c5f180d316a2045c083844d12c6001403280bb00b22edc07c868b0d1a044c06680251f06189c2a7805f17c6034c5a8811717ba041c3fb8bdf03d600040548bf307ca017402d886f1f4a0182083c00500020fbc8fa8106822f02a414e8be9032647945f9867f0d162fec29284ff06bd041e34586270a9e16bc08385590aae2bba083c5af016325f42a9898680bf00945db800107de18a434685af0b6a3ed402f80b123ea2fa41c28193024248fa07cc005176e0194063885680b30194002800107de16bc2d885b500b22fd407c8a37018e01440298b5101a62f8c7da805f23ea4e6446b40f98002040c07c40fd800203e61f789e280b30194002805900b603342d785b501aa03845a88be3018e29b47da89e90ef502ee03280bb00020fbc34580f9020613ca07cc0050b6228dc063806d00a2014c4708b512732034c59c8be28177019400280bb018e215c5db40bb8d16189c03280bb004a1a34089854f000a03347c18021176e00041f785af09da048420980fd01f20a741968fb317d221bc0c9894881f303340328f83000a017402d800107de2f7407c829717c6034c5a880a917e60f941f9877723ea1afc129886f17be07ac7d240fd8b5e265457c8555160903e622580cd007600143148f8717d2017c098819317fe4e0c8ec40bb800a2edc03280cd0c521a345fa80d501c22d445f182c1110e2f7c5f4838501762fb41a0836714e5031e01d85b50b662392045c00107de16e49bd91d3067e2e5a032c00100930fbc557400581ae034402492011646001459389651dde06d45a0400581ae0124002920100be2d140688b2305822cbc0548b3b0ba2022c026921f00c9022e00085af0b6200fc46a85b91659019606b8049000a03445919201165206b459b82c320aa06bc5a04049800a037c0668049090e221c026808b058231546108065018e2f3c2fd81ad18b9031e2da85af1f6a303c8e18b8521c209f461740bb811617ea032c0df009216d400285af1f6a303c24382c1184207ac026803b01163f8407c888700b2016c066872b0e621c3c05d8bab1f4a019419f8c5d0792312205dcc5500762ad42449203170a0c6408b406580b603341a08fa480930124002805f08790126068804900ca2d84000800500be2db42da85af1f6a2d542dc803b019a16c422580bb1692238c5ab85d111ae04c45ad833f151102ee225800101a201240328b6107ca001402f8b6d0b6a16bc7da8b550b7200ec066804f02b2020c1278b570ba202ec3bf83f48177017402d87790bf10196000800500be03440248b6d0b6a16bc7da8b550b720334534843f00ca125c5b4805300020fbc3458599162a00ec33f868b0b5e2d2428f813116b6238c5ab833f1501012602480a989360192024c0050092000402691c30d163bbc55a81690076022c7f080f90582017c2da85af1f6a034433f85b10a4a02a424180bb018e2dbc5c48b7516ee2e0c2dc85d109fe2b92063c05900ba00040cc81190e121c3c3c1877d07f200041f79395081a4dea05dcbb5036a0802054c0050116033406382eb185d029634f82ff06e501962d885b305a901260458049204a0012024c08b000a017c24f804900ca06bc5ed40658b6a00142d78fb50116120c24f849b009203340d782c1000218a434685b1177a2eec5e6840d03d617ec2e8878b070e2f1c4ab873d01020ed47d34049800a03340248bd680bf113459c4049835a030c1618c60800b0374508885b01be30e400281b522e6127c61e400597362ad48f28bbf035e30f2000c353000201240028a1108e203f2002c00106a6019427580bb23aa001402f8147009216bc2da85990152029411b8107045e1bec386811d061a086435c9053272e4772083c2370492092c1228107185502a605d805f00ca000405484c11682478459d40a9800202ec30b862708fa0cdc0d8835300ca111c0548c7526fa2eca054d1e1175249145e640a5800200142cc835300ca13ac05d91d5014a017c0a380350096101c375842f02ca130411786fb0e1a015c35c8bdb190e4914054422f80020d4c03284eb00be185c313847d000a0594260859923aa) (q (ReplayFast.packedGroup 6 0x41fa36ec01920391b6e00c902e8d7f00647a146b580323d82345c0191e89117e00c845e88bb006422e45238032148a33dc0190fdd19c600c8f8c8063006401840838032020a319c6cd0d9605e22f8c2230be118261428281192117ee153827104de05d22fcd29106a917c67e58fe31f91178e2d5869705f619ea2e8c6db26b114f600c844b205912160a284fd090a28d2295c3b9225101ce06b80728177034c05d408981ae0222112c23d0449137e18084de8a331b0c3e743738d3a0dca27fc68f246513a631e875284f3026413c44c38d9a3eea245c69526c90d9e0dd836688c706044364075860201d2037c46300dd122631a9228890f1d9c7cc443d877e4b7a209c03921791046197931287f30a5461743f5873a0e6449b436b8dc63d4c17e8a190c120daa1f9c39521dd0e9600c840509b2148c22e80ad08fd03e607c88c911d2156441540f981f20e941a78053009a12b42c78461095e19743238ed900d2019c035806d07e60fd44538849118e1f743ff87fb20be1ebc37188cd0c6e1b4c1c4900d118617b42de8107245207e416c874d10710fd61f980f9074a0d3c029804d095a163c23083c90abe0fe481387ff20be0fd423b83ef0a1a403446e440d8d5e13ba1fac5590c6e11dc1f7900507e90fe607c834f00a60134256858f08c212bc32e88e10ab220921f9c0f9069e014c02684ad0b1e1184257865d07e62384349835311ad0fce33880f9074a0d3c029804d095a163c2308ed907e6229c42487dd077e1ff43ab912910f10fce1f98053009a03e4256834f0b1e22bc349835311510fce029804d01f212b41d2834f0b1e11847a8816907e620cc34983f586a620821f9c1df097a1564442434f89a60d3a1f2c4d30a6213ba1d2c8d3074a23c21e4c6150c3612ba1d2c55910690e162c98f7286ff01a403381e686bb06dc0e48dfa86a7116c80640f981f23dcc2c984db069f014c0278531065b1aa429040f98b220cb407c83531166227c229835d069e0d9c36e87fb0f560dfc029804f036238ec2428e3c86ff22cc029804d009e34bc0d48543099a42144534367809a013c1afc1b7036634ba1aec05300a201341ef83d11e560b341df884886a703e40298051009a0d4c44d855311410d4e1a9834f07be0f441668f2b077a0efc4224353809a013c2d28d81036238f21a7c053009a3adc6aa84851d650cde2d08eb6865b234c45f8555106909e600c82790e350cae0848fe921690ca628590fa86371ac48bd415782ae04d409c851922f50b9e1738d11085a3432173c42b086e343a172c0191ef90b8e0a48317069d0b5601980cf0dc10b0e26986a920c10aa62e9879109150a263588110849f00d40198c9e849b0bac89882cd03da1d320acc63904c60b6c1444075874a0cc2039c1830f663f0a037c27701820272020c275059d00fe30a8625055100f616d908a80330064126403b8c6e4ada00ec1b7039237ba00dc6970635006600d806f007600fc039803d05b20bdc1eb927f0032239c0ac86590076010400e88db049e18d43ea866b096e191423d403d8032239c0ac803d007601d416d884124fa0f1c1ec83a3105e22441da907a80eb006403a88ca849f0064127815880eb006447381590cb200f401d80410f0e22b498d87ff0f5e0b0c46d863500e90b0e01f80410b961fd42f58633020d093e99e888082b3006c00c885280eb490c3354071876a0b5200cc03d008200642af8f730f0e0b0a00cc041007611e425b824f0c6e00f4279878709aa01c497b85eb003101c612787d51e8e4c64452855311450066020803d09e61354347878700de093c00d8073007601d423c84c908ae11fc32282f70c2a00fc259815909ea01c400c82e505c617d42f685f705ce178c7c7849b19d63b1c6d78d5b0346036402286f7026e3812172c2e505c6093c037803b008217b42dc82e71a163e3c2f142e5849e01bc01e804105c617b42dc82e70bc63e3c1728dd085cf23142a988b685cb01bc00d807305ee010478586bd0506418c78c8317106d0b8e460855311690a5e34e856b2321093e14b824f007a00fc020886b107a12cc32288d90c760b94171869d0f0e22aa172c01b109a0eec43e42e38d2a006c42686590fa6432c446838904de484216ac26726c50a5e127803d007e20f41d39076849f006c01f8297109a12cc46c869320e6093c44642c1872619b214bc63f003621f434f884d10d60eec32c86952591093e01e803f07423da2117c2fb047108067bb8f470ae60edc33a417b8ffe1ebc97b41078c9619a200ec03f0082439a00dc22f003600fc259887a803701c400c8041007a1e1c09b822f049a01bc00e803f00e601d408388ad11b6172c2e685eb0bfa239c30a861d0c66190c00d84210c9621040bd889107820b3c16c86690faa3d1c828824f117105ee325935b259a1ffc1c887af065219a2083c24d0d3e08bc14b82c11076080408383a711160e24432869502f50b0601f84b2852f0a5c16087fb008200f43c382e2858309347a986e326ba0b9a14bc63f00e20064020803d0f0e04dc117824d003a00fc03a864b05820b541ce8393052e172c2fe85eb08420ca433482e50fa90ca601e803b007e010416e82df05020a146738cb7194233a421480470ded0b56126864b007e4b342598296858309341cc8695077a13a2117c2c1007a0104117887509e6) (ReplayFast.packedGroup 6 0x22de40888b7036e06cc68e491b875e2802489c91301ae037c678491399a6036c74348e391c635240678cd29207240c48d891291e323c46a8491b81b60354647491399b6033c6a8490381ae037c0688c9891e30d7475348ef836206d46b348e9829a05046c348e79f5a3de46b248cd8b463c32464c8cd11923452472cd491bde072c74548e381ae034464942bfa0de1a4c15f48cf828e233a470d12705c1237e0698d5091bb10ac79d48db8362379246cc5a50b463cfa46bc0451a51235606980d9191d0fae1f584f291a706e40d88d8c919f052c09f8dfc919b06c40db8d8a919706c40db8e34919306cc68c484f8aa615644c2451f8a3e213c5fb859717f922262b585611309213e2cc85a518f9147e427851f11962322427c51f11960f7c29b86b91912058c61f866507a20f64631884f21ea2332427c62d0c421b34444908d0766213a466cc5918c630fc31686210c3248d40418b43054e03941428b6b05a60acc4d648cb8b2e147a464c5a11905231e2b38ac68a3f31f436586870cfa2104463851f175a058c53381cb16c9231e0aa813502122f445338c7d038a2d92462c6cb0b1d230e193869091832304461824904763b92461c8c11dae08fc77948c1847a092c1238edc86330c5418c8ecc8a27144c8c345db8486176a45fc69d0a0113fe18484fe830b045c0cd81848d571aac290474f87823fdc26191a30e9d22f66a68e45037a37ca45cc18b031e327a08bd069022d22de6f18e47036234f2408c811038606b40df8d1e902304c40d581a91a4d07ae0b281eb035206bc6974165902207ac0b248119a6637640e58e4c8daf15944b645e58602256c1808953060217944aa868f0966101436b45e5860222bc49c895d20b21fec37189590c9620443fe87570ffe1a0c17c869320de154c4a8835b117a23e424485eb0bda1b044ab85310cbe17944a7821f204120be1fd803090230c0449c895d20b21ffc3d78205102225544ac863712221de442188f8902308141808305117222fc18088af12722574347830320b21ffc3e488c312ae18ec2a98951060a1fec37188b71172151c83783890cb21ebc4088683105e185432e88c112b2253447c84b9260a19ac2f5835b05b21b043a6872b054e14e4841820f015e020a461d15b12b1230632e89591fa22532417c7c90d1a1a0c344863112b219148ad88f9105e255a45fc09902e922f6346868922ea4bd44ac894d0646255a45cc5531ece254245bc8110aa61c944a848b58a7214dc37043ad92920eb448f48af915e0edc459c3af129522c62a9893e915f0c0449c83bd12b922b62a9895086430c847cb48ab88ba3f62052c16f014922a613588a78b5e190c31842c184ca0b02452c26507263be2451d1191ff12286081914e913f1a3c276489b8296053c0a88d9c9133188431584ae9123024c04c82d2911b1134264488b8cbe49720f5c1ab03d5221e03e92d0910b34dc72081b11bb922068ac8f552571218e6ca8e47032a3332404c02710c5201e403880890fb07cc118487b875a252a35bcf970d6e13ba43cc9c1025e273a43aca81025e2b72439cd511cfe0ac474347b380fe04943d9487192de15dc4bd486f8d3e1a6c34e8a7a901320244e6486d8312060c6d0452f886e14ba3f7c7ef12a605b454e47ef82d605bc4bd457990821fbc571857915e921ae4358caf031a333a435c19103463662432c4570cba12ba431c025061521867aa932c90bf101c863425380a2094c04141f183e2086a42dc26525ad21660d0819b1b4d215607490b5078205e23f7c57f25510c461888cd91d3206846d043118fde065c18848538496053480983548fcb0bfc3f2484d87760812425ccfd1b8e065474f483f876e20fa424c98512a20ec449f4847850e16e43ee48458d524c5a304c6091aae0a0c64a483f907e2a1a420c5730ada159c56d483f875e2ab241ec3bd077e27b2404c9a7077626fa403c807101120ee41d8aad150e0eb4515483b9076280c1dd8a7090770ed41d889fc90730ecc1df8a74906f28241de89fa905f0b6c13182b686871a7c1a145718ae215b455f48238ae6472240fcead0b723a8a40ccde90362350a163c2c7211e18c2405c3bf13dd13a62f584e8901327141d689b0900f0ed41d889a4900b1a541c793288fef15cc99647f59da23c4418b8dc08fdf44446e047dd93c21f744ec47e98606085a00cc46500311f762ac89028c47188c9ad47d38bda44ba3e7c655254d0c466d0819b19510c3e18783111b8d08e617e82388f7f15ac2b28ad88f674bb427747998ca2192c5194791a6020ec41dd89ee8f1b03ec902478b8066036480a472f828a10b4397436b871e0daa3c3c955072626523c2c5af0d21137e1d084de8b93190c2e446b3a0961acc84e4783876a452a3bfc27507820b4a3bec65122dd1dee7c484ae8ef30b6c92f445988b20fb23bbc52307d91dd61e083868ea702340ba474f8612117a39ec7e71fc63f7a280c585025e140439d462f8c5e3b622f8c3bb0be11cee2c28f7a8033006494d47378032434a398c01925d11cae00c92b087fb00641fe472980324b6a392c019241509ce00c82728833006420c471780321c5a303c0190c0d145600c85148e3700643c2471180324612387c01912351c2600c90da8dfb006442346f78032202a2a8c0190aa1137600c84dc8de7006487246e18032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c08941eb82d207aa052c3b101490afe31d82be8bb705242ed45718ae615c23f2c3af0fc91de631c87788ca718dc98242e384860b8a05dc23b017502260ca80888c9f043c59a460382b62d72108c60304210ade32782b682bb03a40ae42a98ca60aa2139c6cb04e51456366851493d327a47894b6f9ac634840df8d3696db2db40d781bb17912db663181ad17b10076955801d1a4206cc6a44b69a6a232f21b6c3b706d9231e1df83b7106d21869528573118d0db6430836c93a703a49b440a393a6028a5b3c6cd22552d9665a81a31b0526b64d68d8296c7323c0d18d1696bf32d41418dec8af733641418e788acb15ec5af896b0aca257a5afc5630ade26122bdc98f12c215ec4bd49cd918246ac4e647bf8ab215543df8b0096b71a243468aca96b3163c2c984611ea123ce47985bc87cf014c018852307ce13ca46fc8df1cea090c7404b579fae3f6c08349a99e5e3cd478448899d7e3a2c3328eb68e071c0c74848718ab226a2176c2ed030e067466742ed9c9a064466f42e985da0ba404146d78dae263c44489788daf21c444486d696ab199471f4b339666064c0cf8e4c96673a7c0c38e6695f32d545998af90326363a5aacb3315f2367a5a8cdb91bae19946ea4b4d9dfe3c9c3328f2296932d24726818d1b4d2d260c381991b312d1e8fe8bfa963b28b456e866514cd27ce0cf8187178908d60ff89f3046928b65168b1c83eb492c18581f505452d161bd83c290cb21943bd4b2f985e23a2495c92b0aa624d2534c2db14d12b065978ac1198a068c6c74ac18322063464f4a8d951a2b046d145c993ca239433285c9151b066454645c993ca23943328ac11389084610885c8965b00d48384a0b941619aa56dc6350c721f72534cadb0fb921260c68b2c875b21242a983ad12b528ce7b690d707051dee22b84a30ef611e250cccc5196a070466f417d820605f239bca690e6d170604681790b8205d22e6c20b0b9923be555838d14c523965198a191b51238e47788e491ab235447148ef91de499c70b41fd83fa49d202ec73300b92d066b881b11c4d2cfe3228486967b02343a9919702ed2ce61d183a721492cde1838030966b02341bb81749667069457c818d1c892cc632282910c61215e42b9386965f06640c3819d1939235606e88d4965b068c0d28cca9023191415346ef90221bba595c0f301d6128a592c35b0661236e5928b2b0356236a595cd3f035234aa58acb151bca34fc0e48e6c962b2cac58a8d2a9657070c0de8e2e855735841558e569653389c6b881bd1cc52c7666d81a71d3522e658e88b91b452c9e12c90c8910b221459381ab03523482593cd49037a37ba592cdfb1aa206f47244b2390121f6a58ec199030e365a58ac1bf1aed2bee0d981b71a49004e07e801295f306640cf81871b2527c638a8a3a844b37bc74082251cf5117e8b2907902ee117c4f84aefa1ae03da572cea71bf606fc7244add95ba067c0d38cd295bb3a0c0ce8cec95b717b44824ad5833e2b5256cc193034e3312530cf8110fa0cd2516c19f033a33e2512c4eb0b5e080c2e549e5944a27660ce81991945235e7348dc9031233fa3f4c7e9066520be5308ea08eef117441787768fd31fa419c48b9831a3922396c607066517ce19983390d1a0a3a14cc04711ad0a2e02580471bf109162fa85f3145907f64f281b50352396a0c2c2990515028e4ec80a31d820914779417f9f4205fa08dc6450bf5045e0c2811711724a846c7400f8e161cb408d800f01f607f46f64ad5833a061c6654acb80b20c9451d4ac7925a26341c789529583068c66d4abf97d2064c5db4ab988ae469a54ac19911912a360ce8caa944b28946cd4a89815a02bc0864a7b867a3ee253bc14d1f6d0a6e146829b0c6129d630b8629054d080e0af810504060162534c01f02e9299e533819d033e33fa533cce1034e3a82529ca53033e06646e44a619d06199474d4a539d4206946d4461b8c36440230ac615257d28562918a14947f47cc7f348e9947e23a40d281a7193d28fe0cf8199033a329a474ccd70346367a09fc8e9027d004e00984789477057c851447d8c8a11f2519c199033a32c2512c1a319a528660d18ce0942b4d340184a13950a12e453b429f9c323c441a08ede851f0a7c14747778eee00c2508c63721b2280634a93589227244c5004a0d836606c46bb48d78096235a09fc13f1b06050c6ce4a098096011c71b49d981462762489c0dd1225280648980e101b2336a4fcce851d1607346f749f1812612c24f6cd831b42072468b49e98366387245bc8b71e2638bc19f8ee8916f22dc70e833b1c1922de19e83411dc504c645b8130805b16cc01648e7837234721aecd2b06ba38ba408c0dd11cd04c609888111a6607246ec49c5938a368a377c6ef11cd27966ee81af1c2d278e0d481b3036a39c2393c0dd0e4d23a60a388e893c334ac3328d3091bf09041238e768ddf038446f40a38492090412389d31d9d021e022808700661bbc16a86fb05b6028a4ecc9cd13a708dc8db88c0939b090c1258ec8938b366c3328da88e073a043328e968b7300dc2dc843523b50b5616a87031f7926c625d901492cb011c4b2481f903e39e24d6c3171bd9269e6b581b31a4526964d28e59039237724d2c1c3037a38524b2c0451a3d044e44d811292c7379c0d98e6e827f05240a3813f1be1) (ReplayFast.packedGroup 6 0x2e7c0818841023605e402e889f25161cfc237874f23790e7e1ad8f9681570cdc5cf810301561efc08dc1a711cd02ae42a83cf11aa1b5c4738a05050a02ac37f877102f20d941cf8553023623fa12ac12304a9275e24e8fd924a105fe5178337007e13d423888e90dae05fc4eb80f51239275e38d83e109de0a24347805c82ff0cdc27a847111d21b5c473871b08de11a427284b7173e0eac1e683cf10aa281446a828509de1a3c7ae8f630bd605fc495836513ad05fe30a817e945f00fc2c7491d87b6059c48e492b971e24ac1c7838a940b3c3c2d18e8a93af02ac37f8771073e154c36889d702f627524fdc28511c51c6e64185a317f9095638d808304aa165a48ec4f509ca1004360825d0105239e66f85a31a25233633082d28e1b1c3408c48c18d0213b2439c3b51f8121467ae92ea8717256c49a838b1211201e4ac899f0726241a2f7c3b702f511ce2398f82807f00fc7b34595877a0edc49c43c988b608947ec403f807e0d6c7cb8ae683d316545da403f83d217bc48d83e1066e151c01f83c902e605c48d185930062201c50788870e7e2cbc7cd90311f621894257473f8e7e0812403c6f321511cfe1df8bc2879300fc0f48337174617bc1f0891b0a8a164c39f82f105de198493c86cb09de040c0ba92c301260f2485d8731248e2c8a39fca452716201a2f7d09d02d200fc0f483370abe15141d5859309063ffc39f83c106f61b2c2e0883d079e1ca42f7837d02e205cc86687db07de1a9c7c4885115b62c7454783f71e024cb43bb80790ffe1fec400823320be1b8c38f81f710e607e421289fb145d21465d1891d150517be10287db04921a643538a690bdd1ca646687291d0d17be5418829120e267c4d089751332098c8b684bd04463d0449980dd03c208d42f7473f83d20cdc1e785450d960f0c19b82450b251786049933b11d111de34e869f1279091633084ef02061d4c0ba92c30132024c1e482d10ef617847c886c083d3116c7b881e9007e11dc2c98497044a1514122848689c72efc5e5424582e605c43a791a30489121e36584ef219a040c23792c288ef0f8407a873f05ee221c9458255066211667cd8ae687fb18dc31c8908851b268c1fa890a848b00c4237845883d3116c7b882250a8a1b2c27790cd020611bc243403f83d20f8417582451746246c14686cb007e05cc0b891a307f900fe32184e30f22084c50f8f5f25861d4c01f4295871a2a62146c1e9048a0cdc2a383e10d96164c14a864508fa11dc14684491f3e407a14ac91b17460f84175928b226a11f414a85970f22138e4738bc0848b3dcc0f483e108b61b2c1224299978229441ca8a6e848b19147ff8593044a13147ec92c30dba040c0b34225893a164a0f4c6cb09c60cdc1e785470b2607a43218225078605cc0b8917704160ff2112c661115107a627183370b2615142a383cf174609f4365864508fa45d491e91790dde2b9c08191ad167e1d4c3a6865d094e0dec14c81ed0b8220f44608a4d10e608141228b19020604943bb813d03d2067c2ac822510a242b2439ca0510e623342d18eed056235fa526c1030c8a48f419b859309062e8c4cc8a83149a2c6686a8776949b230441e91ad0532040c3778169024a04f42f7891d833e156457484bd164117be4138993123a25d42f78223025e40dc70649c5834a067c4e24a058cca1694394c5a11d11170635686908a932934499899f071e2562271d09d079e191422d85490a8a138c7ae85fb089a17042828b3d22ee197450245498d96191422d85490b261274394917507852b9e26a84ee82f705ec9964a8f96322a3c2ac8996951f17b42ac899c93f717b42df869313362a3c57381df123121be43786d491cf27dc473838f13f52f2e8898a82977f0ef45414a4593ee201c473839313f720e44fd491b977e16842d18ea691b310bc79b483d91b23ae42d08ebc8b3306cc0db8d2c8b2b16542cc8ea8906f246c41b4791907a1e445224bc7828637f25e1c3b912952efe79685a51d5126ce1ce89b2977b0e4c1cc892493ef41041df8a06923f247c4fb8a069777192c7b78542976f067474c42398d9208e25daceab0b463cc25d3c4bd1509165e9458330866f165c19b4b9f974e2e7a5d1cba30b461694790426d84da00c25d7cb590a952eb608192c2866f2eb419b8eba8b2f16542cc85971d692eb62d185a51e792eae3499190974f16542cc8e9c97473a742d08e9a973f3a7c2d18f2497372bd42ab898e973335540e48dfe8b7300042dc841318192ade51e9045156d2e5e7388dcf031234225cac0ad0eed2e3e456895a971315642aa8afc970f2e1c15782b31a692e1e69e82b11ca928a65428b0b114628a25c2cddf1a7206c47214b838c7e0dc25becaab057e2a925bdcb13057e2c1a1b8c26506e11dbe71e81b31e5d10a60008435085231da36fc76f0dbd15ee2bd8e8496df1b1434d90b9204d2dae5558a2902662a125a9c027259526960e28d4e91cf0ebc1dd8836903339b468281891b9507ae4d28b6e82cb07ac0b28819036a239a5a7cb4f17fa2ee40e28b52969f2dac5ec81b9169d2dae0d581af16d52db65b68bfd1772071c5f74b7980020fbc2828aae96ef04248a74b7589b63d925b8cb71131e15fc4bd4b739e0249da5b8c5670ae626125aec131093e126c91b45d18c96174259ace9524e508d687b82348227)) (q (ReplayFast.packedGroup 6 0x20e632e92568813135c87842a988120aa2411c10309c91efe17e83728f131a4c3c4931c8f7317ac45147838d4a0bfc3f0477b8d9a27c23b8c68322f91d3e12388e08e6f067466646f7880a1bda395c7830e4f3d5443945758aea2b220c0c86310da33640c08ca88e0f1c1c425471b96662d245a38aca8e0f216466f8197195d1bfe5b58b128de73c543798e328dfb2504099895285ab011416a46f3867e3baa368c2b3056a3b6a258c6210c5612c2367ce611b82062467b464799e636ec0c48e5c87d72a9c7c483ea8c172bc42ab8b0e846b39140e08df28237046c11a8eaa8b9b0af472381cd1bb116fe5eb81a91765027613d809c8b6f1c442a745999cc63c6c0df8e268b2f29d446182a08a9b00d40198ca684af095c10a451980fe1c1a122c24515c91406932861081db03b47258ea9037e37f223ac4750a0238c40de8d788a0306fc0e18d2c889311241dd81bf1a5d122e454826b239901ce0398ea900e6392c0e18d5288eb350473781c91bcd11260e183ba823708d408d43bb9af639c40de8e3284a711241294359877220e21abc59926850c3e18781ad0c150c3e73881b71a8508d611a89e31bd206ec6f142bd8382071c6fa4245848a06b40d48e2e848b39b40d98de4846b06b40d48e32846706ac0d48d2481db441c4b1407380e639bc0d58d7880e706b40db8d4080bb234c68d403f80be00fc23a8578807f0914076803f00ba1a2c5999089131e2ccc4b7898d0d1625ec80782050cb225041dd869d0d8e1fec26686cd0dfa08cc8d68165025e14048bc8de91bfe33045d88541029e1464039423389ca462438a89870bc624b202ec24501da00fc11a83011ee6425415e810302461174103827b011a024c7ff805d04662cd418781a7033e337a187c96f128224040978cc1079e27ea119c645054e11f4119847e840f148c10342bd89ea43b47b484ef080210141ab83590e12148c10b86dd011a204211ac24501da00fc23a9089212a08d4245830f020646cc22e81770e66024c15e8645203245aa187c4f5201623a41f784051fee26344b7897b040a24b44c3869d099a1a5431d91390b561ffc3fe905f0fc20c3c2df448b88ea2284046824508ea4254222c52309dd0af659a829b8536111415e44879af638cc0d88eaa848b03b401f8487048a15e42a68458848b121c076803f048a399c8cc87ee848b00fc24380ed057e0f24599898d0d86263c8cc88430489121e23a817882fb02340be4481848e1c9a23ac0ed1ee511b6081873688b3208c57185831599111614d839b073a26da1e4c3c9088a0e741ca89c6888b276c1c88aaa857f2b1c4778ac7072a0e6c52540ed81da163a122c98d12de254c4a0898b12f6261c266869d05fe4c642d58693217108d65cd8b12844b335c0c88e4481db03b47b341f78c861732076c1f70b1e15140b9817101da468c103d0f1006103b607681f70abe08947ff858f0b26151c2a2803f02d20afc1d583c1048a23a41be837b02e205cc366909d088a1c5487890bb219a1a64018833709460d6c92386a70662219411a81f9040e283c2408b1d09162c443cc86d0888b163c2a385931f3601dc85a90cd00060cdc353877a848b263c4b7890113162504102869d05b6098c8b68f41125a088c38a86a7131107de01f816901da3ffc2af82250b1e164c2a282bf0a8e0e7c277810302ea009c2228123219a0fbc1ad824507860f8484e936b0b2e17ac0fb92ef12024bbc2db42458b1e43340ba80990a8a151c2c98633066e42ec3708244888b040c0ba809324f23e6c7cb880900fe1f6c92384450786221c1f044458cc2121c76c43c9931a16dc480439f907e2ab41de8a70866f11bc98f42258b1e03b42a38225079211f215fcae1131a2c4c5878a850c9604bc2e18279833e1ee2112c0ed0a8a151c23e8225090d08ce22286dc83ef2dec15f8b7d1ed6288a076c58f0abe151411980ed066e164c38a869922120c040b886cb011a05a401f90cd21e2427423a8279006211b47cf8647046a11640fb81f9073e122c36786d193be21bc8c887ff0d261d045818a2302b21f72245c19f073a273c4ee84bd13810e7e4c7894123a2245c451898881db08cc2a2839f02e209bc076864521e21caa22cc45916250e7e11983378a8a0234277812102e903b607682f30e610af6496839912010a6e4ed898d072e298a119c233057a0fda119c5470536164c4eb826f02e21b2c04681690abe00fc15e8b3d021a427437986451f3e45d432384a707de1ddc5738f9b00fa08cc0fb81f9066e0e7c2458b130d9f2c445838a2b150e2974586448b90de1fec371845920de297c2458b0288b32c3c5858a290bda2c121cfc39f16260e6c532439f833e21bc3ff905f073e1b3c1cd86d10b7e297a1cfcba715c10cde4c6892d122e262c4c48941130e1a548b142bd80ee116214dc75302062b9a07ac0f5053505fe0a2817e84ab0a3c0778aee82ff05446f840ab829a050470f403f807e46b48c384ee807f02ac517803f02fe0f3c4208b33066e03d41ed8b9f02ca1c6c48e8255237622344284255a11e03d426284a104aa0af430e8645070624aa14dc29b15dd05fe51780ab007e059419b80e9173e21048478b33140a1c6c8bc88e7050a05fc32286150922025a0bfc9090aa623fa08dce4d037e37fa055cfff145e0cdc01f817f114202ac1cf83e103d2) (ReplayFast.packedGroup 6 0x85e1ff82168827446c10986bb067100a6014802f08ca19ea18cc1cd063108de11b831087f30e848764335877a4482187c1b71c350b165de88f9071e23d2160c0010d9a1c54851405d80ba49c215ec59522121cfa11bc2370e0d0a4e12490ac846b08d40d781b51bc102a608d80a90b9a278c6f1424b8bb20b4211bc1bb039e2b646a642298376173210dc21b0452071c0dd81cf1a6508a610d830f1c9a070c6aa421b843608a44d28e46845306bc0dc8d3c84370c3c7554153916625720a6c64b0cae259a0a0c577118504de0b4844881fb16dc3f640d5821e2ce2063d2d5244102ee0578a54815306bc15e40a385fe4c2202fc24700bd022e32f822881031a0435b406581aa121202fc34b1399016e5978af88093053424040438c7e0b02003c3b7110100164ab89050726266a000c0010092017a000c007000200e434685af0b6a017c04080a302a61ae402d804f008601440298005028202ec214806506623ed49bc827d0f8e42f459d4065800e0204051815300be1ae402d80510176014c21480010072010c027800502821bac385806500d202a2032c05300a2013c34685af0b620a4c19a921d10ba219c434808b163e313462d878d1719016e05181530d1a020402d83310b5e16d47da806480b7017c07e815f0146016c29e82370146483402f86b902a646cc0a08136817702ec125823f182d02ee626823d1851028e00083ef155e017c040868d02a6028c199815f066207e410d8121018e14c451b80ba8437001c30f86290b5e16c484688211066203c412880d0d26458c41540a382a600041f78aaf00be16c42d986b9014603f48fd91b30a6200140a08413154e2f345d481a917e504de00280010b6216cc2988413154e31dc8f885b8817704dc42b408180be03f400083ef155e02ec02d844b16f2120c29883f9078e02040be91fb21ba4d2a05dc5af0b6a0a7410d4081800e017c35c84730dae020425b85b10b662a9c293800107de16bc162808100be112c8d680ba88e71b5c2d785b123a2163c64343f980020fbc55784c70c3e408c5188472858b2fcc8fa82c513261a74283421b865e086a0a9c6bd00bd02ee42b857302ba16fa003c05f000e01260b1903b00b5001e00083ef0c4e185c23f804901fa19fc8e1834f01fa012402f867f14da468455a8005269609f48e1805100021a342d885b3154e1af435c8141066210a40a9800708260fe43a58b61183e02ec61b467f942e2afa024c0010092017c07e867f1176468233fc05f0a6219fc342902315c215e438d4ae180be14c4811858e8c5f19843174adb82121d4a4f9c9f31772064c5f54ad99a2e0684647473382f21ccc7d84a0980663342145d2ef176e33da0a0c14117ce050c5c94141828205345ce404b8096011c504828b0b4e38e256ac6250c5a18745d64ac9829a2b22566c68316b529a6534859095971854150861b1fa60862564c14302a237f2563cb85158e352c0de8df0958f06ac0d48d229533072465a409b8136151c0bb4a8f944641ec0db81c916c9288e5118b6295134d3c746480b9bc206c469d42998532202c43248d793be24ac33288d6950b35bc71281bd1cc129d60de8c969093212465381911b25202e1da89f70736202a534cb750b25237621c843711b902ae0bf80ab178e3a4a120c24704823b2a52fc1030ea52976078806294ab19142639276949f03ac0b04a458c2a186c2574647948a191a355c41b0d5529360bc8af893670f1c09848ef91de26ca517c26f21ad0a7e517829f1c4a0cfc77347398a320492152d1b90549089e11d82b10176089c39c874a94930abc4384a479a0e3c1c1418ed4948b29140c781a11b212916652818b199128be14f833d06763822284c509147528a61e983dd11d1288e0ce8199191527be8d98844937b0f441e382248683361c6d883411b7926de269852091df0abc4f7489b9dce3bd41588d6e829305440a48dc49083034c0708d70852b210414a89bc8a6b11e422e8a88854b09ac29a82a4844b2b5456c8224831b391c0c68da08c0303a44db4535a26207b416641138226226c29a45ff8bfe1804477417f829e05fa508c07f02490c6618c8df2936f126c4db45359d2605240a68da48a6714d42998082940b011c0228d2493f7399467d81891b8927c66c48de1031232ea18ccd89032a32ea189c3191b5a0c4c6de49ef856635724efce631b86062467c49db84b208524ebc5d90cc5273e2f68a108c172e2430549bd908229524dbc43f099126ce8d48d6092c7399c6e3818919f924ae6da8ced0312395a48fc15b214524768df86c0922f33740d18da4891f101c059848e91e71b1432c82631e9123be1ca89b291cf412c7a6909890cb247c1cd839513dd17fe30085ff149d18061cb838d0736272a1fac86507ea0e6c4de44038c02100a223c601236a111c36048e18c6a23ca461c4cd177522a60c88cd8910f221c0ce8187198d221e720819119a5218e443819d10c5221e4438e42911b4b9c0cc819d1949221e0c88cd490e72b041ba907a90df1a94117486d8cbe4a32432ca6f072e27aa431c1871991216632f82d28b5b16b45b74855832239822ffc38d072226ea278c68109e108a611485ff24ad21460fc91629097084c9b34425872a18dc7eb80710ff61b8c21243a58c8a0e92420c39b072a291a41fc39514911c2686887090e29))) (q (q (ReplayFast.packedGroup 6 0x192c4bb885d11fa220435b87ff0ff61d143d786e31eae24a4455894f2212081449e873f0ef2419c3de85eb12e6087c41c48ab876e010a42ec97710ba22062c985531ee625b242ec6370ae6192c2a9896d1ece1b2c0b485b7040a4ccc3ff87c90f5e239c4b8885d129e1cac49e485d8b9a24f432e915b12e520d61fd826c89cb1dec87d912d09c920ce26c83090891130e22b84c29057287416d89d08dbf27d41db86de904b12e434d856f161116b650382050ab2280a2bbc4cd0aee16b240eca23039e41f2393c2fd1049124e05684928e4b1c9c3924817834a2cd20c6d01b0319205608887528bd319742f44813876e1fda407c39d0e291f6e21b843b1e71025e312861d01d2025a3bbc3c122121cc6175824d0e5b14f40d147258cb24cc22d7c5af0269008e7b381730046007a388c06b0921007e00f88aa8e1f007c4404105803e041237bc01f10b9137e00f84de84db007c13646a1803e1a82014c01f0051111600f84448a67007c2994535803e14d2370c01f1169194600f86508dbb007c37b40fd803e03f2103c01f040d1b6e00f8b94807f007c01f42e9803e0ba235fc01f0e591ad600f8a148d17007c3bb461f803e187a1d2c01f0749181e00f92848033007c00c459f803e1cc22a8c01f0e4909ce00f82728a47007c30344dd803e48d2264c01f0e21124e00f870e88bb007c2a8434f803e3faa17bc01f09b90b9600f86e082ff007c36e40f9803e1b6a07ac01f0d7d020e00f86b480db007c345406b803e1172034c01f0a4500c600f803080cf007c0414053803e0b92028cac902fe3a4a027c04f1e62169c797404f8b3a167a026c8b11291008631c87da803f03e4010801f0d9a230c0338051009a01ac03684c9093a124c07a85cd00a642dc17b4021803e1b34461806700da008451780f9069e1322010c0f9003e01a403381e70042014c027812506fb0e841ad83e080a70df44de805286fb019c03684c91186124c00f86cd00d2079c01090790a8a0df40278337024a13b435785b4869f127407b401f8042007c0ba88c3069e2d62027c0530042007c560817500a601340278ac111d20dd454746d3839237a202cc059066518be0da8d4e86ff192c50543678c6a4c0a11fc2f90da5078e2d0835683c30b6431740878b223fcc2c740539066014c04388bb009a013c1e88164810f014c04386cd069e164c2c7846109aa3d9c1be837b01f20cdc24086af09d9021e010801f02ea20742a98f67102d014e043806900ce008400f804d009e014c0ba81e70261021e41a857f0b0a161c40b88151e9e204a029c04d009e014c1bf848706ce2e62029c06900ce079c41a882b0c9618dc033805300a2007c026804f00da04c40b49079103a03e425b84c9093a203c24185890b9a0cd41de88151f061ffc0bd84bd025e1ebc0f181e11a4e382c7168cbd0cd608fc2178086918701a4033804d009e079c0b288bb9ee641e2459c64d25f11a8e35187ce9157043c59b81748afb161c2be8b0090d3115c43448818c0e112243dc41b218d21a6322844a90cf1d1483345078c8a141a082c27104da0414396485d807e4c34573472b85fe1a7c395451d8a3a134c97290c090af071c0e08e2486bb23c4506835c906f19843bf409d82e6027221fc43f0a0920960b5836c8237231c08d408f9c6a06f46be406f811e01ba410c5a104891f1e07280628a3719ec28d419b9c5206a474f41979c9a399c0cb819b1b32333c896853d02c914463e3851121f51b4e9a286d2901b14f415047f987420c0459247ed82aa44b494181348ddb0f041024151886e054437644f9804a2842245c3250891068e15086150c36122a084c10921d104660d184bf253a04620f7c1a303de13e2218c925126e04cc491409581f6025418b84308fb7098c16d82b68be325244d1897712d217c44cd45ff8a624c82162c5ff05891f1e2d786f88f43337c66781ad1a111e36858928a8ef716bc09d47718d52185a100c573076e0e3c100836b0fd61fec7a547678d5216c235dc3030d751d560c98ccc8e371a541c7835105fa1d5238ac63f0da51c260d3819f24d911be34384ee87171ff489d426d84e209b2162c2c5071511a6237846908951bae94b895d02da2a8a1acd1b1095a1974553425184a24902114c229124221ec4ae4229909a24e41da890e82370d6441b40a9823608a405446bb84120cc2350c6a909ba16d2154c6a1055100a693c80288597411c16582c68d6f0cd4558893c86330c4418c87068d2302243d0400180022b52346c0010ee11a160008b308cff000448f45098002142233dc0010ef519460008708866f000419b40f5800203d22e0c0010b81095600082548c630004961462980022d9a0c2c00103090a3e000828e840700041014627800228ea30fc00111550b1e00082c682af00040ab428980020a2218dc0010635130e00084c280b3000402c461780024a1a2ecc001262117360008ff08b7f00043b345b980023e522dbc00122e9000e00080028b6b000438a408f8002023a24ac001092916ce00090a282230004088431f80020c7a2d8c001232516be000917a8a7b00048bc450780023eaa248c00109211216000919a81ef000407b40978002025a240c0010fb50416000810488e700043fc444b800218c2224c0010d210ae616d82b88853192c3288b1a87ff1b54813869d12e5) (ReplayFast.packedGroup 6 0x33407980e51cb200cc58a829b08ea051421b823d09ee1aa4378867f048e0d6c72f423d81a206040c781610312098c14d806301ca03cc58a8475086e378c0a28d3d0c0633340198a5d1cb20334023858f0b26120c11e8e6b05821a9c7c98e55170e08ec16a42c18cfe1204193835b1ca2397c121903c853714c45ac423d828a07b627e8a34831f05840c48de30302401c87a80d11b2a063c29e8a4f0c0e08ac72f847507ca163c22d823d1cd61cbc27e87a714f21d8c19f85db1caa39440ff81ed04aa3b642c9423d81d6034429e822b07ca163c22d8a4f07b22a145198593057e0f2425385f2831f05846ca8181053600820c4c18101a206220c0c16100420604896818c8303008472380d1026214f439b416180420b040b08181225a063c45441c1848e08f474284111cf9063e0d481831979062e34183250b65058616080d102c206260aa85d882c3401c010833301ca018c0f3816116fe070409e8b9702ba20641a18047031232a467a8d07006a062c21b86cf07aa33bc12380e1068e2cb20c4c0470066063c0c480db0d9e37346de83d5086e36dc8198247068f04bc37843439b16062465e433380420ccc0c783d915090cce53a8cbc858300840b580d10a7a0b0419990f5200e03ac26e815507ca0d0c5198a85153629c40c5812f1b150d0e1ec833381a214f4160818d00410b06896860302610ae6805833281a31b3436580d080ab43d4803815500aa43a214dcccd034244320e0c1c11b162e940c4853d1979098e89680a900c60394115c3bb035706ac0e281c11a4d06ae69e81cb1bc5049e09383bd077228aa093c9fd077e2a1a068c7ef179102e62698531213501263dd82048043049c05c8953131626344c7864b00420814068894105fe0ec49ad869f0c4622943fe880107120f243ab871f05d606ac4b780c70b0a04bc2e1873b03ae0d140ec85930166012447141ab8356263c4a0869f01a202e44a9898b0c961f8c30782ff26b61ff44c686c30c6e09841d886230792049c3ff87af071224344c386930fc2132c010820505d61dc47a786a9060a00642f38753102106ae4c789410d3e034405c89531316192c3f1860f05fe4d6c3fe898d0d8618dc13083b10c460f2409387ff0f5e0e2448689870d261f842658021040a0bac4bd83730c8a20444b78a1b015e14c4107859e8043262c4c7864b024e02e44a9898d0c6e0ab403883b5035625bc95c87fd0eae08ac1b489410a5600844c4422b931e02e437e41ab8172254c4c781ab026625020d5c0b902d22dd43f74127925a26344c580b9057e28043f58f7712a6250487f80d182d202e47b387ee817302e448086cd01a21aa426987670a620f9441990c10b6a0be408a90ab080a24b414d86c109d2261a07cc6a909a60f942da91b281a303448c390fb235a13ba068c96f01a203e44b0896f0b062504352812f12f61634229898f176202e44808941131a262c31b83bd11e61bb471940f992821b344c580f912f6263c325810d12de1b5c2c784e5025e13341de8e33117e0f1c1e88527007d043636686a909a61d9c29883e5218220cc2da82c1236642ac202840100fa1aac302928a81f33d3c4b780d1931e02e4480898b131a2ac43fd86e31eae24b41d0910900da05a406840b992821b344c5898d131e192c34f80b921ba24b434a82fb074644d47b691a30d061a3c184816901f2043409385510b12157c4b783ff220a0ef42e8812f0b861ff40ec8757007e0d1431383151b15049e08680f9131202e44c6898f21ba24b489a868f0d06250417d86950d9a25ec2bb85cd0b6e25bc102910f0a620f9425391b3136d043607c80b921ba44d418483a323461b3430f87310cc503e605c90dd226a0c2434786830746468c07c86450d9a09bc7cf90cf22d602bc05686db087e145408640b9824e1a9c4c6898b131e06ac49683c1040a192c4a0869f07563f543fd86e314020e2413786cd0d8619147cf89610172161c86789870bc6132c2248307168a008c8b58a6912f614f429f8d42842305cc00f4127931a262c4c781ab125a0f04102864b12821a7c1d58fd50ff61b8c500838905f61a543fe87570ffe1f2413786c31312088c45191170f9e14ac1a1834923a2132c203896f0696049c32182110d521f042eb844702fe14cc05782a68357263c4c5864b12821a7c1d58fd50ffe1ebc82f898d0c6e210c934898702d21a4c06881ab23a219a42de82d903f23e120d5d2690d9a1a9c32f822b0222187a068c0d1128100861028ff910021c7c3fd8f530ffa1d5c3ff87450cb21a7c1dc86a702d213dc2c2812f04c602cc0d580b912c21974010895307861fbc88186cb05621dec0f583df1be900863539269120200844c54263825e08141dc81d503b20d1c934890104c60ae44c54347840a0ee44a983c305fe4bec8ae834507123fea068c98f040a3fe4400871f109a0d6c186813312a6179436683a10ece25bc2c2812f097a075c0ec80d1068e26243538059007d0d1e7fc87fd0eae1a7c451822310a60d1a39dc12f0e76200438f8585077a075c05987fd0eae44243308953114a440c3f18901043e098454840a7a2fe029a246c6570ade1232174c2e904d6191440882a3015e083c033415789b641ac0ab85208cd70b6c33587d51e8e4b12261c641098522c68258996910325e44ba885d12dd0416316810490bb)) (q (ReplayFast.packedGroup 6 0x4a340888349092e1d4c23e82c480e324d44998927126e00840388347125e0c8c498834b8d4e0d260118480868f13547b3909d23424622038c9271266008425c89370ade18dc4928071058a0d1c4978349040a4bd4498891110490d2631b8937076a24440bd4347924e24dc191893125ea08147b38169086101c649b86370cae01c4102834712624bd447a88a512450d1e49b863706462094488892e8687154c010433f88b60cfa1a0c45b0d2624bc19fc6dd0a72427217bc2f70a410cde1cf80d085633bac78482b11af50cce17f82670caa088c83a876b0eb21f2c0de92fc864f049c01441d193ee2ada0e0c1c103a1033e2d380ce82af1b2c0ab43138d921e0a04ac14301290a361fa828c85ab0ec431142c790e623a2160c457066d04960928806853718cc318406f8b7e01ba131c02f0bd10976273867a84a710b43ed42438d9a20ca11ec6890d19087631d8788842f14dc29c806683db0f9c34541d1927225241c988f6838307041ca9336838326fc1ce8a72830b04240c2418f87720ebc2d6418b877a0ebc5284189868206246d9833f1b15062619e833b1b0906161c0830921d1060618987f480c3014403081a102c3342464b81cb1979053e08d8a84828b04ac7148e67037e3c7a095c8571cc207346f04129839a073c6924125824a0e541c889e6824b27241ce8ab281bf148c2d8409789420b1c04b8494819f053c06f8a34816b053c3488528814f01ac94940a1860a0cc203dc6cd00f60b141d480a10c3211bc8d980a702b60494012926b207649da053cba117d606a43198bc480f7028434486870cfa18b4310801706b61b048df807b09da167c129825d04b20cc41ec83c7059e029c05a8129019e168c5f741298b462f92067c6cb0d9a168c1d68871055e2f8205ac6210c5a0b3c36586cd1876309462f8a490759029e36586cd004220ec6198bef0c16061c41585570dfd028629886cb0c42186422b80b5014211fc78080ce814302d405380a108ae11c42758129093e1b2c319857916fe2f645a18b8b09822ff2094c6cb0c42033e2c784b4816b029c26280a10c42186422b86011f1e3e245a58f8308fd029e0508619014e11047c4842122ae4a8a053c61916e62262050c4c70d961b3429880a10a3e1fbc319857917b1028629888c4813f11342638066802f19042028e4f2096115c23f901701de3e0c2268017004e14e4917812309e9024624c846880cb00bc10b40619b9e362c0e58d1880a33c7c71281cb1add00e69718199034a3a62014c0d10c6600848968029013e028401c8df50022336429e8a5f1142023429d854500c2019486e8c2f24a221e4377835d0b26120c25f87970f2a1e8c39a855b073a3a6404880b500a214bc75440659a9e02346fa81032342049475490cd00fe01dc2388a2f1f060d74204850700ca3a92030c6330d5216d48d08767136e40c400f403981a244b4014809f007206c403086330142040c01080cf0d52137c8d08125136e01dc91280a6819f00e40d880610042076c0ee86330142040c2c78173014e3bbc29e8d0525de33dc1d091a1024a341c8668077218a0314681848303d9029e0818c97033e35bc1d083a3258d01860818a5f02ea024c64b40398042076c0ee8633014232f429e8a5f114213240cf8e25262a193c048801d1c36091c0538039006e38ac70183a1074611c403083530439029e6938045014e38c48d084eb090a0c3471588cb086a29da053cd27008a40f421b843306ba11c471540a18142029c0da81b9197a14f469340a7890e14f468440a19d5637d466c81cb0a7a353a04fc021033a03440108029013e0244067912d014e011c01981030c663aac0088e8f016a072c0a181291d52353c27d80930de205dc06680d9014242d484389f90cc211847a7818510f1033e068912d0052029c02380330c66008404f8091033a00447478143016a3aa4067903d0253090c0e08e78819f033c06d8d4f1dde3a9a05ac4e7234213ac2988acd090a0cbc40f85cb10e9027e04f92ef176d029e010819d1be900a689680d1200e4c34301806314ba0c341ad80cd01e603940948033014e211405a8e3308b215e48d884ad0c4a197421090d1005102d60958143028a091c05a8f2f039635da0a2cd6303963c22095cf15039635aa05ac04706aa1d843b180b502a204ac2758f29039635d2095cd7903963cc2094ccbd19de33d468280470286091c1aa87610eca02d43cd8d010a5e13ac68340a781a244b40a286a90b26120c2af806301ca2974301930d03b205a401081291c2a349c0e8871d034e3d4c71283a7065e0e845b489c713821f0c053412981a244b40a286a90d4e1a0c03180f3261a0d6c52e8021031205840c08129025629e20b0c1611de2069c1218ef5065e3b120b0c161048e08ec7668f811dc1062678281a702c23c6c1978ed28303011c01980d1225a051435485930906018c0668a5d261a401c31980210302069c77a9255074210ac93c92471e05060602386a90d060d6c0b081811d9a069c1978f10830300cc3408683061a0d543b087630f16054421c85c10d5e3cca0b0c1f905060cc41d38878828b4c341ad830d14ba056c30181030c6619440bc817509021514042818b064e165c1e48cf71c4a3bd41208f111da2050c2fc911e81a303440b081810312378c023818f04c6180c0318a5d199a) (ReplayFast.packedGroup 6 0xe120c8cdd9032232d2234c9170332067465642879382270c2ac88f6850311a41438cef05023392143c287050a3b12234ced11dea0a0c67b4459825e2a5a22ac56b08a9115e25d85f50ccd0b2e89783b4812f025c16540df805e009c06f440d8ae211621d9c58925290d4e0ba870f0206103215ac2b506a50ebe3b6812f0ada05ac0ef891486cb1a9c131423f8ab200ec00586370aa615641d9893f00060cfc1d383af08ae1a4c11f836488af0e241c984d511ee3d947b981690abe0d9417c872512950d967b9845b09aa3d9436583651ec61dc452f80010b262ae4160847c802b1a6c00a445587621c847aa87b683c70d740f1891a889b0ef401440ff81fe4852187c30f1be2352c0e48e8e888f120c2c6444182d212f221ac57d158a15fc56944338d4e2672218c16f0f7d10861e083a3049907b61ef81ec883711340798066882340c421042b191de226a157c2af056104de09b822b0da6350a203c703080e27a43328f170366388a203ce1103663bc2187c9a703620c3a02cc6af0d7a0162200c1b519650ffe29d800287eb39cc73686651cb10ad65c38e53056a34da1f3c62125c10f5603d809f201908f611e921680df198403743bb87761d5467b43bb834e21521daca8b075f2a042ac8942855f1b446af82af1acd0eb603285c6870b057c01f41538b2a054a1c1c67d07031d9c01f43738a621aa41f2912d136d0dc689690f286df034c12382b3215906ae0d581cd039e071c68e4369a3462b2a1a9cb871cb1094603c8250868f09ac153861903450d061168fbf0efd07b613781ed07a20e0a0f6c2d507a2438c36683010d0611cc1838309011a07b2190cb551c2d0b561378810852f1c2459a405da4e2234c68a81b500b909a66f98cb51bee38044238dec844f468c5a9404f809e3aa42cd8eaa844308845618561157908862b4856315ad081e0818a5f0bf5078697f8e3083af325c65e81b119b10536049801e80f7412c2028641201a11fc2268504800b001400140438aa6000a002c3431211000e001833f000a1f747b9855f1ece1b2c01089070c6a242c021858911f612e41f285310d521d9c19086c1069217ac2f788f8808700144858907004223f403d804311f101ee0028003067e1f744838f671ee6242c1db802111fa4c6c3fe88010e3e1d5c3ff87af0d3a192c31a81690abe23dc3f184bd025e440c13485a503ae0dfc1b3822680870014001833f0fba4c6c3ff87af1ece05a41a486a711ee241425e85a506cd008e2bd85a3148d00562f68b56800b000c19f8f6702d23dcc2af801500f600140118043132e255416a894280473d9c365802302e205cc1a487670d5e00fc10383d12345010e31c86cb04421d9c0a684770c9607840218948844318e417c822113462574349837084430be40f0836d12710786325869f25ba010c4ad40058c723d9c0b48f730abe088414b938d058a07047fe87ff0ff6417c3e487af1ea6001424085e5115e216a002c2c503821a7c1ad864b067e3d9c34186a90d4e287c7b18881000a07e477d81210bda1f9c2e9915b06ce4c8c083920f12d2101c10284b703c10a5e11080211ece05a47b9855f0d96008c3b384810d321a9c14b89a3051a252c4ce86931fee2c944288204852f21743e887ff0e8a0a5c4a4899b1fee0ef48338204852f192c31c83990d26002c24485ed128a442425e82050b4a19aa110c33f0d96265c3c380230ece12047fb873f12861adc35382050ffe219c4c8407b802a000c03d83890c7200840018f6702d23dcc2af86cb067e0ea40a6864b057a1fdc3fd82211ea611dc1b7895b00862552110c767064a0f920a6c9a3132e252c4ae869305fe0dc205bc73f123501ee19f838900f6265c4d1906f0fe6417c3e483490d4e252c4ce915b0fa60814884800a80f7008c19f83890c7200847b9855f0d96192c3b3834910ba1a64353931b0ffe1fec82f86e300f6265414b8f5707420d0203dc64b0712010c4cd83a10fa6002a00ac0031ee600541c4807b067e264a03dc99f0c7e26842af869322e22a0a00ac00313423d9c0b48f730abe267c00a8fa912b100560018021134205347a789750d3a120c7b9855f0046005419f83490d4e3fdc4c9879900f500564cf863f000626844ba869d1052209c7b381691ee6157c26a8399001616d488486b3040a1cfc54189930cb244dc25e812f0b561ff440088f30eae1c7c2d181d7117e02dc33c84d1099e11548108221002905364d086cb029a0e144cf88ab12b20b0e011876680f726844cf80438c7a2eaa001c8ff130218e4001895f130a260c0108565008625f4191897f0d4e01ec1c483930732254400585dd0ff216d412e909506b64d5c7ae407b93061a4c32691910d3e24fa021d0cf209625fc2f588248007261400b898111fe192c4c1802106a64c6c1a3896d0586211408683e50a621aa420d89512366430403d8043115e000a1a9c97d11fe260c349864b0ffe1fec3718f5720de002c1c484890726179459285eb0bda3bec41c897e868f157c4c08ffd127d0a8e813894481f3102432290d501f209c41368121088903e632290d505460a9c10780ad015e01a42cf407181f22112005c935001624d40388461126600847b88f5109aa24dc7a7892915621ffc82f86370c961b2c1a0833f052e24bc1c486f7234213cc1f7850d0b7624c42f586a70cba)))) (q (q (q (ReplayFast.packedGroup 6 0x2944cd801505520d9c8ad8fe505b208ec3e680e1040a087c21590ad04d61984168812d01660d142c28a7703a9029602481f51292000c0828205014a4bd44c14105809a01240fa8949133e4d6c06e865d0d4e18d41ad8003074e1ffc1d882ad04ce0d9415b810505b2191440890d5015a115206ec04d06b6000c1d3830d009225240fa899f26b6200437287fd0eae1ffc3d787c907620bfc418882d0d3a13dc4b485810472265431a932b13361a9c010817b116612e42f582490bea1b0429385370a7216a417480dd040a29dc09981a9068908e689e884b05350136024894903ea267c9ad87fd0d3a000c005804d12d2160411e8983099a114c11c899504e212e4010423d92d225249ad87ff0f9208f410292f513364cac19f8994847b4bc44a4404d801601244a481f5009a08140998169076a07d40268205009225244cf935b0ffa1a742668239132a433c82580b18f72266a026c049129207d41d880030cc210c42dc89828093012400181f5128e13dc010804d1ee6164c02686cb0b6e08fa024c04901620d0c4c040b183ea20140058003074e13dc05882f307be0bd410b803e816307d4001869d07622014005804909ee0e9c7eb820f040a099c1ad81790ffe1f2401087fd0c96191436480f90a6e14e411e80b10b561a4c2a9915b0dd20c4c4bf84510996100422c836507f64cd4282847e88b3191486a8493006102c60fa88050016000c42180b088ab00c409086be841f19141d382eb2266286c07c80af041e085a024c02103ea0ec434e856b0db21fec7a986cb000613dc7b98f670b2605a42db8048800707d400282650006268c4cf864b129211643f143b59ece260a191c6e107c10b6e16d877920ce1ef445985eb1336087c41c89688007000c0fa800500860e4c38a87eb1e8e0084994931b128d000e002802103ea0ed400183930d260c8a001c66f03ea001413280210d92268c4cf864b07fa4c6c3ff861308aa150400143b583ca267c1fe81f50d9219bc00282651346192c010931b0ffe0ed430944638a9e05a422ac7e312910ed60018453002e25a2191c99708aa0ed2021c0210086268a11fc23f040909c682585fd0bd609c20bdc4b902f50aa62f585ed223626520bdc56b02f61cf431a899b1096265214dc5f1040909c6154899a83eb00844ae895b12b209c42a9895100063d9c0fa86cb0c8a1a6434e869b022222044ab853125ea0dcc14d89d707e909c61388955067e2e3a138c46312a20c8c4ab865d0d4e09c2191c46312a21b2c2f680030b6e0814451893883eb256c4a686570ade1b543ff87fb0f5e1b8c456894d12b614ec36584d51ece000c19f864512aa18ec837838912b20c8c459895705b21a9c22481110bca07d2231c55312b511660b48f6724f507de20281f7074a13b21b5c36b0ff60e3c33a902b1e9510ce33b86731e9106c673c8e0303623562129c18d24a20b1a063c8dd018e094c79f440f82ca0dd414b42718a761b2c7b383490902000c434840f04e2007a1f7c6a706a61fac4d182bb109e1a9c97a82050692002c7bb895d20520bf43d692bc86a726844d1869326b2154c4278003069240a415dc9a108721b2c1a98461057601d42194353934202842f585ed08b6267435383f51ee214c42c942bb934210e4365846100ea0d4c4ce407580ea198424840758bda19244a5835b074e268c349820522c641d411181f90f8a1f2c03a8b251ea61b9c4ae822905f2099c3dd8759037a0aea050c02106b60e9c4d089a30c761a4c4b586530c9a12e43ec88e10f5207e42dd8b2501420fbc181889f0a6a4a7c29b850486a710e436584610cba3d4426a8645069249e42df835288730cec0104401860a4d521fac02d0d810ece275806301d603cc23c438388b22bb219dc84f134508861108af10aea2b7a0cbcbd9032d0c6e34186af0705072e0e5862e82c3468c116831b1e3e3c243798161050a0a1a18dc1eb063638a470b8e0f1c420a1419d8286863707246b38d6d1ae60a1419e828683d733040e48c9a83d305e4399810307f107960218020830f061c0cf880a835f2acc17f8a92811f2c540f58665011e06bc6a281bf13c106be0e481c31bd5023e0f58b150cca023c1fa419b846a066c733402d86b60f4c01640fd943203f40d7840081fb33040d48cce81eb03d49a980fd070e119423381a3861200c2016c6cb0d7a0f741b185d9005a055e1d9803e805b068c35885930ee2055c01688090ee2007c5ba41578d7a1ac41e681a30b26136c0ab92cf234a145486641a386c60f7436586b10d7a17648b4803e828f37346e7859d1b41039e57c881511d100b636584e10059035e78d85a11e39031e21c843b11b1013e5b6821b0a7a013c3d081a301ce445418680a9225a045c0a98eab1ce2373c06b8463028e1c2c39181e50a2207a2027c1a301ce2db410d853d015244b408b804f018e3d6c5b841a388e2068c0dd81c71c89068e74c81af1cc1039e5b6821b0a7a039c80782c505d6068a073cb6d043602a4239807701ce04d418d83e088e72db410d853d015244b408b873f0c22030c01286f903d20cda238c4711e3d013e10d9173015244b408b847301ce4094280802502a604d437c807f066e46ec027447381522db41f0831b216111c673381ad1d3d11be23781b103b200840f4891b0b463bbc6bc446f8042168c718438582b6) (ReplayFast.packedGroup 6 0x5a43fd8f53156643f442d89e70e5628e405182610d520bac1c4864514360a9c10392790a920c7c04686be82c3001c099c6a90691022e00380190b1229a200cc00709b6152c590808b159e195c5418f7b0ff63d4c1de816902662acc87e80070d52136c2a480191f8d04ce0998a3902d22c840458acf0cae2a0c7bd88010e3e2c3c1de899f03be074c059910908420f044dc8f1f07b23aaa099c169161e2c84541869f01162b3c099841c81173d3c003ca931642001c0b08ae9011605ec51c416195d21614352808b147244e43fd8f53077a2acc0d781611f81022e0038ae922122acc0d7899f02d6058c1de89190b861c743069182800f0ef4574858514d60bec0458b1b08521df43fe88010eae1c7c810852b043e28e40b68ab3000e267a0b6cb0f077a161409783c1133e077c48c81d502d202cc80783d70599022e5748a6b077a1614352808b147244e40bf87fb099a3d4c57e899f22b20d2c559408b8d4e2ba4535865f011605b436584810306495c44585eb162e0f8c0c487a9225e279c13582eb059e0b441e3880c831316141c5418394d60bec1de8585043e40843ab838a82f7267c0b683a102f505fe17d85850d8a04bc35291390ffa1d5c3ce886f0a56140c58b885f163505b657e8ae9133e05b425e8163133d05ee0bd816900d905ee32c85c302c7077c587416182d6267a099c1df133d04b6099812d1ae606dc78f41339d3235340e78e9e816f02dc010412d83764b02092cb350e320c5402e411d806a40f208bcb5f1bdd041e1368810818714f40cd80c3022d04161e380a881c3376c65982831bb9030e3e383890a7a089451f80930206007c0ba81771ee211847fb80ca817b2ff45ec8183168502763428f00804b0094061406187a2004c00183f107be004c0b181e701ca000c87a8341059a012407583b30e7e0f741fc800b07be1abc1ec824309022b2c8d281810d6a07c2024c0030b1e1b5c6d58341059a0382009c0130b260f4405e81050026018446290fb02c6079c07580e520760ecc1ef83dd0d5e1ae41ec848110722d645a9811107d602741858a450382012205ec10502c6079c07290f507be0f4423086af0d72120443e81f30cba4a341168417017a46e400f8272820b163c00940618026163c0b181e71656018204ec189034a0a7a030c01308c2058c0f380bf01ca03ac03083b320760fac25740618d4e098c121858f08c21204183809d0061004e0b181e701d640ec1d98061002604142bc81070d4e1974121845f10d5041e0b1903b03ce039425683b307d5041607291f306b1004e03086cd02c6079c075903b076604143478681002504161d981632076079c07280eb00c2103408290f507be0f7443586cd21f645941a083f9094646243da82d10432047408390df06f60582083c6af002504168f984d500c20414108845c820b1b34073c6af089101860b181e701ca40ec073927902f20d6420680e71576058c0f380e5207603ac1d9806107be0f4435c83d9169a2d444d481a103d501861d983d107b2138c03040f99b1a068471440e782c6079c07583b3233215e443540e1855e081206fc9131dde235206ec393170502fe17880bf106d032613c8268816322f4119880a814b024c80040a18aae001203fc56d200501d62ef82d68007000c440404d806e2822024c0491ec61a2400a868307a2039a024cf630d12144400a830506060d6c19c86b9009a0f7c5bf90f500ea03943f485c500920b3412f8a6104ee3fbc018407587be2dfc87a80e50b8e46e4024404d9ec61a0c34480e7002901260ff829f056227f42ac89fe802b012400a89a0809307d4024804d00ea0a1c13283b712922a0c31b864b0cd901d602481c1009b00840fa800311021aa482c804d0ff604947a9864b000a09941c987e51306136c00c8462809b008482c87fb1ea61c840024049800622040248021074e267c2a9898107ca14c409180f9217605fa024c20f06b60e9c02686891ec60cc48968209009101361ad83a7078607d4102826700062204010801510261ffc3d78745057a1aa406f80490bb244b43f6851100fe01f420983e10d82181416c85eb255a196c083863712d1012610280031102008400a81f50ae61aa402484db0c2e006417c932f0e4901260fa820504ce0f0c010801510261ffc3a282bd02f2012416c83df0dea02cc098404982f20f0c1028003110200540fa82bd06b60e9c35483e121ea08b402482b5045605bc043893f12fe088c26985310bad012687a86a90192484c07292ad054214cc0f38213123900560fa894b002a08141148043009a0aec2f589970666212c4ce40158006220400a899d00861aa489e8997087217b405086cb09b6006403a40158006220401089a3002a1dc4427401580860c1418186890cbe1c42001c0151346000c0fa802113420124052800b0076081433085530b722612052c015000607d415d804d132e17ac89e884b040a252c0a983331339013615d9298809300544d080211346000c0fa896b0c9a12e4024904b132e0fbc15d899d001640a44e74049934225ac4d185eb0d5a194c3ec87d71f9e1b8c3f3835106a62674005884b132d005600180491292013400a8995227a446c42580b10409005606e804d061a01244a481f5133e4d6c400871f0ffa1d5c3ff87af0f920ec417f8831105a1a74001827d0c6a)) (q (ReplayFast.packedGroup 6 0xea031c22513e614f201bc3d1006e03741ec806f1cce316401d8f1f028a070c8d980631ae501be06e806f038a073c1e88e6080df03740378d3b178a14f401d83d1025646cc424406f81ba00ec0e383d1025635bc62891b30a7a1b3a031c53d12c500de06e90f5200e018c1ec83d100de00dc4d58717093e053a037c0dd0d962f1462888c70dd500de06e803b07b2001c1e883df006e21248d987c70cfe1ab4047403781ba0f641ee8063000e03b41e8900721ea0f7c075853d09ba1c1409e8a0505562ca40838a8508ea210421b82470f22063c4639097165a00dc476871b112d018e1ec803b200e43d41ef80dd00c640ec4d58717093e056c1e88803150a01bc4f881c9037e34ea031c3d101ba00ec00380ed07be0f7403180e50f8e079c382813d0b3203344fd854d0d9e10dc4f880470c8e0cf484b892a8203011c53d40cd81ca1c1429e85cf0cfa1a1c29088c480c7037401d800701da0f7c1ee82cd019a079c0318705027a28141558b2908ea2104080824d00dd041e70c8e5d037a35a2037c3df23720f9c935806f14d1040621b82ad068e153432391ab048e05440838ce2819b0f7c16683e700760f7406e800701da0ab403b80cd01d60d1c8d581010d5a19fc4ef89fb125615343238ce3086e09040a485af140a0544083d0ad0ec6176c8b3410181ba00ec04791b311ad03b61ef806116fe142c07283d10d72023a06ecf67057e00ec2aa80dd107e296a06ec39b071a2a8206dc053155502ee1e3821a80a7036c05d803b01ba03b454e805315e903b601d82bf01b6037434a80ed05fa014c1cf933f0c760cfc58340ed955a03b43fd86e320de0cfc55240eda27629c206eca4b26c2299206dc0bb01b603b406e8a5681db02ec5108a9d15ea201453e40dd8abe225206dca210af102ee2ab803b800e07d400582fd000602ec06d8695004208041a887f300761ebc10280dd12d6194c2f5804320964bd49b840dd8d963d6c2db816901ba242a06dc119017707d400580bb071e00845b880ec8177260c00181f500160404010856701b603b42c882c507ca02ec03141018202041c08cc9a30016000c7a7864b03ea00842b986df1212204c3fd8f530ffe1ebc1db800309b61b2c17e8969097219145ba8169214e1c9482e8389040a098417592f5054e1aa44cd875306ce043c3c28994820f000c08084db03ea002c17e8695071e3d9431b81f502d2054c86141018202036e06d80028203157c0bc802103ea002c17e800302020b141c7927b0b2240a439282050b6e14c45ea85a3177104062af802103ea03b619d82fd040249ec1b640db93de0f9205cc2870d3e44843fd8f53017210943e189ae817315644e540af85960a1a056c27b074602b48b540a786120c1c20c84fe81470c1c0d140a1904203b2012c139027601dc012402f805e0eb204fc25b04a1020686e8368804f1b34013407b839a072a035c4d90801019e06d8118802f122c2cb4007802e001c1a180170aae001a025c53106b64c8200bc06709aa005c5d7809f00d601ec033808109aa05c43d980a106f20dd41d183d70d4e1a0c54180171ffe1b2c1ec85c10d5e2b9c46080ab08223e6c03b83f71ee6164c06f80a30582031c025891b0e5220f41de83b9049223ac84f40a3889a2c42050c09f063601ac033801700c21bda04fc07b0692019a035c017000e01ac56f855912e901ae003806b00f6019c26a9109000e027c1028559144d027e03d85b50d4e44243cc869900ce2b4454183bd0d8e1ff43ab87ff0f9204bc4cc87f903fe005c2ee91ad06b60c3411190750d4614ac703842f0cf2175445f8baf2022168c220407b802e001c04f807b1551027e54184e3002e001c04f8aeb1622000c1d783f2813f138c00b8007013e2b7c2c287690005027e00b800700f71564001406795e2001c2ac8980802f019c578800700ce01ec52c898107362a0c57f90590e8e005a03dc07b0117134c35485b480f7019c54f807b000e0e544c0407b80ce005c3f58f771302019c54f800707e62a0a033c6cb05862a0c033800700d72c442ac89a080cf14c435483f50bd6138c7b9855f09b6001c3db87fb043a019c2fe89991eea145c1b94067800e478c5814017800e41bc00b8af680a70edc1b5402787461dda00bc08b002e12cc10583a52311005e82580b900d6005c029845b044212cc12c8215004e022c20284f5089e019c935807b22ca16345a4407b83ca001a033c215000e11e44d581e522ca2b02029c07b002f022c05c84b32096096420286410806005c033853909e213bc34380530ef60282029c07700a5019e033809f015e4a8a050c4b3041614e4277844502ce136426b80ad07be0f64083408b8966412c12c808b002e02ec10b81f6811702e482590cf08460cfc201806b09660964202808b0142040408f810300ce02bc23c858b083603a40b240a18966082c20286db0e72029a045c06b000e022c4dc80050732002a045c33f000e022c05089d4811701ac19f8007011629642ab800a811712cc19f81f9022a001c34a8f570fe21d4418e82fb14fd01ae259820d2096096420286410116462427a84d900d6403423f80ef042d022e259820d20960964090812300d60f5200cc4d3080a462431390c0800f267c3058b0f000e15cc5904007800e00642c48acf1642195c5418f7b0d96136c0458161077a) (ReplayFast.packedGroup 6 0x454547890300ce14ec0048057036e2a6202bc057191900263cf855d00121c343d8405780ae1c4c3b9855c80cf10dc0788089036603ec647922b0196019a044c4371a3e323405a808909ee1e5406e40f1886e06dc0e48cb508d61bec38087a30f1e14a425f80cb89ee111a053c0cb119e045409880a71bea03ec0f781d701db02347c584ee814f045405340dd888e12fa065c1151a9e029e54a846f0261021e1ab81e0810323244f6407b80f6349c0dc8df480c306ac09b405d80ba0cdc03b813901ca018423a80f30b422c5202ec07702720394030847501e62c54078807926a60d0416685a1024e0342028c09500ba037402886bd01020f841e080868103025413786cd07a2467429e8fb1068d014602e80dd012a1b3404085dd014e0f4402840a78102177402e80dd012a029c1e080cb216a0cac90980791596055c84a40a780ba03740498095226a0f84051802d1fcd020602e80dd014e0c041bd930d010103761758a0e810302541f0802d06c2228404040a780ba025489a8ff7079e021e90982d480bb0254366808707a20f341bd80a702e6017402c86bb0d4200fa02ec0a7010e0dec1e880950d9a01742a280e70701017604383cd07a20f3c04a82d524a6041c02e40a7810e0f341e883cf012a029c05b82d516ee228402e40b786f61b343b3858e814f3f9c04a8087079e03b42ee4087812a07b489a8309012a468c1378fb1010e00b41ed836102ee02345654087814e021c89a8095016e457c01f40b7812a0f8417a82f3226a029c34186c1010e09bc7d88421016e3e6c19380dd03c502de347868302ce19c4290803e814f025435e83e105e60bd410b409b8af2163c0894087a26a0c2404a84210d9a44b409a85110f1a029c04d808715ce05da043d1a3217e05cc0468591010e46fc7e9849d11d202da053c3090f1a04d47ff912d234609bc7d8812d1d62029c0b9808d023208dc5b840a7861200c4053841507d2198c7e991be823342cc8968b770e0e0084005873f028e0c5478a411380e6121a02ec12500ba205c005410982124c2c8744111958e14f443141079ee62dda07bc3ab058e46cc20740ed8206116204ac3a7012903ae35c80eb0a62164c91d840d01aa274c4d488890ede06cc19040d5881a164c03980d481d714c42c980a916da144206ac593081a121a00ac015001902561d1800c806f2bec06a400d801a00dc986817900a72b9c1f2806080a31cb48ce40398392069468d400f80a204a471481c91ae5003601b800f001a05e401c803b805a0f8201cc03b006e003c0068039012a40a4162817905d6283c432843d231e0a5201cc03b001a03ac007805300b600e4175811a80a703b400680370abe001c00791b31f364684081932301ba078c02940ed81d600dc006800f00760b1417580ed14be0a6497740ed853200e2075c037001a003c319803b07c23e5c5148adb0a7a03ac0cf81a513d903ae31988e900722b6c29e8a9501ab462c6f940958c6604b499193250a7a040c18c400d801e00dc5a981790c6600ec1e780950abe151c00688e915ba46cc7cd91a10002001c06e8a2d0cca299c06a800f006e46841628ba300a5037603b8f8f070a0c6c4db400d806e05e404a8547079e003c5a9863300761d4c52f8adb0a7a037400380eb051e09544ed800c81d700dc3a9810f0c6614f456d8a5f02f21514007803b01d612740778593087e4da419640dd806e1d4c08786330a7a2b6c52f8179012a15141e7800f0076001c06e925101d7170400640dd879e003c3a68095006e18cc0bc854709220f0a006ca53138a003441786651681025600780370c6600ec04a8a5f15b614f4022c0451669025604a800f006e178401d4095879e003c01d809511d1035630a82a1114e479a04ac00f006e2d4c8d98f9b166a01f416292bb040d01160d2805c801f0f1c0228095001e00dc069803a808b0f5c04a8007001e0ea413e8389006e05e4319803b0abe15144f283c720f6037423483d300a6223408981df049e011447280d50b810116332843b151a3bbc511804506dd037631992450d5e2a3c088932281a741ec83e808f039a06ec9928b64812b00dc0bc80951f3600048d08633219a034c160851881a700dc04a91a107ae157c0819323000e003c1d48389078e014c152811b123502562368036811f207483d400f806e0ea498a829d0c6614f456d8a5f04fa00ec1e983c7027e00741878247152a27b40478d4f1a3e351c19e831705c6003c3ae408f806e297c56d86330a7a0f1c01d83a904fa0a741e9830f152a27b498a801d01a6023c00881b1012a37d2047c0d3048e07241598ded135a0b840c5874b0ebe0b8a039c35f173101be03d81bb039e347a01bc037011e01cc03783c716da14f410d4073811e01bc01b80732366037429e89b281bb157c33e86870d9623142c885310a4212a43ef407380e6036e1f2858e80e7157c037808f07520a44365807308b603dc24e85e680e700dc03783c7011e1b2c29e803b01ba001c02981310a2201cc2d088b880a700ec06d805314c61c9c589408f806e00ec0478ac0819b2c4c2b38b00811f46cc01b80dd019a00dc8d980dd011e157c0828234819b26cc058408f806e00ec176806f00760f1c01b8ac12366023c5ac853101420cda047c15d09f21e02037c03701ba00ec03791b300c602c2037c03715f2))) (q (q (ReplayFast.packedGroup 6 0x403c13a91a3004a0234049800b21ea097a012cff70612468c8078a3f006100861d591a304ea00842c8803b234a43d495a825e80430eac7fb83090d1e468c807910904ea198405f883709521294448804100620fb401083e1261a2dfc5738fe68043198404f8363069e010a00dca65077a290200cd07d0005003e016800f0756014c00d80191ffe026a00dc0190756003c01680530126006c012858f000605dc081907c8037003c1d5802d00a601441fb827500f20bc40718dab04bd006600183ab001e00b402991090072009c7f38021072e00dc02c83d70036006202ccff7029a04b200cd109001e00b401283ab00a600dc1eb907d225a468408180190a3a03040bb4037a21200e40138021072e00b41d5800f00a63f9c6d585910cc2015c7fb8309003e45344488037225a016a02bc6610d520f5c29888371122029425482f680a709d4366802b201e0e1c00185910b1e0f5c341868f106e14f4254851b158100b61d5802d01e9012650983bd162612e4569402d805a0eac7b984c9004e000c007910902e60124341837701460f84617806100b614e41c290310a35012636687671fee0f5c36683ab1ee613242e091090006001c073802d004e00840078fff0b2602ac33080bf106e01041fb8eef095246ac06f8407018e017c02483bd110621fc7dc404987062c4c0ef8116808700c49478230801f003c1ec9109201e00f69868052807329bc1de8a42804b2bcc0664021850e0ef44f5400f875609d408483df2212000c01383d91fee403c184930d081605dc04988370b2210d400781eb007203e200cc3ab0031006e1d58f0116ee006602b88370b2201ca00ac0030a7a1e042e4400b800601548968236800b017451e83b9152d000e00380050016000c18086cd0742016401f800b000600143fc83010d9a0e8402c85dd06b60f7c1e890f50f8e206c8689327044e012413d845500ca4332005c00501160052002c00d000a09f41d1801900d5001601282050016001400d8a010fd63d1c01e9333004100f601282050016001400d8a010fe61ebc48587790bd61d0c4584025808600341e0864b04ea002c002801b14021fac7a387f30f5e1e4c82f83fd004a2ac419a893d004215cc01e893b0972194c45985eb05b221b42478858807b44fc43d85eb015d0096005800514021fac7a380210ae64164151401b9346008400d90591291006e4d180250042192c362890910620ff4002800b0ffe1ff482f87af0ea200f44ca869703f644bc22b87d30bee17ac4cd913f129225a417d869f045e22cc00d831d05be0d3407f403d8ffe1ebc01e800d00420ff403385eb260a130c4b44067801a00f41e0802500ce468c2ff82572511019e1e985fe807b268c102803d0ffe1d143d78066807b3fe44a44025934600844848005001625dc98d87ff0e821ebc0128205007a05643bc899503f217ac9444025801a268c01089770c960f04038800d07821b341ec83d707fe163c0128dab005619841bb889100d205dc31480e71045009601089690972268c4bb931b0ffe1e4c4c1858b08a6050424681690166086a002c00d07120014012828d0c9601bc4bb802126361ffc3a287af00ce0f04038c94900e20ef4882807e80e3403c0b48949078225dc7ff858f077a170c01681d9064611ba033c02112120ff41028067109a2522033c2db12910096006800507120092002c00d00ce08140138389001a019c102900f02d201c4005828d000a192c36283fd004224244b489490ade12e434f8ffd06fe1fec13f87ab0266260c22984330a85019e03880210712002c00c828d0ae644dc1df87ff0e8a001403389088033003435486cd00f6425400c87670a6202b4041407b80a201b2038c10d001900161cc800480df002c1cc838900d70034002802580a20094036858e80cf45044b4400f801e3dcc8a6406180b63e6c112405d877e0ef44ff4009810e078c004808080ab015c089404f9d5e0654173402b809e00ac89684ef21e6461a012c025009e00ac89690f3000500ae027805d0a2100960158055017601c4027802525aa09d43ba405580aa00ac02790fb007d0156027805d0a220dc2015c04f00560f641e8818480574664027805d02aa015487a9007001a018426e83df225a04e409a802b021646541188067059a0abc102811b172d019e1e583c50fd9018689685790a2243ca02ec6cd0d0e0034030805d169e2db403086cd233203a41e78067208e45cc0628861055a0b245a180bd010a30fc5ec8c2703ea1bac11d927b02de1d244af86571155019e03086cd2332126c0338bfd17b21fbc0ef801480cf1a1c33e919920c215e2030c62b0c421b3402791990a3e1fbc5ec8bd10af2218427b8483096212ac2878bd500aa033c5dc405da0762e0409184ee809f019c02e804f001a0f441ee806101ca1f1c5bf82b880bb013c006806b01520f3c03d83c702ca14f40fe80a900de191430d8615012e017203dc165009e466433e8687020a01ec28f86010a4a000c2bc81df17f901ee027919900421fbc0cb8b91036a2ee2037c1650a7a03f40cd80c300dd017623d88350895013e42286cd00ce403c02783cf00ba05940fe819b0a7a030c07e82d500df0a14002405d80ce403c1e8804f809e018402e861080cf0f1c1ec80a880af01bc03d4009822a149c0a58131014e03b41ae806f0226) (ReplayFast.packedGroup 5 0x1b2c26a88e915ce13cc04683fb003e039a008c019149a2be400285dd016e003436688e90a7a004200cc00902f2036c015401181ee2ddc022400f848a0d74319853d2646040c546400987a20016005800502e205cc00490f50d9a01441ec91a300621384007830121a21fe42e0861d005d003e004800b007a0016004800307ba43d41ef800b000a36ac02883d9081607a49868215050206044dd855713690026007837d0016004404a80088023000c00286cd07c200ec1448f9702ee023418840098006002c00280091f9a44b403b83f720f50026005837706f2000c007837d000a1b34008801904a6002429886af0692026a00cc055234200a43b381e30136164c16090cc8023002c1bb83790006003c1be80050d9a024c29e80191f3600a403b813d1f16077c85a92410b8200446fa8cd91d0a0ab48d58ead008e00cc06c857b05250066366853d00060014163400f87ae002c0028051000630bc145400ba64e001436680030056034407a85910b1e1aa4005818d225a14245ae80a080171aa433f83e4800b002c00281270ab2000a005d1090756003c1ef82eb07ae3fdc807800b0006469461780610146016c0af84088017002c00c800f07ae3fdc34786830756468c1ed82f105de09d42c785910a664c842908661095201d2005c3ab001e0f5c8078ff707be002c51f80a280170234049800a8033003c1eb912d05d60f7c02d8002801f00841ec80210032003c2c985910d9a1d9c1bb8f66801f008400c83ab106e129406080430b1e001c00d800f01e9006e26486cd247200562e08014801f006401083ab0086163c264800322120ddc13a8039012a198402091ab00361b3441b84a5013a013424f89130952003c7cd91a11f2e04f4757800711be170438181010ab2045c012401b8042000c8848019012a003c13a83ab03be06b400d8695004a009c8968007101e1fac7a3802d1e02276416e80370072010e2c48dab00ae014a01ccfff228d00de8968513065211a40ef81db03ba164c27b86a90a2e00dc01c8427086e10b40ae804f1ba500e629687a50f1604743148c9c806f22744688f5910ed00b641b85910266164a013c02100320eac3668027106e04c42c983770ecd009e0108095221200641d586cd000e009c8d580410cc216442c980eb0d521d9c59383f4804f3c0400181df004a06cc0d686cd01c20ddc0498eef033a32e465f8f8b0cca170466140198042442400c4025850e0ef44ee40198056000c04a83ab003244b47ff8fcd00ee0fdc04780a51f8a421a00cc3ab00aa3c041d580550126000c00c8f9b020601dc0bb918f210d006600c81bb039a2d92010c0210756)) (q (ReplayFast.packedGroup 4 0x352008c011001a002404a83d7065e0e241ec83c7064e15640e8891b24a2008c05c89ea8027003400483250d52185c0bc401180122b348d084e709d60e84357848b09021864315817d08fd0026008800900260034186835b225a00641c2803f09ce1abc35c84eb003618cc0818a5f2646080c5128175052e299c29b80850b26120c00f83e115ba235400b83c30492032415680211512067c0d38cd48043050c3a783550c124e3c3ad401f879e0b9408d828a8037489c01540198032002400d802b044a03bc7c78372803700640088013001a18cc93c80010a62012c1b9809121810066008912d0012004c006835b00320f841e182ad0036040c52f8179264649e45a98001052e2c7426d85890d720cb4221841f0bbe092a00dc3e1137a27cc29e81110162061c00d81930286376200dc00d061a02c44428ac70dde236c123874f06aa09f41c8839d0ec20f24449888f13610066008912d0012004c1e7800f225a006403181308033297c0bc8f4f05160e7c2ac804880271b340098767002600141bd802b00da04342c840138022004c004825d007d004e18d800987a20f74008815b07be43d430187c720760024896847909461ed440882d3064e046c1dd8b5309d608b406b81c1116e069c2d08d068023004457380190a62004a00ccaf90022) (q (ReplayFast.packedGroup 3 0xac1e38005026244b4194851309dd00160008009078e002c006830d066e077c1e9809507ae0f640158f011582221c431912d065e091c0c8804d008e050c1aa8761000a003c48989b0800b127c534400180120f1c0028b5300120f5c00083d900222b6c7e69325210201f404c825f023641ea008c00907b2001404a80010022015478080d28023000400483d9000a00341ad813f061a05e4319809507ae15140088081061e007454780350332091c327925112ca0d54073835d0dde1d8c0a88086802305e42a286332646024c087801480030024000837500090006081800907ae004c8d6801107b20f1c9918001119a) (ReplayFast.packedGroup 0 0x6001c00483d90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30295 : (runProg 6 (evenMask 217) (s30295,get4 s30295 0) p30295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h91 h96 h102 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s30295 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R (R Z5221 u91 91) u127 127),Z888,Z888⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6350,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u124 Z2706 124),Z7200,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4362 u91 91) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,(R (R Z5488 u91 91) u112 112),Z1087,Z1087⟩,⟨(R (R u102 Z1976 102) u110 110),Z6678,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2937 121),Z7423,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4761 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5837 u126 126) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6848,Z2212,Z2212⟩,⟨Z3380,Z7650,Z3380,Z3380⟩⟩,⟨⟨Z653,(R (R Z4879 u78 78) u120 120),Z653,Z653⟩,⟨Z1496,Z6138,Z1496,Z1496⟩,⟨Z2418,Z7024,Z2418,Z2418⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4028 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5290 u126 126),Z928,Z928⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7245,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z242,(R Z4548 u126 126),Z242,Z242⟩,⟨Z1123,(R Z5564 u126 126),Z1123,Z1123⟩,⟨Z2013,Z6734,Z2013,Z2013⟩,⟨(R u57 Z3013 57),Z7451,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4783 u78 78) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1317,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1317,Z1317⟩,⟨Z2239,Z6905,Z2239,Z2239⟩,⟨Z3467,Z7754,Z3467,Z3467⟩⟩,⟨⟨Z669,(R (R (R Z4900 u78 78) u120 120) u127 127),Z669,Z669⟩,⟨(R u96 Z1527 96),Z6196,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2465 46),Z7073,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4182 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5320 u91 91) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6486,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7295,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z323,(R Z4650 u112 112),Z323,Z323⟩,⟨Z1161,(R Z5725 u112 112),Z1161,Z1161⟩,⟨(R Z2053 u38 38),Z6761,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7501,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,Z6018,Z1358,Z1358⟩,⟨(R u46 Z2304 46),Z6927,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3531⟩,⟨⟨(R u15 Z718 15),(R (R Z5095 u91 91) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1581 96),Z6250,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2599,Z7128,Z2599,Z2599⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4282,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R Z5398 u112 112),Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z6590,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),Z7353,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4704 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R (R Z5800 u112 112) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7579,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4852 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6074,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2402,Z6972,Z2402,Z2402⟩,Z3585⟩,⟨⟨(R u15 Z765 15),(R Z5181 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1653 96),Z6300,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2659,Z7178,Z2659,Z2659⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3958 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,(R Z5234 u127 127),Z895,Z895⟩,⟨Z1782,Z6366,Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z7217,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4396 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R Z5494 u91 91),Z1098,Z1098⟩,⟨Z1995,Z6704,Z1995,Z1995⟩,⟨(R u121 Z2941 121),Z7429,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4766 u78 78) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5843 u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6853,Z2221,Z2221⟩,⟨Z3412,Z7657,Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R Z4884 u78 78) u112 112),Z657,Z657⟩,⟨Z1500,Z6158,Z1500,Z1500⟩,⟨Z2438,Z7043,Z2438,Z2438⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4035 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R Z5296 u112 112) u126 126),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6442,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7254,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z253 u38 38),Z4600,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1127,(R (R Z5568 u112 112) u120 120),Z1127,Z1127⟩,⟨Z2021,Z6739,Z2021,Z2021⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7456,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4790 u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1325,Z5966,Z1325,Z1325⟩,⟨(R Z2264 u42 42),Z6910,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3475,Z7773,Z3475,Z3475⟩⟩,⟨⟨(R u15 Z706 15),Z5065,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6206,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R Z2479 u64 64),Z7080,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4228 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z5332,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6510,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7301,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4660 u112 112) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1172,(R (R Z5734 u112 112) u120 120),Z1172,Z1172⟩,⟨(R (R Z2081 u112 112) u120 120),Z6768,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7510,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1367,Z6034,Z1367,Z1367⟩,⟨(R Z2342 u110 110),Z6934,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3546⟩,⟨⟨(R u15 Z722 15),(R Z5111 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1637 96),Z6260,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2608 u122 122),Z7135,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4296,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z5411 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1951 102),Z6606,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2881 u64 64),Z7360,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4716 u120 120) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1209,(R (R Z5812 u120 120) u126 126),Z1209,Z1209⟩,⟨(R u106 Z2171 106),Z6799,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4857 u78 78) u126 126),Z599,Z599⟩,⟨Z1453,Z6090,Z1453,Z1453⟩,⟨Z2406,Z6982,Z2406,Z2406⟩,Z3591⟩,⟨⟨Z811,(R (R Z5189 u120 120) u127 127),Z811,Z811⟩,⟨(R u65 Z1698 65),Z6310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7185,Z2665,Z2665⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z5262,Z903,Z903⟩,⟨Z1790,Z6382,Z1790,Z1790⟩,⟨(R u53 Z2735 53),Z7227,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4414 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R (R Z5502 u91 91) u127 127),Z1110,Z1110⟩,⟨Z2004,Z6717,Z2004,Z2004⟩,⟨(R (R u121 Z2945 121) u122 122),Z7438,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1296,Z1296⟩,⟨Z2225,Z6869,Z2225,Z2225⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨(R u46 Z661 46),(R Z4889 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1508,Z6172,Z1508,Z1508⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7057,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4043 u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z5302 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),Z6458,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z7260,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4622 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,(R Z5579 u126 126),Z1135,Z1135⟩,⟨Z2027,Z6746,Z2027,Z2027⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7469,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z517,(R Z4794 u78 78),Z517,Z517⟩,⟨(R Z1336 u122 122),Z5982,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6915,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3493,Z7788,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z710 15),(R Z5072 u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z6221,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7096,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4245 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5339 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6536,Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z7311,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4671 u112 112) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R (R Z5749 u120 120) u127 127),Z1178,Z1178⟩,⟨(R u57 Z2099 57),Z6779,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u46 Z3178 46),Z7522,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4818 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1418 u60 60),Z6042,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2347,Z6940,Z2347,Z2347⟩,Z3566⟩,⟨⟨(R u15 Z728 15),(R Z5165 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6272,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2623,Z7149,Z2623,Z2623⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4334 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R (R Z5424 u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1963 102),Z6630,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2918 57),Z7367,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4732 u126 126) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),(R (R Z5819 u112 112) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6823,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3355,Z7634,Z3355,Z3355⟩⟩,⟨⟨Z644,(R Z4870 u78 78),Z644,Z644⟩,⟨Z1472,Z6106,Z1472,Z1472⟩,⟨(R u15 Z2410 15),Z6995,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3603⟩,⟨⟨(R u65 Z845 65),Z5197,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,Z6318,Z1715,Z1715⟩,⟨Z2670,Z7191,Z2670,Z2670⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4021 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,Z5277,Z914,Z914⟩,⟨Z1805,Z6410,Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z7238,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4520,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,(R Z5540 u126 126),Z1117,Z1117⟩,⟨Z2009,Z6725,Z2009,Z2009⟩,⟨Z2999,Z7444,Z2999,Z2999⟩⟩,⟨⟨(R Z462 u42 42),(R Z4778 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1305,(R (R Z5862 u126 126) u127 127),Z1305,Z1305⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,⟨Z3427,Z7709,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4894 u78 78) u120 120),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1518,Z6182,Z1518,Z1518⟩,⟨(R u46 Z2458 46),Z7065,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4164 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5308 u120 120) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),Z7273,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4642 u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1153,Z5717,Z1153,Z1153⟩,⟨Z2038,Z6752,Z2038,Z2038⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7477,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4799 u78 78) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1340 u122 122),Z5998,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6921,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3501,Z7821,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z714 15),(R Z5084 u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),Z6236,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2576,Z7115,Z2576,Z2576⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4251 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R Z5393 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6560,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2821 53),Z7334,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4678 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R Z5794 u126 126),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6784,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3234 u64 64),Z7568,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4822 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),Z6054,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2364 46),Z6950,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3579⟩,⟨⟨Z758,(R Z5172 u112 112),Z758,Z758⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6284,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2645,Z7173,Z2645,Z2645⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4344 u91 91) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R Z5474 u91 91) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6654,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2928 57),Z7402,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R Z4754 u78 78),Z387,Z387⟩,⟨Z1235,(R Z5826 u126 126),Z1235,Z1235⟩,⟨Z2194,Z6842,Z2194,Z2194⟩,⟨Z3373,Z7645,Z3373,Z3373⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4875 u78 78) u127 127),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1481,Z6122,Z1481,Z1481⟩,⟨(R u15 Z2414 15),Z7004,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3633⟩,⟨⟨Z864,(R Z5207 u127 127),Z864,Z864⟩,⟨(R (R Z1738 u38 38) u42 42),Z6330,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2690 u60 60),Z7195,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z890,(R Z5228 u112 112),Z890,Z890⟩,⟨(R u102 Z1750 102),Z6354,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2707 124),Z7206,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4363 u91 91) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1088,Z1088⟩,⟨Z1977,Z6680,Z1977,Z1977⟩,⟨(R u121 Z2938 121),Z7424,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4762 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5839 u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z6849,Z2215,Z2215⟩,⟨Z3382,Z7653,Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4881 u78 78) u126 126),Z654,Z654⟩,⟨Z1497,Z6142,Z1497,Z1497⟩,⟨(R u15 Z2419 15),Z7038,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4031 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z5292 u112 112),Z935,Z935⟩,⟨Z1816,Z6430,Z1816,Z1816⟩,⟨(R u117 Z2744 117),Z7246,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z249,Z4590,Z249,Z249⟩,⟨Z1124,(R Z5565 u127 127),Z1124,Z1124⟩,⟨Z2014,Z6736,Z2014,Z2014⟩,⟨(R u57 Z3014 57),Z7453,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4784 u78 78) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1319,Z5954,Z1319,Z1319⟩,⟨Z2240,Z6906,Z2240,Z2240⟩,⟨Z3470,Z7756,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u96 Z1528 96),Z6198,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2467 46),Z7076,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3727⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨(R u4 Z984 4),(R (R Z5325 u91 91) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6494,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),Z7296,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4652 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1163,(R Z5728 u120 120),Z1163,Z1163⟩,⟨(R Z2056 u38 38),Z6762,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7502,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4807 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,Z6020,Z1363,Z1363⟩,⟨Z2321,Z6929,Z2321,Z2321⟩,Z3534⟩,⟨⟨(R u15 Z719 15),(R (R Z5100 u91 91) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6254,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2602,Z7131,Z2602,Z2602⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4286 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R Z5401 u112 112) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z6592,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2857 u120 120) u127 127),Z7356,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4706 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1206 u32 32),(R (R Z5801 u112 112) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z6796,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,Z7582,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),(R Z4853 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6078,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2403,Z6973,Z2403,Z2403⟩,Z3586⟩,⟨⟨(R u15 Z767 15),(R Z5182 u127 127),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1659,Z6302,Z1659,Z1659⟩,⟨Z2660,Z7179,Z2660,Z2660⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5259,Z897,Z897⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z7218,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4398,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,(R (R Z5497 u91 91) u126 126),Z1104,Z1104⟩,⟨Z1998,Z6713,Z1998,Z1998⟩,⟨(R u121 Z2942 121),Z7431,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4767 u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R (R Z5845 u112 112) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2222,Z6860,Z2222,Z2222⟩,⟨Z3413,Z7664,Z3413,Z3413⟩⟩,⟨⟨Z658,(R (R (R Z4885 u78 78) u112 112) u120 120),Z658,Z658⟩,⟨Z1505,Z6160,Z1505,Z1505⟩,⟨(R (R Z2448 u112 112) u127 127),Z7044,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R (R Z5297 u112 112) u127 127),Z956,Z956⟩,⟨(R u4 Z1825 4),Z6450,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z7257,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4606 u120 120),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1128,(R (R Z5570 u112 112) u126 126),Z1128,Z1128⟩,⟨Z2024,Z6742,Z2024,Z2024⟩,⟨(R u121 Z3039 121),Z7458,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4791 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1326,Z5970,Z1326,Z1326⟩,⟨(R (R Z2266 u42 42) u60 60),Z6911,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3488,Z7779,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z707 15),(R Z5066 u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7085,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4236,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z5333 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6514,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7302,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4666 u112 112) u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1175,(R (R Z5736 u112 112) u126 126),Z1175,Z1175⟩,⟨Z2083,Z6769,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7512,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6935,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3547⟩,⟨⟨(R u15 Z723 15),(R Z5113 u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1638 96),Z6262,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2610 u122 122),Z7139,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4298 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R Z5413 u120 120) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1954 102),Z6610,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2883 u64 64),Z7363,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4717 u120 120) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),(R (R Z5813 u120 120) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2177 106),Z6803,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4858 u78 78) u127 127),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1469,Z6092,Z1469,Z1469⟩,⟨Z2407,Z6983,Z2407,Z2407⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R (R Z5192 u126 126) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7186,Z2666,Z2666⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4008 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,Z5263,Z908,Z908⟩,⟨Z1796,Z6394,Z1796,Z1796⟩,⟨(R u53 Z2736 53),Z7228,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4415 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1113,Z1113⟩,⟨Z2005,Z6719,Z2005,Z2005⟩,⟨(R u57 Z2951 57),Z7439,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R Z4773 u78 78),Z436,Z436⟩,⟨Z1299,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1299,Z1299⟩,⟨Z2228,Z6875,Z2228,Z2228⟩,⟨Z3420,Z7699,Z3420,Z3420⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4890 u78 78) u120 120),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7058,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4044 u78 78) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R Z5303 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),Z6460,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z7262,Z2753,Z2753⟩⟩,⟨⟨Z281,(R Z4624 u112 112),Z281,Z281⟩,⟨Z1137,(R (R Z5582 u120 120) u126 126),Z1137,Z1137⟩,⟨Z2028,Z6748,Z2028,Z2028⟩,⟨(R u124 Z3086 124),Z7471,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z523,(R (R Z4795 u78 78) u120 120),Z523,Z523⟩,⟨(R Z1337 u122 122),Z5986,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u124 Z2276 124),Z6917,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3495,Z7789,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z711 15),Z5074,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z6222,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7098,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4246 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z5368,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6542,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7320,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4672 u112 112) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R Z5752 u126 126) u127 127),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6781,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3180 u64 64),Z7533,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4819 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6044,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2351 46),Z6941,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3568⟩,⟨⟨(R u15 Z729 15),Z5167,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6274,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2634,Z7152,Z2634,Z2634⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4338 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R (R Z5429 u91 91) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1966 102),Z6634,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2921 57),Z7368,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4751 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R (R Z5821 u112 112) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6829,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3357,Z7641,Z3357,Z3357⟩⟩,⟨⟨Z645,(R Z4871 u78 78),Z645,Z645⟩,⟨Z1473,Z6110,Z1473,Z1473⟩,⟨(R u15 Z2411 15),Z6998,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z5200,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6322,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2672,Z7192,Z2672,Z2672⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4023 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R Z5283 u126 126),Z915,Z915⟩,⟨Z1808,Z6414,Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z7239,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4524,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,(R Z5552 u112 112),Z1118,Z1118⟩,⟨Z2010,Z6728,Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z7447,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4779 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1310,(R (R Z5864 u120 120) u126 126),Z1310,Z1310⟩,⟨Z2236,Z6898,Z2236,Z2236⟩,⟨Z3430,Z7735,Z3430,Z3430⟩⟩,⟨⟨Z666,(R (R Z4896 u78 78) u126 126),Z666,Z666⟩,⟨Z1519,Z6186,Z1519,Z1519⟩,⟨Z2459,Z7070,Z2459,Z2459⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4166,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5309 u120 120) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6476,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),Z7275,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,(R Z4644 u126 126),Z304,Z304⟩,⟨Z1155,(R Z5718 u112 112),Z1155,Z1155⟩,⟨Z2047,Z6754,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7480,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4802 u78 78) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1346,Z6002,Z1346,Z1346⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,⟨Z3503,Z7825,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z715 15),(R Z5086 u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,Z6238,Z1571,Z1571⟩,⟨Z2581,Z7118,Z2581,Z2581⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4252 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5395 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6562,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2822 53),Z7340,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4686 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z5795 u127 127),Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z6787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3235 u64 64),Z7575,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4824 u78 78) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6058,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u46 (R (R Z2369 u38 38) u42 42) 46),Z6956,(R u46 (R (R Z2369 u38 38) u42 42) 46),(R u46 (R (R Z2369 u38 38) u42 42) 46)⟩,Z3581⟩,⟨⟨(R u15 Z759 15),(R (R Z5176 u112 112) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6286,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2647,Z7174,Z2647,Z2647⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4346 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z5476 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1973 102),Z6662,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2929 57),Z7411,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4757 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5831 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6843,Z2196,Z2196⟩,⟨Z3375,Z7646,Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4876 u78 78) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2415,Z7006,Z2415,Z2415⟩,Z3635⟩,⟨⟨Z882,(R Z5208 u91 91),Z882,Z882⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6338,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2691 u60 60),Z7196,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z891,Z5229,Z891,Z891⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6358,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2715 u120 120),Z7212,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z175,(R (R Z4364 u91 91) u126 126),Z175,Z175⟩,⟨Z1090,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1090,Z1090⟩,⟨Z1984,Z6682,Z1984,Z1984⟩,⟨(R u121 Z2939 121),Z7425,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4763 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5841 u112 112) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6850,Z2217,Z2217⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨Z655,(R (R Z4882 u78 78) u127 127),Z655,Z655⟩,⟨Z1498,Z6146,Z1498,Z1498⟩,⟨(R u15 Z2420 15),Z7040,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z5293 u112 112),Z938,Z938⟩,⟨Z1817,Z6432,Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z7248,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4594 u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1125,(R Z5566 u112 112),Z1125,Z1125⟩,⟨Z2018,Z6737,Z2018,Z2018⟩,⟨(R u57 Z3015 57),Z7454,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4785 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,Z5958,Z1320,Z1320⟩,⟨Z2241,Z6907,Z2241,Z2241⟩,⟨Z3471,Z7760,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z671 46),(R Z5058 u91 91),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1531,Z6200,Z1531,Z1531⟩,⟨(R u46 Z2469 46),Z7077,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5326 u91 91) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6498,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7297,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4654 u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1165,(R Z5730 u126 126),Z1165,Z1165⟩,⟨(R u102 Z2057 102),Z6764,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7503,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4808 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1364,Z6022,Z1364,Z1364⟩,⟨Z2334,Z6930,Z2334,Z2334⟩,Z3540⟩,⟨⟨(R u15 Z720 15),(R (R Z5101 u91 91) u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1635 96),Z6256,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2605,Z7132,Z2605,Z2605⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4290,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z5402 u112 112) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6594,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7357,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R Z4708 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z5802,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2164 106),Z6797,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R Z4854 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,Z3587⟩,⟨⟨(R Z784 u32 32),(R Z5186 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),Z6304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z7182,Z2661,Z2661⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3984 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5260,Z899,Z899⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z7221,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4406 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z5498 u91 91) u127 127),Z1105,Z1105⟩,⟨Z2001,Z6714,Z2001,Z2001⟩,⟨(R u121 Z2943 121),Z7434,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4768 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z5846 u112 112) u127 127),Z1288,Z1288⟩,⟨Z2223,Z6863,Z2223,Z2223⟩,⟨Z3415,Z7673,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1506,Z6162,Z1506,Z1506⟩,⟨(R (R Z2449 u79 79) u112 112),Z7050,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4041 u78 78) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),Z5298,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z6454,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7258,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4614 u126 126),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1129,(R (R Z5571 u112 112) u127 127),Z1129,Z1129⟩,⟨Z2025,Z6743,Z2025,Z2025⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7459,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z503,(R (R Z4792 u78 78) u112 112),Z503,Z503⟩,⟨Z1328,Z5974,Z1328,Z1328⟩,⟨(R Z2267 u60 60),Z6912,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z708 15),(R Z5069 u120 120),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1564,Z6212,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7086,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z5336 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z6526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7304,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z334,(R (R Z4668 u112 112) u126 126),Z334,Z334⟩,⟨Z1176,(R (R Z5737 u112 112) u127 127),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7513,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4815 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1397,Z6038,Z1397,Z1397⟩,⟨(R Z2345 u110 110),Z6936,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3548⟩,⟨⟨(R u15 Z724 15),(R Z5114 u127 127),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6266,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2611 u122 122),Z7140,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4309 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1957 102),Z6618,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2914 57),Z7364,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4729 u126 126) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R (R Z5816 u126 126) u127 127),Z1211,Z1211⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6819,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z603 15),(R Z4868 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1470,Z6094,Z1470,Z1470⟩,⟨(R u15 Z2408 15),Z6989,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3595⟩,⟨⟨(R u65 Z840 65),(R Z5193 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z6314,Z1706,Z1706⟩,⟨Z2667,Z7188,Z2667,Z2667⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4016 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R Z5264 u120 120),Z911,Z911⟩,⟨Z1802,Z6402,Z1802,Z1802⟩,⟨(R u117 Z2737 117),Z7229,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4416 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1114,Z1114⟩,⟨Z2007,Z6721,Z2007,Z2007⟩,⟨(R u57 Z2953 57),Z7441,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,(R Z4776 u78 78),Z440,Z440⟩,⟨Z1300,(R Z5856 u127 127),Z1300,Z1300⟩,⟨Z2230,Z6884,Z2230,Z2230⟩,⟨Z3422,Z7702,Z3422,Z3422⟩⟩,⟨⟨Z663,(R (R Z4892 u78 78) u126 126),Z663,Z663⟩,⟨Z1510,Z6176,Z1510,Z1510⟩,⟨(R u46 Z2455 46),Z7059,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4048 u78 78) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R Z5305 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),Z6462,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z7263,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4626,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1146,(R (R Z5583 u120 120) u127 127),Z1146,Z1146⟩,⟨Z2029,Z6749,Z2029,Z2029⟩,⟨(R u124 Z3087 124),Z7474,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4797 u78 78) u126 126),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1338 u122 122),Z5990,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2278 124),Z6919,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3498,Z7794,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z712 15),Z5080,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,Z6226,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7108,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4249 u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R Z5371 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1893 u38 38),Z6546,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2819 53),Z7323,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4674,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z5789 u112 112),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6782,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3232 u64 64),Z7534,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4820 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6046,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2352 46),Z6943,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3570⟩,⟨⟨(R u15 Z730 15),(R Z5168 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1646 96),Z6276,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2635,Z7160,Z2635,Z2635⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4342 u91 91) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R Z5430 u91 91) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1969 102),Z6642,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2922 57),Z7399,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4752 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),(R (R Z5822 u112 112) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6830,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4872 u78 78) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨Z2412,Z7001,Z2412,Z2412⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R Z5201 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),Z6326,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z7193,Z2678,Z2678⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4024 u78 78) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,(R Z5285 u112 112),Z916,Z916⟩,⟨Z1813,Z6418,Z1813,Z1813⟩,⟨(R u117 Z2741 117),Z7242,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,(R Z4527 u112 112),Z225,Z225⟩,⟨Z1119,(R Z5559 u112 112),Z1119,Z1119⟩,⟨Z2011,Z6732,Z2011,Z2011⟩,⟨(R u57 Z3011 57),Z7448,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4780 u78 78) u120 120),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1313,(R (R Z5865 u120 120) u127 127),Z1313,Z1313⟩,⟨Z2237,Z6901,Z2237,Z2237⟩,⟨Z3462,Z7736,Z3462,Z3462⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4897 u78 78) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1520,Z6190,Z1520,Z1520⟩,⟨Z2461,Z7071,Z2461,Z2461⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5312 u126 126) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6482,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),Z7280,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,(R Z4646 u127 127),Z310,Z310⟩,⟨Z1158,(R Z5721 u120 120),Z1158,Z1158⟩,⟨Z2050,Z6755,Z2050,Z2050⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7481,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z546,(R (R Z4804 u78 78) u91 91),Z546,Z546⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨(R u46 Z2299 46),Z6923,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3505,Z7834,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z716 15),(R Z5087 u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),Z6242,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2582,Z7119,Z2582,Z2582⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4256 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z5396 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6578,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2844 117),Z7343,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4688 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1195,(R Z5796 u112 112),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3237,Z7576,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4825 u78 78) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1435 124),Z6062,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6961,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3582⟩,⟨⟨(R u15 Z760 15),(R (R Z5177 u112 112) u127 127),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6294,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2648,Z7176,Z2648,Z2648⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4354 u91 91) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,(R (R Z5481 u91 91) u112 112),Z1076,Z1076⟩,⟨(R (R u102 Z1974 102) u110 110),Z6664,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2935 121),Z7414,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4759 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5833 u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6845,Z2198,Z2198⟩,⟨Z3376,Z7647,Z3376,Z3376⟩⟩,⟨⟨(R Z650 u78 78),(R Z4877 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,Z6130,Z1487,Z1487⟩,⟨(R u15 Z2416 15),Z7007,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3637⟩,⟨⟨Z885,(R (R Z5215 u91 91) u112 112),Z885,Z885⟩,⟨(R u102 Z1744 102),Z6340,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2694 124),Z7197,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,(R Z5233 u126 126),Z892,Z892⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z7216,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4368 u91 91) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1093,Z1093⟩,⟨Z1986,Z6702,Z1986,Z1986⟩,⟨(R u121 Z2940 121),Z7428,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5842 u112 112) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6851,Z2220,Z2220⟩,⟨Z3385,Z7655,Z3385,Z3385⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4883 u78 78) u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1499,Z6150,Z1499,Z1499⟩,⟨(R u15 Z2421 15),Z7042,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4033 u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5294 u112 112) u120 120),Z940,Z940⟩,⟨Z1818,Z6440,Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z7251,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z251 u38 38),(R Z4596 u112 112),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1126,(R Z5567 u112 112),Z1126,Z1126⟩,⟨Z2020,Z6738,Z2020,Z2020⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7455,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z493,(R Z4788 u78 78),Z493,Z493⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨Z2242,Z6908,Z2242,Z2242⟩,⟨Z3472,Z7766,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z672 46),Z5059,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u96 Z1537 96),Z6202,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2472,Z7079,Z2472,Z2472⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z5329,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z7298,Z2806,Z2806⟩⟩,⟨⟨Z330,(R Z4656 u112 112),Z330,Z330⟩,⟨Z1169,(R Z5731 u127 127),Z1169,Z1169⟩,⟨(R u102 Z2060 102),Z6767,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7509,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1366,Z6030,Z1366,Z1366⟩,⟨Z2336,Z6932,Z2336,Z2336⟩,Z3543⟩,⟨⟨(R u15 Z721 15),(R Z5108 u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6258,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2607 u122 122),Z7134,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4292,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z5407 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),Z7359,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4714 u120 120) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),(R Z5809 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2166 106),Z6798,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3339,Z7588,Z3339,Z3339⟩⟩,⟨⟨Z595,(R (R Z4855 u78 78) u120 120),Z595,Z595⟩,⟨Z1450,Z6082,Z1450,Z1450⟩,⟨(R u15 Z2405 15),Z6979,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3589⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5188 u120 120) u126 126),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z7183,Z2663,Z2663⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,(R Z5261 u112 112),Z901,Z901⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z7224,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4413 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z5501 u91 91) u126 126),Z1108,Z1108⟩,⟨Z2002,Z6716,Z2002,Z2002⟩,⟨(R u121 Z2944 121),Z7435,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4769 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1293,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1293,Z1293⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,⟨Z3417,Z7679,Z3417,Z3417⟩⟩,⟨⟨Z660,(R (R (R Z4888 u78 78) u112 112) u127 127),Z660,Z660⟩,⟨Z1507,Z6170,Z1507,Z1507⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7053,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4042 u78 78) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z5301 u126 126),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6456,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z7259,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4616 u126 126),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1134,(R Z5576 u127 127),Z1134,Z1134⟩,⟨Z2026,Z6745,Z2026,Z2026⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7468,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4793 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1331,Z5978,Z1331,Z1331⟩,⟨(R (R Z2268 u42 42) u60 60),Z6914,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3491,Z7784,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z709 15),(R Z5071 u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),Z6214,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7092,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4240 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5338 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6534,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7310,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4670 u112 112) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R (R Z5748 u120 120) u126 126),Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z6776,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u46 Z3177 46),Z7520,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4817 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z6040,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),Z6937,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3550⟩,⟨⟨(R u15 Z725 15),(R Z5158 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6270,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2613,Z7142,Z2613,Z2613⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4311 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R Z5417 u126 126) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1962 102),Z6622,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2916 57),Z7365,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4730 u126 126) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),(R Z5817 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6820,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3353,Z7633,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4869 u78 78) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1471,Z6102,Z1471,Z1471⟩,⟨Z2409,Z6992,Z2409,Z2409⟩,Z3596⟩,⟨⟨(R u65 Z843 65),Z5194,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨Z2669,Z7190,Z2669,Z2669⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R Z5266 u126 126),Z913,Z913⟩,⟨Z1803,Z6406,Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z7235,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4417 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1116,Z1116⟩,⟨Z2008,Z6722,Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z7442,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,(R (R Z4777 u78 78) u112 112),Z461,Z461⟩,⟨Z1302,(R (R Z5858 u120 120) u126 126),Z1302,Z1302⟩,⟨Z2233,Z6886,Z2233,Z2233⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩,⟨⟨Z664,(R (R Z4893 u78 78) u127 127),Z664,Z664⟩,⟨Z1517,Z6178,Z1517,Z1517⟩,⟨(R u46 Z2456 46),Z7062,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4126,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z5306 u127 127),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6466,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z7272,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4630,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1151,(R (R Z5586 u126 126) u127 127),Z1151,Z1151⟩,⟨Z2030,Z6750,Z2030,Z2030⟩,⟨(R u124 Z3088 124),Z7476,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4798 u78 78) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1339 u122 122),Z5994,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6920,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3500,Z7818,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z713 15),(R Z5081 u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),Z6234,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,Z7109,Z2560,Z2560⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4250 u127 127),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1010 68),(R Z5390 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6558,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2820 53),Z7333,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4676,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R Z5792 u120 120),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6783,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3233 u64 64),Z7567,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4821 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),Z6050,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2358 46),Z6949,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3575⟩,⟨⟨(R u15 Z731 15),(R Z5171 u127 127),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6282,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2639,Z7170,Z2639,Z2639⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4343 u91 91) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z5462 u91 91) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6646,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2926 57),Z7400,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z384,(R (R Z4753 u78 78) u91 91),Z384,Z384⟩,⟨(R Z1231 u120 120),(R Z5824 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,⟨Z3372,Z7644,Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4874 u78 78) u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1479,Z6118,Z1479,Z1479⟩,⟨Z2413,Z7003,Z2413,Z2413⟩,Z3632⟩,⟨⟨Z859,(R Z5206 u126 126),Z859,Z859⟩,⟨(R (R Z1737 u38 38) u42 42),Z6328,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2679,Z7194,Z2679,Z2679⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4027 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5286,Z917,Z917⟩,⟨Z1814,Z6422,Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z7243,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,(R Z4528 u112 112),Z228,Z228⟩,⟨Z1121,(R Z5562 u120 120),Z1121,Z1121⟩,⟨Z2012,Z6733,Z2012,Z2012⟩,⟨(R u57 Z3012 57),Z7450,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4782 u78 78) u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1316,(R (R Z5868 u126 126) u127 127),Z1316,Z1316⟩,⟨Z2238,Z6902,Z2238,Z2238⟩,⟨Z3465,Z7738,Z3465,Z3465⟩⟩,⟨⟨(R u46 Z668 46),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R Z1524 u32 32),Z6194,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨Z2463,Z7072,Z2463,Z2463⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4175 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z5313 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6484,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),Z7290,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z317,(R Z4648 u127 127),Z317,Z317⟩,⟨Z1160,(R Z5724 u127 127),Z1160,Z1160⟩,⟨(R Z2052 u38 38),Z6758,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u124 Z3098 124),Z7486,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4805 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,Z6010,Z1349,Z1349⟩,⟨(R u46 Z2302 46),Z6926,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3506,Z7835,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z717 15),(R Z5088 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),Z6246,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2585,Z7123,Z2585,Z2585⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4272,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z5397 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6584,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),Z7344,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4692 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1198,(R (R Z5798 u112 112) u120 120),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6790,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7578,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R Z4851 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1436 124),Z6070,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2401,Z6968,Z2401,Z2401⟩,Z3583⟩,⟨⟨(R u15 Z762 15),(R Z5179 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6298,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2649,Z7177,Z2649,Z2649⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4361 u91 91) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1078,(R (R Z5484 u91 91) u120 120),Z1078,Z1078⟩,⟨(R (R u102 Z1975 102) u110 110),Z6666,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2936 121),Z7417,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4760 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5834 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6846,Z2207,Z2207⟩,⟨Z3378,Z7649,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),(R Z4878 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1495,Z6134,Z1495,Z1495⟩,⟨(R u15 Z2417 15),Z7022,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3639⟩,⟨⟨Z887,(R (R Z5220 u91 91) u126 126),Z887,Z887⟩,⟨(R u106 Z1746 106),Z6342,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2701 124),Z7199,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30295 ok30295)
