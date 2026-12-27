import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s18853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136351925076026) (lf 90117) (lf 90117)) (node (lf 31339772698647) (lf 828759092217905172) (lf 31339772698647) (lf 31339772698647)) (lf 17047478490) (lf 3178765)) (node (node (lf 13758472331) (lf 981879282807193644) (lf 13758472331) (lf 13758472331)) (node (lf 1564849) (lf 7674674288259443916838) (lf 1564849) (lf 1564849)) (lf 136904835899561) (lf 3211601)) (node (node (lf 88255274378863047984037892) (lf 119853210615886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 8191291221909447508030) (lf 13758980235) (lf 13758980235)) (lf 16040911023) (lf 3539325)) (node (node (lf 33538393350157) (lf 639588114242846732) (lf 33538393350157) (lf 33538393350157)) (lf 122610110882003) (lf 13872496543863466164280) (lf 1135026961791287386))) (node (node (node (lf 1597587) (lf 15301640270) (lf 1597587) (lf 1597587)) (node (lf 9076626847213796245654) (lf 936853181466918932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859747) (lf 3211543)) (node (node (lf 1204243) (lf 8412634127599762243630) (lf 1204243) (lf 1204243)) (node (lf 11953832472922519257092) (lf 7674674293757002055728) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 614443) (lf 3375457)) (node (node (lf 88859811120685952419553286) (lf 1080983764853325914) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936861435992506508) (lf 140751447752784) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445818464107209818288) (lf 14630838362)) (node (node (lf 26941189316623) (lf 1153035863212032012) (lf 26941189316623) (lf 26941189316623)) (lf 9076798001593970114710) (lf 1007707) (lf 1144046255808168048))) (node (node (node (lf 1368199) (lf 131956025983066) (lf 1368199) (lf 1368199)) (node (lf 16711622825) (lf 828744800982728726) (lf 16711622825) (lf 16711622825)) (lf 131407277777095) (lf 3326247)) (node (node (lf 100065692762246) (lf 9298185929530488422446) (lf 100065692762246) (lf 100065692762246)) (node (lf 963880284776317062) (lf 1153043562209460272) (lf 963880284776317062) (lf 963880284776317062)) (lf 8389533805) (lf 3309929)) (node (node (lf 7046832169) (lf 140752723230734) (lf 7046832169) (lf 7046832169)) (lf 62127843418185) (lf 2056371) (lf 1026916381612605486)) (node (node (lf 11215841098488869093392) (lf 1153018271159943182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 51133398278171) (lf 17181942010) (lf 139649520484396))) (node (node (node (lf 1006739467) (lf 136354877866086) (lf 1006739467) (lf 1006739467)) (node (lf 173731159187500) (lf 1153049058022850582) (lf 173731159187500) (lf 173731159187500)) (lf 62129454227529) (lf 3522875)) (node (node (lf 14698111123) (lf 1144026463994495052) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 1153049060304551992) (lf 13490512069) (lf 13490512069)) (lf 16980484269) (lf 3539315)) (node (node (lf 3959808043) (lf 118753900298300) (lf 3959808043) (lf 3959808043)) (lf 14430134419) (lf 7986798647) (lf 136348502523982)) (node (node (lf 1466515) (lf 1153043559927758862) (lf 1466515) (lf 1466515)) (lf 1567305453124927564) (lf 17249067249) (lf 119858981978166)))) (node (node (node (node (lf 548875) (lf 117661435084876) (lf 548875) (lf 548875)) (node (lf 105015777091763) (lf 96763197653012) (lf 105015777091763) (lf 105015777091763)) (lf 53332555800657) (lf 3293453)) (node (node (lf 43433863553039) (lf 8855419034664868462636) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105529) (lf 140748628918310) (lf 2105529) (lf 2105529)) (lf 9150634525732254580904) (lf 3211609)) (node (node (lf 15369281699) (lf 131948912312398) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 140750239793214) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 3441023)) (node (node (lf 95119232770189) (lf 792710503452540940) (lf 95119232770189) (lf 95119232770189)) (lf 122610110881943) (lf 136905775456441) (lf 125353386082400))) (node (node (node (lf 172037) (lf 16912449614) (lf 172037) (lf 172037)) (node (lf 66524279136281) (lf 140750642249748) (lf 66524279136281) (lf 66524279136281)) (lf 107598678076771388835266596) (lf 3326231)) (node (node (lf 10403111059) (lf 1080959575597367342) (lf 10403111059) (lf 10403111059)) (node (lf 15369543875) (lf 140749300006960) (lf 15369543875) (lf 15369543875)) (lf 1941707) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 9298185953719744233562) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027648652) (lf 1153043564893814872) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 958563) (lf 16107233392)) (node (node (lf 91277957943850287122169894) (lf 140747017977870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 66526963769417) (lf 2056411) (lf 95669054717996))) (node (node (node (lf 335879) (lf 15301640288) (lf 335879) (lf 335879)) (node (lf 94905178124558541550665770) (lf 999881586957058070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 135805189808295) (lf 3309873)) (node (node (lf 1677910037) (lf 9150503894947532996662) (lf 1677910037) (lf 1677910037)) (node (lf 1035945575395639430) (lf 7674701319752812838968) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315693613) (lf 3457387)) (node (node (lf 12416524455) (lf 82470016352278) (lf 12416524455) (lf 12416524455)) (lf 132505178579145) (lf 1126035161941164210) (lf 981896877879017548)) (node (node (lf 132503030849709) (lf 7305766415188206534670) (lf 132503030849709) (lf 132503030849709)) (lf 104576584825608357357961290) (lf 14093884496544902529086) (lf 11677581358))) (node (node (node (lf 11476770955) (lf 139654083887216) (lf 11476770955) (lf 11476770955)) (node (lf 69823216705583) (lf 140747823611930) (lf 69823216705583) (lf 69823216705583)) (lf 108807751456828358694338600) (lf 3547567)) (node (node (lf 981886983751221386) (lf 1026932871938179148) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027399365) (lf 140751447654460) (lf 14027399365) (lf 14027399365)) (lf 8523751535) (lf 3424633)) (node (node (lf 11611234467) (lf 17180680252) (lf 11611234467) (lf 11611234467)) (lf 14497235140) (lf 16712130775) (lf 117656804655190)) (node (node (lf 12550824099) (lf 82467398795284) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 1157564759124410608) (lf 131953610063926)))) (node (node (node (node (lf 1138821) (lf 126457528238156) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 936849882931986452) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457315920) (lf 3244303)) (node (node (lf 9597698182) (lf 9298185928430976794668) (lf 9597698182) (lf 9597698182)) (node (lf 4765294659) (lf 8560145025396877279270) (lf 4765294659) (lf 4765294659)) (lf 893027) (lf 3359067)) (node (node (lf 15369347237) (lf 1135033558256894030) (lf 15369347237) (lf 15369347237)) (node (lf 51132458639373) (lf 1153035867104346182) (lf 51132458639373) (lf 51132458639373)) (lf 132507191877809) (lf 11678048302)) (node (node (lf 792728653582860428) (lf 6493929530858903093260) (lf 792728653582860428) (lf 792728653582860428)) (lf 122609976533143) (lf 136904835801273) (lf 139647037456480))) (node (node (node (lf 1351813) (lf 126458199326806) (lf 1351813) (lf 1351813)) (node (lf 1405189058262794264) (lf 7674593214670058078230) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1062977070778040484) (lf 3227941)) (node (node (lf 14161240211) (lf 981880382721572910) (lf 14161240211) (lf 14161240211)) (node (lf 8412634141899923931268) (lf 1153029268558086192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958091) (lf 3457381)) (node (node (lf 1384489) (lf 1035953265466703968) (lf 1384489) (lf 1384489)) (lf 52232104501263) (lf 974931) (lf 17046757502)) (node (node (lf 131403519221903) (lf 1153011674090078222) (lf 131403519221903) (lf 131403519221903)) (lf 12691900407449987383320) (lf 68726792364093) (lf 11543363628))) (node (node (node (lf 598057) (lf 16912449632) (lf 598057) (lf 598057)) (node (lf 94905178124557991190806554) (lf 8560145016600784257046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9076843046387410583718) (lf 3211577)) (node (node (lf 5972893717) (lf 1080963973644025910) (lf 5972893717) (lf 5972893717)) (node (lf 5973286983) (lf 1153025970560024632) (lf 5973286983) (lf 5973286983)) (lf 16175177957) (lf 3441009)) (node (node (lf 15637749925) (lf 96763667513392) (lf 15637749925) (lf 15637749925)) (lf 131955422757064) (lf 8523817079) (lf 1135019264605519877)) (node (node (lf 16174686381) (lf 1153025967741452302) (lf 16174686381) (lf 16174686381)) (lf 1126021967331868826) (lf 9445881521099734106334) (lf 131953073193006))) (node (node (node (lf 13624270987) (lf 8855220876281263800364) (lf 13624270987) (lf 13624270987)) (node (lf 17114325179) (lf 140748494700580) (lf 17114325179) (lf 17114325179)) (lf 128108608659657) (lf 3162439)) (node (node (lf 11208532131) (lf 8855464088253328293964) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 140752387293244) (lf 15638077641) (lf 15638077641)) (lf 7449927727) (lf 3187075)) (node (node (lf 12550791339) (lf 1130525566220091472) (lf 12550791339) (lf 12550791339)) (lf 1769668) (lf 17114783927) (lf 1135024762902249558)) (node (node (lf 1507506) (lf 1044917583901540372) (lf 1507506) (lf 1507506)) (lf 52232909938767) (lf 3416479) (lf 112162668904506)))) (node (node (node (node (lf 1204363) (lf 139651667968076) (lf 1204363) (lf 1204363)) (node (lf 135801968320663) (lf 114354578489364) (lf 135801968320663) (lf 135801968320663)) (lf 811043) (lf 3277077)) (node (node (lf 5435957263) (lf 9371765740242601426990) (lf 5435957263) (lf 5435957263)) (node (lf 13624729795) (lf 1153035864956862502) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3539291)) (node (node (lf 56628540203047) (lf 981902372954128470) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 1153043563685855302) (lf 114912724082885) (lf 114912724082885)) (lf 132506789224625) (lf 1105998)) (node (node (lf 1062946280693858444) (lf 1153018271025725452) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8191327264458147414166) (lf 1121531562716496056) (lf 1117019160485757030))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 6789194535126662774806) (lf 16711622839) (lf 16711622839)) (lf 65427854647335) (lf 3211559)) (node (node (lf 151734215417860) (lf 9298140893534214635566) (lf 151734215417860) (lf 151734215417860)) (node (lf 56630687948871) (lf 1153035865627951152) (lf 56630687948871) (lf 56630687948871)) (lf 1663147) (lf 3457383)) (node (node (lf 7046766631) (lf 9150666050922397696102) (lf 7046766631) (lf 7046766631)) (lf 53331750412365) (lf 2056439) (lf 1135001672419213317)) (node (node (lf 8781505959783715651726) (lf 7674638246268285353998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16711885001) (lf 14020088513050138345532) (lf 126455380754476))) (node (node (node (lf 1646725) (lf 136354743648356) (lf 1646725) (lf 1646725)) (node (lf 1126002723126591642) (lf 1153035863883120662) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 66527500755045) (lf 3359035)) (node (node (lf 1270064574753816586) (lf 9150503897146556252218) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7047028805) (lf 1153035866164822072) (lf 7047028805) (lf 7047028805)) (lf 16980484325) (lf 3391859)) (node (node (lf 8560118009301034123428) (lf 1130525564609478712) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1794259) (lf 8523800679) (lf 119855827861582)) (node (node (lf 3959873587) (lf 936826793993306126) (lf 3959873587) (lf 3959873587)) (lf 53332555817037) (lf 9408965512754617893054) (lf 102266795671606))) (node (node (node (lf 9887652990688889487364) (lf 8855355984270085161004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 140200551833775) (lf 792724800056721446) (lf 140200551833775) (lf 140200551833775)) (lf 136905372803301) (lf 3342663)) (node (node (lf 12013887651) (lf 9372062994310682837068) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 891817185998585918) (lf 6107537483) (lf 6107537483)) (lf 16175194343) (lf 3416479)) (node (node (lf 6862972516324592599178) (lf 1130525566756962392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232775720983) (lf 9372063017957162926262) (lf 1026940570868416602)) (node (node (lf 1499191) (lf 855775192826560532) (lf 1499191) (lf 1499191)) (lf 140202699612375) (lf 3227913) (lf 12483035194))))) (node (node (node (node (node (lf 155655) (lf 138550948364346) (lf 155655) (lf 155655)) (node (lf 34638307581975) (lf 891809487940616212) (lf 34638307581975) (lf 34638307581975)) (lf 17047478486) (lf 3195149)) (node (node (lf 13758734477) (lf 1035922479140945964) (lf 13758734477) (lf 13758734477)) (node (lf 2105535) (lf 828753597075750950) (lf 2105535) (lf 2105535)) (lf 136905372803273) (lf 3244369)) (node (node (lf 10773348921001831055364) (lf 1080983764853276750) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504387) (lf 1153035866567475262) (lf 14698504387) (lf 14698504387)) (lf 17114718383) (lf 3359103)) (node (node (lf 59927477755949) (lf 6493893502061884063756) (lf 59927477755949) (lf 59927477755949)) (lf 119311441748119) (lf 13872496543863466033208) (lf 1135026961925505114))) (node (node (node (lf 1597603) (lf 15435874382) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651826838) (lf 999903577189629972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3227927)) (node (node (lf 1543675923) (lf 9150503890549486485550) (lf 1543675923) (lf 1543675923)) (node (lf 11953940559313576148996) (lf 8191183127821809025072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 109412288176133264657432618) (lf 3408225)) (node (node (lf 100617059377319) (lf 1135026961187078234) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707800064226900869260) (lf 1153043564356943952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818464106941382832) (lf 1106016)) (node (node (lf 34637904994319) (lf 999876089399181324) (lf 34637904994319) (lf 34637904994319)) (lf 1777753) (lf 1007675) (lf 1135043454599921784))) (node (node (node (lf 1630343) (lf 136354072559706) (lf 1630343) (lf 1630343)) (node (lf 1531963) (lf 8191183113528157863958) (lf 1531963) (lf 1531963)) (lf 131407277777063) (lf 3440943)) (node (node (lf 117657878806662) (lf 9298239972726016966702) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035937878814244998) (lf 1153049059767681072) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584194605) (lf 3342697)) (node (node (lf 7046897705) (lf 140754333843470) (lf 7046897705) (lf 7046897705)) (lf 62128917192781) (lf 1859795) (lf 100064618463286)) (node (node (lf 11216124826914795094032) (lf 7674674275065304383502) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 51133398212635) (lf 16980590828) (lf 100067235512366))) (node (node (node (lf 1812045835) (lf 138553901154406) (lf 1812045835) (lf 1812045835)) (node (lf 1564735) (lf 1153018271965249562) (lf 1564735) (lf 1564735)) (lf 66527500738601) (lf 3244349)) (node (node (lf 12550627467) (lf 8412697194487219961932) (lf 12550627467) (lf 12550627467)) (node (lf 14027399367) (lf 999903577189630012) (lf 14027399367) (lf 14027399367)) (lf 15906480301) (lf 3252619)) (node (node (lf 3959775267) (lf 6644531260) (lf 3959775267) (lf 3959775267)) (lf 14698569923) (lf 7986667575) (lf 138547525812302)) (node (node (lf 12550856883) (lf 1153049057485979662) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 17249050873) (lf 12214599734)))) (node (node (node (node (lf 286739) (lf 119860458373196) (lf 286739) (lf 286739)) (node (lf 101717107957927) (lf 999895880608120852) (lf 101717107957927) (lf 101717107957927)) (lf 12986944728738600517712) (lf 3326221)) (node (node (lf 9961448974183116652550) (lf 1026915279752134700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2105521) (lf 7674701309857208188966) (lf 2105521) (lf 2105521)) (lf 9150666052579047833768) (lf 3227993)) (node (node (lf 11611218085) (lf 138546787385422) (lf 11611218085) (lf 11611218085)) (node (lf 51132727140421) (lf 1153049060707205182) (lf 51132727140421) (lf 51132727140421)) (lf 13577312605488510992464) (lf 3473791)) (node (node (lf 97318390243469) (lf 936825693675880460) (lf 97318390243469) (lf 97318390243469)) (lf 119311441649815) (lf 136905775325369) (lf 126452897726560))) (node (node (node (lf 303109) (lf 17046683726) (lf 303109) (lf 303109)) (node (lf 1405154423445192728) (lf 140751447654420) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 130307766132901) (lf 3162395)) (node (node (lf 12013723795) (lf 1116988373153202222) (lf 12013723795) (lf 12013723795)) (node (lf 13758963909) (lf 855780692398161968) (lf 13758963909) (lf 13758963909)) (lf 1941675) (lf 3375461)) (node (node (lf 8486322021408760414342) (lf 9298194960918998990938) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232238784583) (lf 1153049062452035672) (lf 52232238784583) (lf 52232238784583)) (lf 958547) (lf 16644104312)) (node (node (lf 97318524510375) (lf 6493929531958414721038) (lf 97318524510375) (lf 97318524510375)) (lf 66526963769369) (lf 2056379) (lf 100067101294636))) (node (node (node (lf 335889) (lf 15435874400) (lf 335889) (lf 335889)) (node (lf 94905178124558541550665754) (lf 140747555176470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870068535266394310) (lf 3424567)) (node (node (lf 3825410071) (lf 1135007169977630774) (lf 3825410071) (lf 3825410071)) (node (lf 1646665) (lf 855785090444673080) (lf 1646665) (lf 1646665)) (lf 8389501005) (lf 3285391)) (node (node (lf 15637749927) (lf 84669039607834) (lf 15637749927) (lf 15637749927)) (lf 14027423944) (lf 8389599349) (lf 981896878013235276)) (node (node (lf 11879702697) (lf 7674701296663068655630) (lf 11879702697) (lf 11879702697)) (lf 104576584825608357357961242) (lf 14093884496544902398014) (lf 117659421818926))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (node (lf 69823216672815) (lf 1153035864151556122) (lf 69823216672815) (lf 69823216672815)) (lf 108807751488355205487591464) (lf 3195205)) (node (node (lf 1269901) (lf 1080976068271931468) (lf 1269901) (lf 1269901)) (node (lf 14564270277) (lf 140751984590908) (lf 14564270277) (lf 14564270277)) (lf 7584211023) (lf 3449251)) (node (node (lf 12550774955) (lf 17181925436) (lf 12550774955) (lf 12550774955)) (lf 1769682) (lf 16712130743) (lf 1026938371845161046)) (node (node (lf 12550824083) (lf 855766396733407252) (lf 12550824083) (lf 12550824083)) (lf 53332690001999) (lf 3162371) (lf 136351656640566)))) (node (node (node (node (lf 1138823) (lf 131955086458956) (lf 1138823) (lf 1138823)) (node (lf 135802102669463) (lf 999900278654697492) (lf 135802102669463) (lf 135802102669463)) (lf 827491) (lf 3178773)) (node (node (lf 11678113926) (lf 9298194935630231552044) (lf 11678113926) (lf 11678113926)) (node (lf 5570601027) (lf 1153025969352065062) (lf 5570601027) (lf 5570601027)) (lf 893003) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 1135039055815114830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827885064449117683724) (lf 8191327255104513048646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 141303419347153) (lf 12214919222)) (node (node (lf 1062946280693907620) (lf 1153011673955860492) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 135804653068439) (lf 1153058410315186392) (lf 1035953267681312868))) (node (node (node (lf 1613957) (lf 131955757547606) (lf 1613957) (lf 1613957)) (node (lf 1515703) (lf 747680007689912342) (lf 1515703) (lf 1515703)) (lf 1062975421309026468) (lf 3260709)) (node (node (lf 945853788618670227) (lf 8412697177994545545262) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1630279) (lf 7674737344151785357360) (lf 1630279) (lf 1630279)) (lf 1958059) (lf 3359079)) (node (node (lf 2751782949) (lf 1080989262411497568) (lf 2751782949) (lf 2751782949)) (lf 100949364644900102929465414) (lf 974899) (lf 918828891043889196)) (node (node (lf 7010555477762724118670) (lf 747675609643401230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384969) (lf 14020088513050675347548) (lf 119858310889516))) (node (node (node (lf 79791760605869320014184452) (lf 17046683744) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1126004372998078634) (lf 1153025968278323222) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9076870067985174806694) (lf 3227961)) (node (node (lf 5973155865) (lf 9298194941127789690934) (lf 5973155865) (lf 5973155865)) (node (lf 7047028807) (lf 8191237175415384080440) (lf 7047028807) (lf 7047028807)) (lf 16980517101) (lf 3457393)) (node (node (lf 12416589993) (lf 1130525564072607792) (lf 12416589993) (lf 12416589993)) (lf 1728595) (lf 8121147495) (lf 1135019265209892940)) (node (node (lf 16174686377) (lf 1153029266276384782) (lf 16174686377) (lf 16174686377)) (lf 1126021967331803290) (lf 9445881521099734106302) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 7527091331768779194412) (lf 11476885643) (lf 11476885643)) (node (lf 12819292335) (lf 1153035864822644772) (lf 12819292335) (lf 12819292335)) (lf 128108608659625) (lf 3211591)) (node (node (lf 11476967587) (lf 9298185946023162839116) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 140753058463804) (lf 15638143177) (lf 15638143177)) (lf 8523735119) (lf 3219847)) (node (node (lf 11745452171) (lf 140751447810128) (lf 11745452171) (lf 11745452171)) (lf 1761367) (lf 16577781975) (lf 1144031962157006934)) (node (node (lf 12349489316) (lf 140747554865172) (lf 12349489316) (lf 12349489316)) (lf 69825364451415) (lf 3514795) (lf 12482887738)))) (node (node (node (node (lf 1335435) (lf 14362001486) (lf 1335435) (lf 1335435)) (node (lf 7010591510958326464662) (lf 118753161871380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876195) (lf 3293461)) (node (node (lf 3288473613) (lf 837765193437495342) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 140748629180454) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 3277149)) (node (node (lf 88858040197222780681601030) (lf 9371927891819419615318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1153049061244076102) (lf 112713566560397) (lf 112713566560397)) (lf 9445818464107210014928) (lf 14362001413)) (node (node (lf 1433647) (lf 7674674273965792755724) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 1153058409375531192) (lf 1135033558995271782))) (node (node (node (lf 581639) (lf 14630518874) (lf 581639) (lf 581639)) (node (lf 136901614297257) (lf 792716003963699222) (lf 136901614297257) (lf 136901614297257)) (lf 108203214782563847118798918) (lf 3227943)) (node (node (lf 10256632912558071889926) (lf 1026916379263762478) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 98530627489893313900199942) (lf 1153040263674527792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224444023323630321834) (lf 3178857)) (node (node (lf 3288670245) (lf 16845135932) (lf 3288670245) (lf 3288670245)) (lf 62127843434573) (lf 2023635) (lf 1144008872412823596)) (node (node (lf 8781505959783715618958) (lf 792711605917188110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 136354006221000) (lf 114852565098911132447113276) (lf 131952938975276))) (node (node (node (lf 1646761) (lf 138553766936676) (lf 1646761) (lf 1646761)) (node (lf 9224227823600260169882) (lf 999881586957320214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528037642343) (lf 3391803)) (node (node (lf 1270064576834265106) (lf 8855419042361449857082) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5973352521) (lf 1153040264211398712) (lf 5973352521) (lf 5973352521)) (lf 15906676941) (lf 3424627)) (node (node (lf 1400875) (lf 107758783856700) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 8523800663) (lf 9060483150)) (node (node (lf 1499315) (lf 1153035863346249742) (lf 1499315) (lf 1499315)) (lf 68725987057755) (lf 17249067261) (lf 112162400469046))) (node (node (node (lf 9887797105876965343236) (lf 9150503889449974857772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1144019321196298414) (lf 8191147093527231856678) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 132506789388489) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 981902372551442510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 8191246185913173721150) (lf 6107553867) (lf 6107553867)) (lf 17114734831) (lf 3441021)) (node (node (lf 1417261) (lf 138003608223836) (lf 1417261) (lf 1417261)) (lf 48934106488855) (lf 2039929) (lf 1035947770123173978)) (node (node (lf 31339772796967) (lf 936839987327189012) (lf 31339772796967) (lf 31339772796967)) (lf 139652943790294) (lf 3260681) (lf 125356808634426))))) (node (node (node (node (node (lf 155659) (lf 139650460008506) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855654) (lf 936845484885409812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332690051153) (lf 3244301)) (node (node (lf 918828891447050372) (lf 1135001672419491884) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515697) (lf 8560118003799113007142) (lf 1515697) (lf 1515697)) (lf 136905372803241) (lf 3424599)) (node (node (lf 125905424130211) (lf 1135026961187029070) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698504331) (lf 1153040264614051902) (lf 14698504331) (lf 14698504331)) (lf 1144046262788341934) (lf 3383707)) (node (node (lf 33538124849165) (lf 1152999579327774732) (lf 33538124849165) (lf 33538124849165)) (lf 122610110881991) (lf 13872496543862660726840) (lf 1144034161180262490))) (node (node (node (lf 7158066364012550996100) (lf 16107044942) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515577) (lf 1044939574134423572) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280644) (lf 3277079)) (node (node (lf 1812111379) (lf 9298077843139431333934) (lf 1812111379) (lf 1812111379)) (node (lf 11953940561512599404548) (lf 8560118009296671146032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1958125) (lf 3440993)) (node (node (lf 127005875364007) (lf 1144034160576036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963875027697804) (lf 1153049061915164752) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9445818463007429755056) (lf 15301927012)) (node (node (lf 34637770743823) (lf 1153049057351761932) (lf 34637770743823) (lf 34637770743823)) (lf 53332287348809) (lf 2072827) (lf 1144050653854679160))) (node (node (node (lf 139271) (lf 138553095848026) (lf 139271) (lf 139271)) (node (lf 34638710399003) (lf 8560117995003019984918) (lf 34638710399003) (lf 34638710399003)) (lf 135805324288167) (lf 3211569)) (node (node (lf 117659959222406) (lf 8855274924974350483510) (lf 117659959222406) (lf 117659959222406)) (node (lf 8486466154191170060422) (lf 999900278654730296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501029) (lf 3359083)) (node (node (lf 11342766245) (lf 6644269076) (lf 11342766245) (lf 11342766245)) (lf 62128917192777) (lf 1859763) (lf 100064618610742)) (node (node (lf 11216124826914660876304) (lf 1153022669206519822) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 52232909905947) (lf 2089087) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 136355548954736) (lf 1812062219) (lf 1812062219)) (node (lf 34638576148527) (lf 8191183115727181119514) (lf 34638576148527) (lf 34638576148527)) (lf 66528037642281) (lf 3309885)) (node (node (lf 14698111115) (lf 8855419052257054507084) (lf 14698111115) (lf 14698111115)) (node (lf 14564270279) (lf 140750642249788) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 3375481)) (node (node (lf 3959775243) (lf 122052435230780) (lf 3959775243) (lf 3959775243)) (lf 14698569875) (lf 17114800375) (lf 139647037456462)) (node (node (lf 12282388643) (lf 747680004065902612) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 17249050865) (lf 125356540198966)))) (node (node (node (node (lf 548883) (lf 13690994764) (lf 548883) (lf 548883)) (node (lf 101717107957911) (lf 1044931877552914452) (lf 101717107957911) (lf 101717107957911)) (lf 1585320401457348696) (lf 3162383)) (node (node (lf 9961593089371192508422) (lf 1080958476085887020) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 140750240546992) (lf 855775194840023078) (lf 140750240546992) (lf 140750240546992)) (lf 9150666052578913616040) (lf 3277145)) (node (node (lf 125905692598437) (lf 139646433230926) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 1153049061109858372) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510992432) (lf 3506559)) (node (node (lf 130304007577765) (lf 999876089398591500) (lf 130304007577765) (lf 130304007577765)) (lf 135804250415255) (lf 141303956185305) (lf 131950321729632))) (node (node (node (lf 565253) (lf 119861129461846) (lf 565253) (lf 565253)) (node (lf 11511308765289750265880) (lf 122052099670036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 128108474179749) (lf 3178789)) (node (node (lf 14161207443) (lf 1135002771931119662) (lf 14161207443) (lf 14161207443)) (node (lf 15369576645) (lf 8191210149419573297200) (lf 15369576645) (lf 15369576645)) (lf 1958115) (lf 3391845)) (node (node (lf 8486322024707362447494) (lf 9298239996915272777818) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535523106831) (lf 140753058463836) (lf 44535523106831) (lf 44535523106831)) (lf 958515) (lf 16912539772)) (node (node (lf 97318524510351) (lf 1153003977508569102) (lf 97318524510351) (lf 97318524510351)) (lf 12691792317210438467608) (lf 2072701) (lf 102266124582956))) (node (node (node (lf 598033) (lf 16107044960) (lf 598033) (lf 598033)) (node (lf 94905178124558541550600218) (lf 7674701301061115166742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870068535266394278) (lf 3473719)) (node (node (lf 5972893719) (lf 8486466144289054965814) (lf 5972893719) (lf 5972893719)) (node (lf 4899528773) (lf 8191210153817619808312) (lf 4899528773) (lf 4899528773)) (lf 8389500973) (lf 3375473)) (node (node (lf 11879653541) (lf 90166597746724) (lf 11879653541) (lf 11879653541)) (lf 16107839692) (lf 8121131109) (lf 1035940073541779532)) (node (node (lf 16174686383) (lf 855762000700489742) (lf 16174686383) (lf 16174686383)) (lf 104576584825608357357895706) (lf 14093884496544365527102) (lf 119858445107246))) (node (node (node (lf 10403045515) (lf 139654620758136) (lf 10403045515) (lf 10403045515)) (node (lf 12819325111) (lf 1153049058291286042) (lf 12819325111) (lf 12819325111)) (lf 132506789404901) (lf 3260741)) (node (node (lf 1261708) (lf 1144026463994642508) (lf 1261708) (lf 1261708)) (node (lf 15638012101) (lf 122052099670076) (lf 15638012101) (lf 15638012101)) (lf 8523735143) (lf 3473785)) (node (node (lf 11611234443) (lf 1130525565012131902) (lf 11611234443) (lf 11611234443)) (lf 14497235140) (lf 17114783975) (lf 1035945571099918422)) (node (node (lf 12416606373) (lf 936831191234035732) (lf 12416606373) (lf 12416606373)) (lf 69825498701911) (lf 3195139) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 136353133035596) (lf 1335431) (lf 1335431)) (node (lf 100617327796375) (lf 1044936275599491092) (lf 100617327796375) (lf 100617327796375)) (lf 843875) (lf 3195157)) (node (node (lf 1140973581) (lf 9298239971626505338924) (lf 1140973581) (lf 1140973581)) (node (lf 13356277955) (lf 1153030367398641702) (lf 13356277955) (lf 13356277955)) (lf 892971) (lf 3473755)) (node (node (lf 1368103) (lf 1144046255204073550) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 999907975236386886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057660081) (lf 12483354682)) (node (node (lf 1062946280693907596) (lf 7674638245168773726220) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 135804116066455) (lf 1153058410315186360) (lf 1117018060974129252))) (node (node (node (lf 122887) (lf 136353804124246) (lf 122887) (lf 122887)) (node (lf 16711622839) (lf 8560036930209727168534) (lf 16711622839) (lf 16711622839)) (lf 1892455) (lf 3309861)) (node (node (lf 1243006692703223812) (lf 8486484154289517969454) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 47834058006599) (lf 1153030368069730352) (lf 47834058006599) (lf 47834058006599)) (lf 1859787) (lf 3408231)) (node (node (lf 3288670247) (lf 1135032458745249888) (lf 3288670247) (lf 3288670247)) (lf 100949364644900102929465358) (lf 811091) (lf 94567060324396)) (node (node (lf 8781505959783715651750) (lf 8191102044336818536462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16711885015) (lf 14020088513050675347516) (lf 11543511084))) (node (node (node (lf 1384583) (lf 126459138850916) (lf 1384583) (lf 1384583)) (node (lf 1126004372998078618) (lf 1153030366324899862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1908841) (lf 3277113)) (node (node (lf 1269787) (lf 9372026953419035902006) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 1153030368606601272) (lf 5436416069) (lf 5436416069)) (lf 16175177933) (lf 3482023)) (node (node (lf 15637815465) (lf 140754334122032) (lf 15637815465) (lf 15637815465)) (lf 6107619411) (lf 8121147479) (lf 1135019265344110668)) (node (node (lf 1080961229026328744) (lf 891790797719519246) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1126020317460381850) (lf 9445881521099733975230) (lf 138550143057966))) (node (node (node (lf 13624369291) (lf 8043699245025388494892) (lf 13624369291) (lf 13624369291)) (node (lf 17114325175) (lf 1153049058962374692) (lf 17114325175) (lf 17114325175)) (lf 136905372803303) (lf 3227975)) (node (node (lf 12013838499) (lf 9298239989218691383372) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1153029269497610302) (lf 1663051) (lf 1663051)) (lf 8523735087) (lf 3375485)) (node (node (lf 12550758563) (lf 140754334384208) (lf 12550758563) (lf 12550758563)) (lf 48934106587207) (lf 16577781943) (lf 119855827910746)) (node (node (lf 1458340) (lf 936833390257324052) (lf 1458340) (lf 1458340)) (lf 69825364451407) (lf 3383707) (lf 117660227125306)))) (node (node (node (node (lf 1597579) (lf 14630469710) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925158) (lf 122052099407892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892579) (lf 3326229)) (node (node (lf 5435957261) (lf 8043699246124900122670) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 1153043561538371622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811083) (lf 3342685)) (node (node (lf 88859811084653856798556166) (lf 1144031961552781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1153040265822011472) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014896) (lf 14362001415)) (node (node (lf 26941189349391) (lf 8191183108030599725068) (lf 26941189349391) (lf 26941189349391)) (lf 9076770979996205891734) (lf 1024123) (lf 1144040758250029158))) (node (node (node (lf 1171591) (lf 125358956118106) (lf 1171591) (lf 1171591)) (node (lf 1515689) (lf 1153018271696814102) (lf 1515689) (lf 1515689)) (lf 108203214782563847118798886) (lf 3260711)) (node (node (lf 10256777027746147745798) (lf 1080959575597514798) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217821732469624815622) (lf 999895880608481328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3211625)) (node (node (lf 3825541157) (lf 76972458213388) (lf 3825541157) (lf 3825541157)) (lf 62128917192783) (lf 2023603) (lf 981880385204600878)) (node (node (lf 1450033) (lf 8191147080333092323342) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 140754468946156) (lf 136350985551916))) (node (node (node (lf 109962438164612) (lf 139653278580836) (lf 109962438164612) (lf 109962438164612)) (node (lf 68723570860077) (lf 140747555438614) (lf 68723570860077) (lf 68723570860077)) (lf 62129454243913) (lf 3473723)) (node (node (lf 1270064576834265098) (lf 1080966172667281466) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7047094345) (lf 999900278654992440) (lf 7047094345) (lf 7047094345)) (lf 15906676909) (lf 3473779)) (node (node (lf 3154485291) (lf 108858295500860) (lf 3154485291) (lf 3154485291)) (lf 1728659) (lf 8523800631) (lf 125353386082382)) (node (node (lf 1532083) (lf 1153040261392826382) (lf 1532083) (lf 1532083)) (lf 68725718605901) (lf 141304358969585) (lf 12214452278))) (node (node (node (lf 9887797121270329483268) (lf 9298077842039919706156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564857) (lf 8560081975002093977638) (lf 1564857) (lf 1564857)) (lf 132506789388457) (lf 3440975)) (node (node (lf 1351717) (lf 117654187327566) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1153030369009254462) (lf 13758980291) (lf 13758980291)) (lf 16175194287) (lf 3473789)) (node (node (lf 33538393350181) (lf 140754334498910) (lf 33538393350181) (lf 33538393350181)) (lf 52232641372183) (lf 66527500640313) (lf 1080983766396960858)) (node (node (lf 34638441930791) (lf 1044926379994693652) (lf 34638441930791) (lf 34638441930791)) (lf 14967062742) (lf 3293449) (lf 126456320278586))))) (node (node (node (node (node (lf 286731) (lf 13690847308) (lf 286731) (lf 286731)) (node (lf 93696104730988573316399126) (lf 972874282441244692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 53332690018385) (lf 3260685)) (node (node (lf 1171471) (lf 8412697176895033917484) (lf 1171471) (lf 1171471)) (node (lf 17248493745) (lf 1153022670817132582) (lf 17248493745) (lf 17248493745)) (lf 8855486620552901755048) (lf 3490135)) (node (node (lf 11611185315) (lf 1144034160575987790) (lf 11611185315) (lf 11611185315)) (node (lf 981896882577490058) (lf 999903577189875774) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974385) (lf 3408255)) (node (node (lf 97318390292645) (lf 675616911396077580) (lf 97318390292645) (lf 97318390292645)) (lf 135804653084887) (lf 141303956299993) (lf 125353251864672))) (node (node (node (lf 106501) (lf 16643981390) (lf 106501) (lf 106501)) (node (lf 66524279136297) (lf 140750239547412) (lf 66524279136297) (lf 66524279136297)) (lf 107598678076773038304280612) (lf 3293463)) (node (node (lf 1812127763) (lf 95663954706478) (lf 1812127763) (lf 1812127763)) (node (lf 13758931139) (lf 1153022671488221232) (lf 13758931139) (lf 13758931139)) (lf 2056429) (lf 3490145)) (node (node (lf 6715398561535624495238) (lf 8855464095949909688410) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062962225558880396) (lf 140751984623704) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974965) (lf 15436144742)) (node (node (lf 34637770711055) (lf 792711602964168718) (lf 34637770711055) (lf 34637770711055)) (lf 66526963769431) (lf 2089211) (lf 1144052852877934716))) (node (node (node (lf 204807) (lf 139652607492186) (lf 204807) (lf 204807)) (node (lf 33539064422427) (lf 1153022669743390742) (lf 33539064422427) (lf 33539064422427)) (lf 128108608413863) (lf 3260721)) (node (node (lf 963870385950048390) (lf 8855355989767643299894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575462789254) (lf 140749836877880) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315693645) (lf 3391851)) (node (node (lf 11879653543) (lf 138003608223764) (lf 11879653543) (lf 11879653543)) (lf 101553310987325458780586000) (lf 1728691) (lf 1144016568994218042)) (node (node (lf 11879702701) (lf 140747018305550) (lf 11879702701) (lf 11879702701)) (lf 50033349713947) (lf 14093884496544902529118) (lf 112161863598126))) (node (node (node (lf 9597722763) (lf 138554572243056) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705591) (lf 1153022670011826202) (lf 69823216705591) (lf 69823216705591)) (lf 108807456308923179341512744) (lf 3350935)) (node (node (lf 14698373275) (lf 9298140910026889052236) (lf 14698373275) (lf 14698373275)) (node (lf 15638012103) (lf 140750776483900) (lf 15638012103) (lf 15638012103)) (lf 7584211047) (lf 3408249)) (node (node (lf 11745468587) (lf 127550328954940) (lf 11745468587) (lf 11745468587)) (lf 14564352197) (lf 16712130791) (lf 981902375571374166)) (node (node (lf 12282388627) (lf 792716001010696212) (lf 12282388627) (lf 12282388627)) (lf 53332690034767) (lf 17249018097) (lf 126456051843126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125358016593996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505339063) (lf 140749299908628) (lf 135802505339063) (lf 135802505339063)) (lf 1585320401457348688) (lf 3211535)) (node (node (lf 95667109314694) (lf 8855464070661142249516) (lf 95667109314694) (lf 95667109314694)) (node (lf 1597507) (lf 8191210143922015158310) (lf 1597507) (lf 1597507)) (lf 909421) (lf 3342681)) (node (node (lf 15369314469) (lf 1135032458745249870) (lf 15369314469) (lf 15369314469)) (node (lf 51132727140365) (lf 936857580318883910) (lf 51132727140365) (lf 51132727140365)) (lf 13577312605488510795824) (lf 100064618266629)) (node (node (lf 130303739076749) (lf 140746883760140) (lf 130303739076749) (lf 130303739076749)) (lf 122609976631447) (lf 141303956054201) (lf 131950455947360))) (node (node (node (lf 1155205) (lf 14362083414) (lf 1155205) (lf 1155205)) (node (lf 11511308765289750265880) (lf 140753058463764) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1062977070778040516) (lf 3195173)) (node (node (lf 12013756563) (lf 1144009971320078382) (lf 12013756563) (lf 12013756563)) (node (lf 15369609413) (lf 1153025970023153712) (lf 15369609413) (lf 15369609413)) (lf 2056431) (lf 3424613)) (node (node (lf 8486322024707295297670) (lf 9372026973210245202010) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232238784527) (lf 974947) (lf 17046741118)) (node (node (lf 131403519221927) (lf 1153006176531857422) (lf 131403519221927) (lf 131403519221927)) (lf 12691900403601495359512) (lf 68727329366109) (lf 112161729380396))) (node (node (node (lf 598041) (lf 16643981408) (lf 598041) (lf 598041)) (node (lf 94905178115550791936065562) (lf 855766398747000854) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8781695141208057757862) (lf 3178809)) (node (node (lf 3825410069) (lf 8855419040162426601526) (lf 3825410069) (lf 3825410069)) (node (lf 5436416071) (lf 8560145035292481929272) (lf 5436416071) (lf 5436416071)) (lf 7315497005) (lf 3408241)) (node (node (lf 12416524453) (lf 91266109374502) (lf 12416524453) (lf 12416524453)) (lf 16107839688) (lf 8389566565) (lf 1117004866834595916)) (node (node (lf 132503030833321) (lf 8191210130727875624974) (lf 132503030833321) (lf 132503030833321)) (lf 1126021967331868874) (lf 115457101795695841518534718) (lf 11677728814))) (node (node (node (lf 11476787339) (lf 139654889193596) (lf 11476787339) (lf 11476787339)) (node (lf 12819325103) (lf 1153018272636338212) (lf 12819325103) (lf 12819325103)) (lf 136904835916005) (lf 3342661)) (node (node (lf 2617548835) (lf 8486529206778466173004) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 17180622908) (lf 14564335817) (lf 14564335817)) (lf 7449927759) (lf 3506553)) (node (node (lf 11745452195) (lf 999913473130086480) (lf 11745452195) (lf 11745452195)) (lf 1720516) (lf 17114783959) (lf 1117010364392734806)) (node (node (lf 12349489316) (lf 999881586956746772) (lf 12349489316) (lf 12349489316)) (lf 69825498701903) (lf 3260675) (lf 139650191573046)))) (node (node (node (node (lf 1597575) (lf 138552156323916) (lf 1597575) (lf 1597575)) (node (lf 105015642742935) (lf 140749836845076) (lf 105015642742935) (lf 105015642742935)) (lf 811075) (lf 3227925)) (node (node (lf 3288473615) (lf 819750794927980590) (lf 3288473615) (lf 3288473615)) (node (lf 13624713411) (lf 936839988132839462) (lf 13624713411) (lf 13624713411)) (lf 909411) (lf 3490139)) (node (node (lf 30239724216359) (lf 1135043453861691470) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 140750776664134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419314385) (lf 13691314252)) (node (node (lf 1062944631225090188) (lf 8560081960708442816524) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798002144061571270) (lf 1153058410315055288) (lf 1144039658738401380))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (node (lf 12416639145) (lf 1153012774138593302) (lf 12416639145) (lf 12416639145)) (lf 57731273252903) (lf 3162407)) (node (node (lf 151734014066692) (lf 8855419035764380090414) (lf 151734014066692) (lf 151734014066692)) (node (lf 56630151028807) (lf 8560226095687728234544) (lf 56630151028807) (lf 56630151028807)) (lf 1859755) (lf 3424615)) (node (node (lf 3825541159) (lf 1144046255204073568) (lf 3825541159) (lf 3825541159)) (lf 1712209) (lf 111830139851395718072385586) (lf 1026915282100977708)) (node (node (lf 8781442908838841073806) (lf 1153012773601722382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 136903762043081) (lf 14020088513050675216444) (lf 125355869110316))) (node (node (node (lf 1646727) (lf 131956697071716) (lf 1646727) (lf 1646727)) (node (lf 1126004372998013082) (lf 936831192039817238) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 62129454243941) (lf 3309881)) (node (node (lf 1270046982567772170) (lf 8855355991966666555450) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5973286981) (lf 936849883737489464) (lf 5973286981) (lf 5973286981)) (lf 16175177901) (lf 3359091)) (node (node (lf 15637881001) (lf 101161714024504) (lf 15637881001) (lf 15637881001)) (lf 1761491) (lf 8121147447) (lf 1144026464598868044)) (node (node (lf 1466419) (lf 1153030365788028942) (lf 1466419) (lf 1466419)) (lf 9224371956382669815962) (lf 9445881521099197104318) (lf 139649654702126))) (node (node (node (lf 1155085) (lf 8412634126500250615852) (lf 1155085) (lf 1155085)) (node (lf 17114325167) (lf 6789194543922755797030) (lf 17114325167) (lf 17114325167)) (lf 132506789404841) (lf 3293511)) (node (node (lf 12013854883) (lf 9372026965513663807564) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 7674737351848366751806) (lf 5302231115) (lf 5302231115)) (lf 7449731119) (lf 3391869)) (node (node (lf 12550758539) (lf 999917871176597592) (lf 12550758539) (lf 12550758539)) (lf 52232775721031) (lf 16577650871) (lf 1026940570734198874)) (node (node (lf 1507492) (lf 999883785980035092) (lf 1507492) (lf 1507492)) (lf 69825364418639) (lf 3178761) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 786510) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925142) (lf 17180360724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859779) (lf 3162391)) (node (node (lf 5436219409) (lf 918829987938271278) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 1153049059096592422) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 1026940568519573594) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697860) (lf 999913472794525776) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8892402629997261095088) (lf 14362402902)) (node (node (lf 34637904994343) (lf 140746884087820) (lf 34637904994343) (lf 34637904994343)) (lf 9076798002144061472918) (lf 1040507) (lf 1144046255673950320))) (node (node (node (lf 1237127) (lf 126458467762266) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 7674674279463350894614) (lf 2039993) (lf 2039993)) (lf 108203214782563297027211302) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 1135002771931267118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 127008023044291) (lf 140749300269104) (lf 127008023044291) (lf 127008023044291)) (lf 7584194661) (lf 3260777)) (node (node (lf 3825606697) (lf 78071969841166) (lf 3825606697) (lf 3825606697)) (lf 53331750412305) (lf 2056403) (lf 981880385338818606)) (node (node (lf 62125695672337) (lf 8560081961807954444302) (lf 62125695672337) (lf 62125695672337)) (lf 52233044189211) (lf 140754468946156) (lf 138550008840236))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (node (lf 173726931304492) (lf 1153043560464629782) (lf 173726931304492) (lf 173726931304492)) (lf 66528037642341) (lf 3506491)) (node (node (lf 12550627475) (lf 8855464078357723643962) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 8560289150480558047288) (lf 7047159881) (lf 7047159881)) (lf 16980484301) (lf 3506547)) (node (node (lf 3959791659) (lf 114355853721660) (lf 3959791659) (lf 3959791659)) (lf 14698602707) (lf 7986798679) (lf 126452897726542)) (node (node (lf 1466531) (lf 999877188910809102) (lf 1466531) (lf 1466531)) (lf 68725987057741) (lf 17249067257) (lf 117659958689846))) (node (node (node (lf 11610988683) (lf 963864884029276204) (lf 11610988683) (lf 11610988683)) (node (lf 17248542905) (lf 1153018272770555942) (lf 17248542905) (lf 17248542905)) (lf 136904835899593) (lf 3457359)) (node (node (lf 10773096719422698307588) (lf 1144031961552699470) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698520779) (lf 936853182272372798) (lf 14698520779) (lf 14698520779)) (lf 17114718439) (lf 3506557)) (node (node (lf 26941055082509) (lf 140754334580840) (lf 26941055082509) (lf 26941055082509)) (lf 103367511432038939215151174) (lf 13872496543863466164312) (lf 1117012563415990362)) (node (node (lf 34638441930775) (lf 140748628738068) (lf 34638441930775) (lf 34638441930775)) (lf 139652943790294) (lf 3326217) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p18853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a41e943d18b520f4212dc5ab04b50f5e2d483d6879f16a41e743d58b520f525e9c5a917a517062d285c081f7108407d429d883e0a72229c41d08a5030e01f80c2818f00fc06340c5807e0312049c03d0125023e01e808e812300f40484085805e0212060c03f018110c620d843088a31074228444f883a113a226c41d0899112e20e844a856300cc15842558b56095212bc5ab04ad09662d582588867106c2194bfb807a2fea59ac5a91669246e268891a979316a45e44b718bbe2dc24c9c18102fa264a2f5c5eb001d2ffe54f850915312ff65618abb0afa2a9a5fdc07101212f8601e8041036d049620e812517c12fe641483f7106d0a6e14d804307310cd617b833906692d464e881a1152510be5a8842e9217248c485439b8ad20ed42cb429b8ad20e641cd829b0585248e1f783e91209242e48583f512452fde17282eb05392c061ac8548847715ac242823b0b292bee4e78b01065a2bea5fac3b90b2517d62ce85f497e710542788561023210f25f8c1d103312fbe2a784c50b6b16742da4bed8aca2f8a5f5c22503ed16de2ce85b697c311d42b38be097d313e428e467f8daa19fa32cc3f30b8d17d62fa865897cf168c0b0826504912d360188b4c97cb12cc29046db8dd60d4c36d4be389f6174a5f0c4f908992f7e1ac836e976713f40e6851c923b08e42b585949237106c48d46b78d6e1bac33e491b88f210ba358c6d50d6117e637185f900a51abe35786eb0df5187e378861e8db31be436c853692330f6c5d945fb8bf6014a30ac6f30c2923fe05180bc91fb23f41f283e707d223fa47ec8fd121a0fc448e48fd87e60fd447e490192020fdc48c490792360fac48348fb87da0fbc47d464b8dd6192a5eec6eb0db71b6c29b460d8de218325edc6b90cb9180e37986028f1315040f8475d85721d723bcc0370c4202f23bbc7790eee01723c3c7870f1201722fdc5fb016a1b2c30c468b8d161b8c34146318dc618c20e9c1d300b92f6627e81b897af169c2b684ff0ba52f562d182670d4d058e0af816301fd16f62d285bc84a7094c2e946858dd61a125e9c359079d19a60a9805c8cc319a43304bd1838e06d2326c64d0d731b5435c4b9d8b46099c5ce4bcf96d21bd25e6c35507ca0f2221fc415087d2f2e2ac84ed0b8d2f2625a854307a92eb615c843a87971a4c1e545bf854e0092269c4d30bca16fa5abc2ed00b92cd617f8b56966716ac5998259166a07a40f58bac8c571bc431544438886014a599c5ab097205d40bb8b328ca71b8c32946578d3e195a129c53d04a51b2627e852089471b242514bc789f617425e2c56f0ba10c062d5854703d207ac18083d68def16ac07383d307a212e42a3825a8be317c437b4ba38b420be42658ba28beb17d437a85b497870abc18f4bc18a8e0daa5d4c4e317512efe1d1836a977b05ac5d4c08303291a463828690879716841e683cb09322ea22e6c59f0b992eee27985cc8e0713ec2eb46a78aba172a349c59d0e061c1c2fa85f10dea1a4c5dd45f38be61a9a5ddc3cd0796124c29585b2976b13345da85c6873f0d6c1ae802487330e7c29d83988b9313d42cf855d04d617225dcc59f0b662e5c5dbc59f0ab213b42e44bb5972e16e213cc2790ba51b162fa86c509451a5e2f9869697670fd42cf8bb10b661bd42fa86910e062d4a5d8c3f505f613cc2cf85270a56171c5b183c8975f1be43494bad860a0c06181802485fb0c0417e802496c72d8c3494bab973e1c225d4c5310b8d2e9e20f842100492e962ad83f70b8d19ee36a867a8d9f1bdc37c86ce8d9b2ce43664ba38e0e17c434987030bea1bd41ee85b30a560f225d0c59f0b912e5e5cb87028c87190c5cfc6eb0d6d1b1e36384a2887f0ae421f4b9d83b209225cdc16103b209422e3c59f0b8d2e663488b978e0a1bd25cac1270a0204aa5c9c041024e14045ba44438d9617ea0f3c1e70a9202b410f41af8082110c0d78128972300cc035831b010903761af83d081b7037400280da971f07741294b8d818215dc0614b8b83b6087a5c4c381070e15225bfc44705ce2dfa5c3c0f102250a660218298849b0974126429985320b02000c00900020a825bfc04116fd2e16020814900b92e0e09f822a97030bfc25d4b7f8256008c1624b7d85c60d3a5bdc04305ce01725bcc41d0b4e15b42a44b7784fa0a141448aae8c5f1bcc3174b75828a0104078812a96e701040a3812c8ce31bc43384b718b4e15945b7c50304ee174a5b6c5a509b216fa5b5c24100b92da6382865896cf167c0ec855d04a22d1c2e44b65969e102a5b1c5f10e0d2d8619c82f706292cc659883d696bf13842e1c5a50b852d761d1829f06d12d6e20d842e96b315dc2a44b5786b20f525aac5a905fe0f525a9c59f09e60bec2e3853107912d461758592969f2ce435045e38b4a178c2e04b4d847e07da5a5c11103ed2d26085805c8cb70444299c41b055e10ca126c59f0a6617d437a824d0cb617c438385cb0b9a149c24785b4849b092c296824c968f1c1c5a2c6f90cb514ce2cf86590e06092c29985ca849b093424a85b4968716ac1294b418b3e1a4434985f50be21bd438385b3091e171a59fc5a509be170a59ec59f09ea05742e48b3b89461c1c363c6f90d8d2ce63828702966f08fc0f84b3587aa151c12c4b3387aa2cc61b1836500490b2614c82c8965f0fac17b82b90665) (ReplayFast.packedGroup 6 0xbcc2c8848c99c715f41164ce186ce152266fc63702393376057854899b7028c05a4cd9885a123266bc6350c36182405a800500f1334e027804d000e002c6694cd5871630da106c213041a152210ac2150a91334e03c8cd1994e02d2667c0a5016933361c882c099970d4423682b09993185405a4caf814632ba663c20101de047a660c06119813316301860e995f02d465780bc998715bc2e94cc1811a183c301807a997f019c0484cbd97422d1c1244cbb83e207d40a78112997315ac10e469387b60fa43494b5780662d5a65bc69d0b0131661f98c5886ff15541d383e506fd32d62478ba0824304d409048ff85c223fa659c69d0e1103fe07780fe864700cc017832296b316ac0f18b58996302d4657c6150c4132b627a85ce9957152c2db4ca983c609b412a4ca78c0e1862652c5510b95328e05480c2994314c424c83c8846b08d46484c9f8b9a172c24785270b6516f627085bc993b15445cb4c9b83c609b45a14c99844a07c213cc5710a0609e264bc55317b932560f28128992708cc648c1db03e131ee63d824e991f059c0ca4c8d822207d25cbc5b3172e172a645c1dd166d12762b98548876f12741e4429b876a0edc14d4c89899a16ca49cc5610aae24e263cc567190109be1378c78990f15a46404c85853e0c5a641c565190308fc2cb4b4196820f2a63fc111086119365d58bf2840b158408c8bf30c9a081263ec1dd04a91a4e34985ca98f712841e64b0189ee2c0263cc171171d31de04184e302ce071c0ca4c758bfa1bd2639c54b181531c625c8194849707641254c6f829204b2636c35706d531ae0ee81f098d3044426e843298cf09c46284c6585fe311a631c495085131860738b5498bf0dbc17583ba98bb05ac5a14c5b83ba152262cc5510a96311262bc7070be216ca62ac4c50a9e16ca629c06f011d31460b58b8e989f05d4626c177073d312e083819298930bfc1e745d18ada13fc2e8464984de1922623c4e301060c92622cb410792124c24c85b3172e171a621c6a30d4217c459c85b3091e171a620cb39079212642e34c3f88aa30f61d1857e98772e5c2da4c398a02112a599c0e7166530de14a82c0986b104c3634c3386b2300e157836e8daf0f7c605833918061bfa2dfc1df0b7e0dba343c6870dad30c60a58126985f03dc0934c2d81522e32615cbaf079130a6150866f00a52fd6374857f08ff1acc372442f88fe10ba1dbc569076e0d5c5fa82ed06d9309e11281ee984b1a5c36b4c2380da023a5a9c5f10dcd0a6e2b4829b01822d4c01082c29843153422c8580983f05ac12c4c1d877a0ff260dc4b304ad30660dc81bb02de04aa324c1711685070e2fb86490385305e1ac82af06d130562f6860e9787136c5e14c1380da0242608c1cb00b9303e1ec82f90d9530361ec8bcc8baf09dc28185d698170f7c604c4cb0b65301e26d82af16b530162b78b6e8dbf0ce436f4bf18a96132c1ee8bf1173216ca601c5f30815137e26f85bc97e30d541ee8bcd85f20f225dac2fb07912eb605480c097370be41e641c58bee19240e24b6789960f7c5dc4b5387320e5c1b080c0966313142dd4b2f874e15fa342c16104a119f633e868506fd2c060ae84a291ff0a5416247058d8e1ad237cc4590afd1bce2f585ee8de316745da46eb8b522cc2217c41b085d1ba62af8bac84a7169c12946e387ea2d4a370c26716cd1b7e2778b2e8dbb16a458042798b4e09e236ac03711fd1b4e26b8bf082c700ac0b146cb8b422f3235fc26517351a9e2cf86a6884b104c212443b882a10ea080c02b0201040e015810281ff00ac07f42a5805a0a92150c02d05410a8e01682a280f3009c03c407b804e01ea03ec02700f902fe01b80be817b00dc05e40bb806e02ea045c0350115023601a808c823b00e408e411f8072047a08dc039023502e601480b8824300e409040b7805202da05ac02901690af601d82bc857700ec15d45cb8b3e172a21ec41508791ab637c86ac8bfb1c142fe46b38e0a1aca007c6cb001d19b6365866c8c7b1b2c31e46338d9618ca303c6cb0c0d1aa636586be8c8f1b2c323463b8dc618ea311c6e30c45185e37186168ceb1b8c33a46878d521a1a251c6d509451b0e36a86d28d3b1bac37446678cce1a72337c6670cdd1b0633386c28d1f199c34746798cce19e234fc69f0d81199634f86648c931a7c324463f8d3e18fa31ac69f0c6917b637985ec8cd71bcc33545eb8de217aa31bc6f10c6d14de37085368daf1b7c29b45ff8dba14da2fec6d70a6d014e2ff80528bef17f402945ef8bee014a007c5ef001d17b62f6800e980303f42144bbb8b3e2eea124c5a3049109462d182508497168c125424f8b46093a2d9c59d0b6516ee2ce85ba8b7316742dc45cf8b3e173a1e6c5a107990f262d083c8884f104c2134429882610a25fbc41f17ed2fb62d38bec97c7169c5f14bbd89c62ef2381c5a70e05134e2d284d2978f169c5e34bc58b4e2f125c6c03f171906be0a381ae972705145c94b9580822e525d2c4f3174903762d480dc971f16ac5c74b87828a2e1a5bfc14b16fd2dbe2d38b6e824f01040934129808204a2095c041025504be020812e858b010c16242c380860b0a160c04305810b1e02182c68593010c16445d58b4e17522e9c5a70ba5175e2d385d68ba3169c2e845d98b4e1762096c0410259044e018811287a7)) (q (ReplayFast.packedGroup 6 0x11645f94dd382ce135c25d4c3b98762e825a6c48316992cee2cf8b3a98af130462b4dc78982371a004c09d0011011e06880469a0b033c6824bf58abe2fd2665c2e91995338e0698ce2974b13cc5d24dd185e60eea6e7c2e90695351e0ec8d46976f13fc5db4db185be36c26e6c03f00b9372e0678cce839f135c0e74cc1812a330267bc2d119ed37260668cda99cf055c6734c218aa63082244c151091133660a88cd89aef0bb46bb4b8d82962e3207fc13301fd345e25f8d168dd313bc3744ccd85c63332641c5df19051b5606486d48d7f168c35f4d23828a348a001c0350005337e2b68cde972703c45c94b8780622e1a6a3c15f04ce09225dbc56d18612cee20a8b3b176d315e62b8d469b5b07846d64dc79876351a647c1c9191d36a62b28da89b8b07840fa4dc3879a2d8c2e74cbd891e125465e4dc18aea114a6dfc2b1003a02126dec38d018d36ee1088383018d36e617182c689130bb42444db78ae611426dacb5b0225040607781009b67029406880b49b63034c2be83b0926b12942598192809f013c02689349b5f005c158407580ea01cc25d4dad83be00926d5c4d509752f8e2b78be29b5317745e34c5b8b56316a0ddc1db03dd06ce0dd84b30365136626c85c29b4f2e3c25585c29b4b0f4c1ea835f08052d3e5a784109b470d7c1fc83ce9b430a2c28f4d9f82c21b826cec4f9089535460518d509b37032466d4d7f8722030a004cd7f065600226ccc5e117c5337618e8084816302c466e4d97861e01ee030807a8a67136c299407b812a01ea0c4c18909753656172805c8cf319e40294d938b0e0ca20ccc61b0cae08c20c8c19109560662023c047075d12262168488971b111c0954683863a0d2a340c2790a062f5c5c681b48ceb0274186807a8577018c03d40098d061a0433a860300120b3c15d4d9182ae01726c7c35907a9189e32b86269aa303246588d509b1b11e4268851c9b170ca40614bed8bba2fb2150c2e50581083e18582a08413083c10485489b1305445bd4d878ae217526c2c35907a11cbe398872f00b9360e1be8d5e92030bbc1dd4009801201ea009c09b12010046008801300b936060f685489aff0b3c19583469203033c09f8181045e34143288005120135f60678b831af7340405c400d801a0014188860b00f5335e177834a99a70a5c158493580a205fc6698cd7020123a6474891f07ba24d2034c06900d612ea6bcc389194535de21682b09aeb069c0454d7380b6030c06283bb0ad60ca26b8c0290bf535be1ab83a09adb00bc02e4d6b85de0d426b4c0a519fd33661768cd89acf0e240614d658bee195c115438f871e358e05680c29ac304cc07781029abf03246574d5d869e0d2c26a8326835b01bc0d6808e986f0b8461b4d5b805a0b5c2214d5980ca022a6abc30d013a01f26aac0cf0169354e0648d51814602ea664c61901692e9e033808e928700c401781969283128c32e824e8d9b12fc36649018c0601e20e7c1cf02ae1472344c2ef069d1466174831d06a111265f08ba6872b0fdc40f42c58b8a23f448042198392147208ac115036d08561788519069d079e07280e10049012627485511741000e01b89ad0076275c01c89b71282250c0018357072a0ca410a404799921a22001c003007226dc01d89d7128625041628217043208440f380c2800700ec4eb82e713c60b944ee82e1007226dc0018047009226a41b680b506ae0d7430d80c70cae07e41088ce313890b160638021065211241624b8d829204aa10acb8d042a03021bfc35506fd353e0f48175168530c62298c310895345e2a68d169a9b145428884ba9a971f241f787ce88d711ac34f861a8603151c18046eb897205d40bb86ea9a93074428e4d478aba2e82613c4c508b2309a6a2c41d0ae6350e1ab85489a8315ac10f4d3f8ab60d542924d3d9876171a622c3551a7914961ed8c448a47149425285228dd310543744d3d87b62e662d98b99176934ee2ef85d296a716cc5a9857e9a730fe42ec4bf589d6105422d8bf48d671acc37a430187ae0c1418046598ab6196269bc2f7066534d622f857e9a6704a410e4d318136070403c86458c06191223fc57f08fe10ea368c69d0da134be2b9844a9a5b13ec5e245ff894617fa659ccb31741166617682b088df11bc2cc4ba585722e941fb870b0cfe0cca695c1db0a9134a61a1850a9a4f11540de850c92370abc48d4d2588aa301a691c0f1024d1b36274855108be1b345d04c4d8a8e341c62682588cb7138c32d4d2185fe0c0c1584c278e161c24358869d084e160407e8c269a1b34343854d1f822213740c94d1d996e1c2268dc2af180e0dc41b782f31a330d5c1dd4d1788be1092356c6ad0dcd345659c8ba09a2707840f84d1183320654083816d0049343e1ac836a9a1b1b0c2864c01853e3002685c0e7166934261af8b5498ff137463f46cd8d9a142a5a6c485169a0172194c0ad01561522190c32909520c82683c1e902ea0962682c0b51a0708ac680c6570c3533fe166829119fb02d467482a099f713742184cf9804e02742f74325895612e41924cf785220a8266fc4ff0bb118b666f862c8c170a84337860a99eb02ec005811a99e715942ca4cf199d202d2677c2e7058d33b617f8bd299d714ec1b54ce98cde1872673c5910915088e09e802b006e032c221421b844614f410d4ce582ae) (ReplayFast.packedGroup 6 0x1c220c8cd4703a2135c0c881b70eea30ec3c3c16703260654085810700fe1e1a6eec36b06de0bac02e4c3b8eea07440c882670b8a090c0fc827b1162367c06a80ed00fe023c0e7810b020e1e1e02e839f083b30ec1b541cf83a207d40fb81df0512073c5bb812716a106de6a381d109ae07e42d483590f0e13f40b38193032a32fc0db8d0f1c462dd41b782eb1a4210745e2478792060d642a582670aae343c1b783a3053e0bac4538ba10e161c24358869d0b0615fc112845503ee31fc07e810b0f0e13142144d47920630a623187b496bb0e8c68749278826131c331490382c62142447c267115a2e82445cbdd078e198a43cc2b106dd1b6e1ac8d0f126a18c61b782eb1a41138626584c387ba2e5c6048497078a1bd459c8b691bb9118e12e862c82c7099c2ab81d90b46058c23180490e161c2438686b10be62cfc2e184d909c2143426183e90c6221dc1a183d9081d18c61f480490e0e2d145d7870b09d2057c1288261181a203a261c5a303b2155c231826700921c2438586b10a1a170c27084d90986222a286c69d0db5130e26c84631092153413380490e0e2d1438584e909861432231c16304ce155c0ec85a30b822cfc2e185e509b2138444783e917aa1c243838b4508c623c443c84130a9a057c3188bdc88c7058c44783e917aa1c1c5d785c309c2136459f82f907b230341e6835308c5223e2e085e51099222663f811108aa2fac2c046638b4613d40b084a282c7058c133855703b2168c33180490e161c24358869d0b822cfc2e184d909c2222436dc4130a9a1b6c5ae488980921c1c5a2888702be094406a83450a8e0a240f8466389b2058c133855703b2168c2e08b3f0b86179427089271112104c2a6815f05261c243838bdd168a18c61a9825108c703541a2c36b06de0bac6df80ec8527099c48142618a6a0f1c2d1815f0986128a125c26700921c2c35887090aae07642d184130a9a34346eb86cd1a2e2f7404f8229044e0d141498c2882c7134c26c85ad04ce155c2e18359095212f42708bd307aa24d41f180d502be2f5438587090e0e1ac434e8b450496058c5ae87b682c7155c1ac893502be223c2a682611a1e198c1b783a30c620a7c2bf842908c6058a286c50d1a8d2d7668b8b5d1a6b153469a4b9187aa03b45c8836e98770bac1b74b6389e630ec5b18e210e152d8e61d83f516c5370e128849b0942370a710c5351c41109e2a684c7084d2e760b381928c5b155c2a58b9c81df03bc3168102997b0d0c3664c3b89e60fd42e743f789e60fdc2e748ad89ea22b25cec1d904ce32f42da8b9d1875061e0c3818d097522b627988ac9bbb3774128444f89f2113a481cba109e6240a71ac0d51b3f13d46cf4c3b997a30ea5cec6f509362da45ce449d883a1272697c5011a5d24262ab8909174138ce27c857308da112a08ac11508791b6627d86d89c2f07445d484b30db134561248bcf0b752d2627c8e168db3135c0e8851d1bbe0bc40418b490da5125e36c8491092e34542d94dc789d2371a286c45f0a1900be26a802e9c6313042d94e2f85d20d3a5dec1d1177938b611e805c98eb104c63a8c54921313a427989089c5709ac6fe4e1f838e388a24ec35f093924d613381d9079e0f541f180d51c3e172a0e7c14f126a073a714c329018d2f6e35f8bdb17e5385e2688e1698af13a462b4e2782c21b12712c15b0dc1388e0b38d1e876f2f541db8709092e2f72710c5a302be0c1e17b83069c3f2d1c1284e1d829604b236cc59d0db22f7438386fb19690ede2d085c70e120edc38346c9839a1b2270dcc771175386669c84b11b45385e236851c8d8b13dc17b86c49c2b115421e4df385f637ca2eac3fd0ba9384e0e681b29c2312cc0ca4e0f89a22d6a65accb50b650f5e072830507ad383626b81948c8710543214c01864e30043694e0b8ae209d46cc4e099b4612c41914e0795d62bcc2be8ac6928712e4181830512860092702c56f0a91380e1f18b969c0312e41ea4dff806207d269cc56f1a710ede5ee8baf076d37f627a8ba09ba705140944395872a20ba453c4f5114d345668a86f4872f0bac1cb4b6396c62ed2453c4f3114d30c6429883b07ea207a5e2c4fd1ba50c8e1fc8bc480b311b428f402f80b200cc0178d5d064507260e4816717510afe15f8c309bf713fc22547798bda03243bc4433806600c42194c97882a325a18ac337062937e66d685489bef077412c45f985ba17e2304c6570c1137d62b3844a9be713dc251463d8082010c2294625823618f43124df189ce116c2a9843c9bdf116c2a985809bdb0c141818dad004a041c0f74deb8dda1ae43744de981060c945d44de7882a13bc2514de586be1522321c4ef0d8906a60d48643087903ee0ef816901f50646018802f0321378e01080e8816302c40744b8189aa2e026f0c2f7062d0c1e26784a2832f041c0cb4297852e0c1a375c17104ad0c06375830104b130ae43187ed02321f5215fc043057e0092004c30f0011196632c835507e630ac3834ddf83a2135c2904c4b82d2312a286c6b10d86109c0be850c9bbb126c5d043d3898a153c213436586c6079c1e883d306ca0c14012436386c60c0c1e74ddb85fe020c271832681f7041c07d4c1f83ba307a6ecc4bf08be1ac43618d170616142a6ebc45f1a3b347402449418b462502686c4e9097e012422f8d0c9bab))) (q (q (ReplayFast.packedGroup 6 0x13742198c7f022231a4176865b0eaa38b40fb41cf867234da0dbc55702c6064402481cf05261c2434e8889036d073e70f81b78092058c0db82f5108a01240c8816304ce155c0ec85a307d22f541db870b0e121c1c38683530d6219ec34e8b450be6370c1e3885b102e073c26383a306da0a7c18b84291a2e01dc07e86d310cd0bd6024819102c6155c17a83c305261c2434e88888787387c17a434992462f5217ac163036e0644024855705ea24a44738349052622e4385892705ee24121a4c04902c6155c13381911252143449684d703a21e0c3c0878685eb058c0db81910092099c2ab81d90b460fa41ec8bd511e61d4c3aa8709082614345ee88f50782074426b8d9f0f0e22920dbc1b702c6012463b82670b8a090c0fc890b04f6100458341b78cb6155c0b18191009231dc1498707168a1c2413381d90b4606dc24a849104a22f741e08844836f155c0b18191009231dc149870b0d621c1c271808304ce06dc49488b908261434331892d05ea3002149cbd51c560fa445c41b798ee01240b185a3036e07445d488ad02b61b841e18c3510b506de024819102c6099c2ab885b082614340db88c280b313e402c41cf8aae15fc1a4858280930124231854b0322099c2e2855703b216140e7869b083618c424b829306a612a418283030866127424a848f09961b8439980d51b5a0f44366c5a91a1e2e24201449d8b522e5c5dc83ef07da1cd44418dad093a21fa34dc5850092118c34d804908c6152c0c882670aae18c45cb83ef0f6118c60c88463009216141ef87ae839f07642ab82670a96118c0248585032218c424b8353039e0dac1d1857f0b061b3424784cb174221d438683e90be60d22366c49f172e0fbc440469b8996131443b463187b60f7c43a4585809215ec2c28d1b0c610a4e13381d9052518c62a5846305fe155c0ec85a306b2343c59a8ced126a0dbc1d180e501c20f8c24a803317aa1c24261869d0e6e160c2df8c988b0b15ec68d85848c5b151c0f845858092118c2c285b1898a1eda2c2c55704ce06442a58463009207642d1849f110e130c1338ba109e62202261c4130e161c24358869d17ba0d4c1b5836f07460a7c2c243498afa1032149c49706a624d41e784951c05073e37386e50be22ce465a4049839e01242a5819104ce155c0ec83490996130c1ef8c0b16ce125c5cb86f506a60f8c59c8b69174238ac24d825101aa0f441498c7f1c3e11b445a43498692073c2a5855706b2387c27086e516722f547158d4a8693073c316854b04ce155c0ec8349091e16c45d084970e120d4c34e84e198fe30fc1b54369980e0abc22a8c3d06d10d260e784dd0866152c0c882670aae127c63f811118d2196c17681f70e9638b20e7c54b0322099c2ab81d909c213140e783df1816125c37e86f506a619ec59c8b691742126c12880d504ce2e8424c80ed06de01dc64241cf8aae099c0c8854b09c2131424f841300920d240e783591a1e0dbc1d1829f05d60ac41b183e317aa1c2c38486b10d3a1616214858301fa2faa0e7c2670b8a07642d1824303f21d243a588e503a2135c3c3889d1c56367c38480d517ba03b413d835300fe3774047810b039d0d2604180ed01aa367c1a48d0f19da31941d183e3066e2d3c5ea4349810631dc39e88b70e7e07443698de902160d2402e44e18092152c0c882670aae0764270858509960f7c60584970dfa1bd41a9867b16722da41b78ba1053e126c24c831704a201dc06a80ec8b0b099c2ab86310b520d64687836f074600cc1758d21126a126c0b08ba10e121a742c1822503ee07c408585450b0a23c45e288a08c63238c63b80830f1a22ca270c69309c203540768083101d127e1f483db172d01262ab82670322152c62b850d07be0f6c260804901aa03b4041888b11c60d64687863107a9012613380490e0e2d14384869d0e161b0c274855703b2168c6cf825102b6127c34d8bdd06a60dac1b783a300660bac2bf858308aa116c11281f103ee14f4085858511420ac447782951871161663b874100b9143602487090d3a1b342048d348323058c4288191185107260fb82250b0906460b1885104ce06442a58dc703b2155c02487090c96081c28681c90f1e091c13385570db6222e63f811108aa07dc1128d1c8db71b6c48f478f84ce06442a581d90aae0124384864b040e14340e484c10e0e2d1434e870b0d8613a42d18d9f04a2056c24f8bdd06a615ec34d836b11760e8c1b78c770afe0bac22a845b056224c414a8d2f077514360ec855704ce152c270888b03b2155c133854b077a064462b84c100921c1c5a2870b0d861ac438484e902c6168c6cf825102b61a6c2868e1b11d1081e01c8037040d1a6e63f8d271a3d07262a58c5700921c2434e870b0d6213a42ab8d0d1bae1b3468b8d351bb2027c11482271ab61a6c1f0419184ce155c0ec89030a96118c0c8888d0392248427088eb18ee020c45e878d9c6a03b20e4c9030322118c446878d0f1e152c133855706b2343c1b783a312120a7c38587090d621a742c1857f044a115468981f71bda31fc07e893518c624ca0c8c9030a96099c2ab81d9032213846a388a703922032453cd4703a2240c0c881d90aae099c2a584e11116367c44f8ba9114e3892445c0d501da020c40642ab89aa0d24155851f05e60dc20dbc1d90b4638ac6cf870b1116) (ReplayFast.packedGroup 6 0x7e46a948878a860dba442c0950935046e09b8201023509861f782609107057c68a488184f60a32094c14b025121fe0a6811290fb0bac1b54877895612cc28e4875996e1bea3d7c35716b1164e1da85928f431b7c35b86e88f3f0d5462c44858906121402e478f963e277c1968b148f1b276c1988b108f0f2c8c58c832d13c11e0e1af8c488f0315bc1af83a08df3015c6d483bb0ade0d5c1d045f5975e17c4606852b0be9136e2a986f888af13cc26d4261898a2f2c22b82610e151d5627f856d0c791bde23a8df4806300c46c443018ffe1bdc18043a1807e010c1d04301860221341f7882486030f8c3d0879f0601023660a808c8ea715dc0f285488def1ffc13887ff07c61bda1bbc37706f6297a3a8c0431b291d2e3f5826b0fa50c0607383008e930ce41ef8b208e8309f463e45f587ba3022296c52d0b6910fe2af843e8b9f16a425a83051bf115662ac85ce849f17d412746c98d921bd239ecbd70251176e2ed85c0898f131c2a783dd0b751cd60b387348e730544089425b83d205d412d473785520dba21fc4ef087d094e27d82710bc2094a39ac50317a11cce2d48de4889b23f448342e7970e114c173844c82c72f3c0b147059c16219a381cc5501fa1bf435883d288ff155415c84ef08fd1b962aa8b2e8d67104c35946e189ae323a36dc5a31c4d1b4e07981788da3135c6a446cd8696146a23fc45908fd1b2659c85c88d871a4462046b389922c02357c0e71c0237da356c7c904de1fca34dc80304de1f52331c1611be5196e05180c91961192e27485cc8c8b13f4224463b84ee3662173c2e702a21232318c4fd039a147a311c4c11be21acc2d945fb89e60fd42e3442f89f615942174585854e376a2c0c1d11751143e0e88e0c8a1b070c09f81410b0110be26884791b1a10bc3348594816301d4058450b865a2962275c2751b0d13861788d9089bb176c26f44db8aa2171a261c5e1178d12861ed8c54893b188c31d8cf489370184045449781a202942fd44958e0a2fca248c5a1181e0d54612446587a61abc62a4463814635c222fc2f9094503be09980ee889316a45c044338286338a214c3e91a7d0166268805887ef156c1fb4427815a36ea1e3c2f319cd0f0e2a78c26862f08f418b43b7838e2e7208ac459022a30821a6c4d50a390d265d986c905e20d2a1a2c56d1bf50c5e0a881f68627178438142b38bc234b2130c6c30371092e25f821988be34d436881b8840f2da435f41c9979e05920dcc4eb067a142a0dbcc550d6637520c8c86308b6219a0b2c1d917cd058e0b08248822b1ab42134087852a0ac2024c4d709fa0862017c16303220124017834903b2021c2ab85a3022a13242a684c2822b045402481630af6346c42d41158092058c40b8707010e057c5d7870b005e01240c881630b4604541b983ed074e303c2e283fb120a0c1c19c897719ae25ba08ac04902c620dc1338087005e01240c881630aae045449483d916c6243a08ac1d904ce1c1c5a2808702be094401780490322058c2bd85a3124604540b284cf0e0e2ebc385867f09e60c1c19c82f7167614d41998c0d056638cc495416582c6012441441159246057c3838baf0e1617142d185e9069a05944828913181a13a4130402f8092058c2ab802f022a223a0b2c307067225ca08ac08702be06dc0dc4087836e01240b187be805f01240b182670aae00bc5d084f3105100be2d181d90e12021c20985570a9a2f741a982670c96081c38585a9022a13f40e6816505fe2d5449a802f01ca03840ad844917010596043854d08460c5a08ac353036e01240c881630aae045418482ff126a057c39c824b112904560db804902c6168c0e4889502be0c4a043c5a9036e01240b185570af6021c17f811502b6057c448841b09b614cc60b8c070976054417984fd0a02122a08ac2ff06b224d2043c5570322059438581b70092058c1db81cd022a056c0af887d078e0f0c043411582ca0edc2ab81b703b2099c3838b4504a203540e684fd06b236145e48935095212e4182830317c20d142e284330851021e27e86b90cfe2244442846d09e60cd44498087022910a66d686cc876f064438586c3036e01240b181b9092a126c0af88951a5221f20dcc1d904ce1c1c5a283b682cb058c2ab8049036e11540b282ff06b2301c49a815f1121059622a81b70092058c2ab8165039a13f41ac83c7126a12a425c8bb305062fec0dc43c7839a13f40af889109a2147c5ad82ad06950f0e1f7888482cb1c1c5a2819b036e01240c8816304ce07640b283b784a203541ac8b90862714d444a88f512260c1e279830682cb1c2c361867b092a126c250816502be225443e84650686143c6988313053e2f7a149c64503810726024819102c6099c65e8751049506de02481630526153442d855702c601240db8e1f111e1c2434e8c7f0222343c22a83a303910a4e0db804902c6155c149888f076e155c0b18049111e07642d1835907860bfc49a849502c2130c46043c38aae0d640b180491a1e0c5c1b788c105d605846698934876f06dc384869d0aae0d6427042939c3e31dc0db8293062f155c0ec85a306b2343c1b782eb0562334c1b1893507c612542618bd4852701240b1885a836f01240c88163036e14ac2a682930f021e0c49482f598fe044463481f705da38b2149c3e917aa1c1c5d78c0d10b6)) (q (ReplayFast.packedGroup 6 0x14a45cc45dd8a7a08fc45e452d85d20d42183c3ef09e6132c12e815f0de216e429783070df9092612e815f099a14b4124442f8bba10ba326c64d0b9126ee1ab83b306d926ce2c581ed19c11a0e0a482110ea204ac5ca8dbd089506be1748682830f03c40d7804105da10b45c3818705fa334a4bbc2c1186e0d6c1b6497381ee04aa4b7ca5f04062a72492c9251316026c5024925813a027c4c44917807e010410d414b8082052c02e491194c629ac2848a6c91fb099c3eb483984d209943f7475382c2379a1cac3951056214c1f58838872b0e541f783ed10350b1647e82c4889b1d4c1f4881c858b0b1422689248b5f0be41ec83cc860b124c29585af07910c0e1818305004910ee04080ec80670c0c01943758aaa2e7c34e8c9708760dd42bf467d8cfa1702469c28313f1232e16b82a2915b151c59b470d89da229a34bcc6b04fe2e3a33ac3b5109d18960528d048c2306ec61781ee8c17028c6aa449d804e026c22141c38cea0c343054125814e0362045c3e9024a172c2e686971941001e0a081c2800b04d424e86110116001400386248c9709a465645b3851a05340f7412587d21c342e684f307d21c3432585b3024a20922d9c70d0dfe0fa41ed8c9e824b1c341f485cd024a16cc269870d07d213cc35388ac824b049426983e90e1a156435388d2824b0fa43868bbb0b66134c1f4870d0ab22444092896e8b67134c1f4870d194a16cc2e684f3122d16ce1f4870d194a1bfc1ed8bbb0b961734293848f0b66245a456c8ad024a232a4b7c8ad0b99156627685589287034c6b2406980d2021249ac1dd191911162228b7488bf168422f49338aca165a1fbc26b07ed19f6635827f1b4d189e013802d1bc1173e06581ff0176189c5c140d7814e035a2afc2011aa10fc607f86330c32366a199c55f057213bc1f882fb06aa19f419940338066173a3a8c0330ea110be019842e85eb00cc17a49318066385a15fc033057d1b6601986d8925b00cc716436580660d92495c0331b5924a60198b3283cf00cc0f3472580663442388c033189d1aae0198c4c8b7f00cc2df466980663042242c0330cd1074e01981d285fb00cc17e439f80660e7a1e9c033170908d60198b7a804b00cc012405d80660172103c03301aa0a0c269827d046a2cdc63581f70a7a077c07e859508aa11e439c84850e2a03ac370872d0e261c941e986ab040e1c421fbc11907ed249e4cf817f14e1248e2a78b30923f169c70243f7887e2eac1fb45438a8614ec29f8e288e7b09e439e491380660bbc02e40bb819602ea43ec0cd06f60cb41a3478187ca311223fc54d08fd198e2d08662869317841a4459f8a9e167a2ddc4cd0b751d4e2e2887c884310843a946238a96188a39ac2770e691d5e1ab87568e930fe43c0412384e6072c09181b28b3f167463a43078b3e0c1a398c4a912851c5e2d08df28a4b0fa429246c980660bcc0aa805c891b1b2460444578ae618f21fac357073b0ed41b542618e620e741fa826106b2015c00b887884c30e7439287190e460fd459f872d08ae1ca41308727091a1abe2018cec891b010c020805500ae0d7c6db87570919115e1ce8725167e1cb4262854f07ea0bfc391871907de010c02084d5063e0a7c1ac8ced08061d5c39584570e161ac4212845508b2113c393441b8146032467f439d8e46248c20d83f5008200fc357871707be1c6438a83ef0e920ce44898a57152e100c3998713005e08043958ad70b1e0e7238bc3f50e2e0bfc5e146af923e1c5c38c89230e460f7c1fa83ef1226100c1af86ae92471364396491f87ea0bfc0738da4873b010c01f835f07391d5e021803f076a0e762b4839c87eb10043ab8723123e0fd438c891312431c841ed872c923f0fd438c89130e420f6459f87168eaf10043c887850eca0f9c48983d907b61d5c59f87a69227010c01e878e921f0e2406249098ff21fc41ef880287270e3c10680c1018a0e4c194490383b6240a23bc47717d122360c0888c920f00cc5b5406f97f6024c048834f069601bc27e8daa920b21f461883e7108d138601984e0920715dc6a148fb85d6335247ac291059a0a8a479c027013a17da107c291041d17be01380950bdd23c62d581dd1a890dfe15c837e91df086c64a821e897f2be44e6832d15fd086625f8555074e0862475c1a303422a32474c9bb1366067c4e645938ad2164a473c8530fc6099c3fc40bd819a02f2472c27f18b9238e0198dcc918707c40a680f581ea044a460c03303e2344c2a385be917b177c2ca48bb8aca34ea45bcaa91332061453744918aaa124245ac119087d1bde27c86f688c700dc231403380660dbc2a38dfe9167153c60548a785f20f7432c48a187de13cc69e48958a8e0dba449c53b06dd220e26688828937018404a889309351cce2bb81db0e650fd638c83f50e41021e17080868387142416e81c2910f051c140821a8c6b18d46b046258c4a02ea345cca70575160616984428a8b055c5ab44b786f60eb21a3c2db068e1a2c1d644b58122019e033806d01d9107e44384b5110e0ba41a7841b083e0ac425b85450842160465d487d87de30c2231c0c908c516ee12e85ba896b12d42a2841b084222542a1841b083e21f244acc47197521f643e82b0858b23ec1624893998a01e2448c03f00860e72447c4370ff92236031809b00f1222e03080789113) (q (ReplayFast.packedGroup 6 0x77c20e81130022301c04240ff80b601540e0823d01fe151c0fb836f021e36fa1f0c343067a201a1e7c3bf07c10de655b837915650f1e16e8462816f28245028989061e02da0e0c23d03e101b6174806c816f281c502892513ce269c43e8a02809f141c02783f5016e070407683c70b220bcc6358b4b03ee07c468981510a8e0dbc243801100ba03a43aa8d2108060f3a1e3c8ad06d5070604181c10b220bcc5a581f703e205442a3805d06de005c2cc41c186d60dc42a3835b1aee07d205bc04f047e2cdc0fb854703be0dbc2168738809f013c28381c105e6346405b404f8a0e013a0decab5141e28f46c18ac0809f07c40fb85470915002e027823f001606f41ab8dd1078d109e13e85d4878f002c28381c0837b002c0278507016f055c1b5836f083a33941e382af0552332c5ab80b704c1013e31681f103b6002c25b804f084e141c0fb815105e631ac0de84970a0112de0f884270a0e002c0fb81510a7a0bcc02e84b70a03121c216836e896f140431e449780ba1d54440448b99b20dba213c04f084e165c230c53d03e1109e316850700160db466c81f684bf033c6bd8230809f0a2402741c186d60dc42a38cd903e903fe0f08547010216fa05bc48b0eaa0172027c00b0a0e07c40fb854706d60dbc2c68cd8801706f42e7804f0c8e244400580ff0a1228ac05280b70c32181c0e040ff934a28bc05280b70c32181c4468af28017173c02781bd0c8e244400584b70a1205045158ae90052029405b86190c66109c52c80c908c203fc0a787511622097c1bc40ff95d207d407f8a7288c312dc28486470b9e28ac2138a59019200dc0148ae90282013c0de891100162c7416f849704bf06fc12f827d1605109e25b85090c8e173c515804f037a244405280b70c3218cc574800b007e1184341814f04fa1d442d98c7d16062c4429d8427048a2ffc228888e8d072ba40fa8dc50d0629ca25bc5cf009e06f43238911001628bc05280b70c3218cc33684b711822c9404f8b2d14c223ec0a7875116360b3c1078463161a04d417588d291f72bcc0fa8a7501ff151c0be80ff083a234e1e98bfe918312dc2e78647145e013c0de8911014a02dc30c866d0c66002c01f88c1165a234c47d814f1ada1d441758b1b041e2c3247dcaf303ea371453a868383be05f407f868317fd234e16782d5163623ec58648c18b9e191c59244b78b9e191c517804f037a244405280b70c3a1a3c005836b06e2151c0fa814f015211845928b2d16562c6c530840901a20b6c25b446186d60d5c6b140a980860b8402e404f8016173c075841f0c8e234c2848141145626844ba809b0152296423182cb05a61184588804f008629cc0a7805c8153328c05488c091a7107c4d28a2f01362c945968af312fe0c3c0c0807d0c0a185c6cd80b714c2028465188c1920603023c4c97316ea07d232ac18100f918260208608817f028c05f46478512002a304c92b004a03c40fa40fb81f601fc1cf45cf8a0e1606344845d9c5e0dc2090c12105de0d4428c8c0701060dbc2a381f51976053c00a8d6c82430dac1b8854706b60ba418e81f50562053c63f806d80223372005c00b0a1201b446981f103ee151c20e8121012e026c4e1899b007a019c6b688c102160212090c00b0a1201b44698a1115b2050414185a5095e2b2451f8a811b36118c101819f0c26117431b812086f300ec2c0429386f2357a0e0c509037a2684574888d122101b6005814100da14fc0f885470a12141c20e834f0b4a12bc0e081ff04022a2c1418a98838328c452c81fd05062932036c1bd001614240f885470a0e0dac2e780eb00da141c005850903e2151c2e780eb095e169420e836b02820a4c06581c11456287c4c789ff06a2060410083090456182403e41c18a0e002c284814103e2151c1b585cf01d61694257829301960a0c3c4822b0caa191c469898b13f628840cf81c103022862469c1f10a8e1074283834e8b9f07c42a3836f01da169428c89ed13ea28ac05385cf05062882036c097013624944c08d6b007a01b4460478983fe0804469429393da27cc4c389e913ca35ac1418181061227ac03e819f0525002e257800a8b6710746b644af8082324c0f881f716ea14f42a38b93028a112c02e875105c20db2005c4af00162854542811b159e0a0c570411b84063542005c4af037a2734005853f03fe08045488283153d002e25789fd001628941418a2e8017032c1008b830c9e18dc0cf811b0016173a257c4af13e21696649858f9a26030229fc0cf1a0602e2257cc931a26030451a8a61148a0a0c6be81fd14a1129e1dd83731abd0e5e1cb89050b6625e4204897a872f14fc1cb84a70776163c3c444a78b4e12bc25385a507720bcc6d085e88b670e5c2d485a7058914fe1cb85a90b4e0b144be43a1847a16ca1cbc3970a7e14e41d0892d0f110e5e29f853913760b841cb401383fe004a482c9710b52169c226c44d120a20aa4efc30b1ad1070e16a8291038527364e689df028204d454249df939a29dc09c8aa4939b04dc0a1813f14f9264e5438135154d249e67488f48bf3050c2fc4665828e049a12fcccf048a186c332825e800b068400248bd819e35c245bc9c1065a2ad2378c787065e0cac4eb4695916e264c4934529854e00920aec4cd02ba167417d84f70a52128c34a86fd176a14ac64445298a6a) (ReplayFast.packedGroup 6 0xd5c1b7429786360a5a0fec3c703fa290244fc0d3019e286a367c0cf019627a2304c60906560cbc4ea433b8676227a321c15f0b46190a0dcc45b1c621b3c0dc48ab88aa37ac372487b881615fc19b84550c6121ce22a86e489231534248487183a60a3239ec15f02c221c2388c87b005e21ca378c54b0afd1a1645788ab005e225a1bac4130de107ee6f781fb06e9192e5c7871118b5167e29e85968b2b1154326456783b2167a237c56708dd12be3258b47095d001604b80048347068c0d38a7a8b1307c429e8594896f12dc557421d8ae209d4146821d028e1cf223ec137027e29fa1f0c13f012e22f2096c8ef02590d0e1f0834288f711f423d805c896312a4258851e83cb07946a0453985da052a294c5890a91144625584b30a3d01a62888068817707fc05d418b8316230a28acb2714ba0dec58b421f8a72150410f40698a2a074403444af84d21a12193c4e3095e2ea4193816d02d214a2440c88d10d10cee19d888082f305e4434488d8fd2099c3ff478d84ba2012369c78d10d105e6446886481d303a43e240f98da605e407c81ee8b6313342d84237846e0172452c54b1939222e445886a913f0cec49b4249968a17c4124489d82d2009244cc40307a1223e0a08442911b1ffc01787e89117200c01787ec910f24dc46e802f11a1220647b8339122917562ea889d07b6229243ec4cd02be093a43cc2f305de148a2fcc2eb0bf11e363ff82690fa11e1e42083e710490c162dc83050b6d1b661ed86d88e6f2e8c5e546f19246131433186fc8db32ec42db86f50d222ce4371434390260ce441241b18362024a19dc34306760cf4470468b83fe285a008c3b3002117be2f7826b0f890d0e1a1833a8d072d440cf81a3136d191e14882cd057906460c8886a8a8731bc2a145ef84ca23f20dcc4c1037100d601a85ee841f0b3410745bf846e221a099c133198d02fe06480be820304cc08043c38aa60f0a2a3c5470b7d001e04f8006857f15cc15f463d8bc21b6219dc90d067623b2226c44d186112de25b8b02824b019409241fd83fe07f45194633813a1a2a239c08708e623fa0dac4a5095606d2086c10d19f5150e6918543025d18b63e288fd0f850c0e1818d8e8c13182458746178de21e343c34609866227622fcc2ef0641177649581f48bab0f7c1ec88b887bb22fc45883dd113d046e5578a3d14fe046c50745cf84fa165214ecbd704f20a722d9c4e3032912de2848b0a88a7294c51b81fd148d08b613c822c86f30de41a0881707b6202a17ec4b711d216cc5554005819600120f9cb7512e607ca07bc453176e03dc5bc40f581ea07c2105c2fd0a52082a07ac0f503ed16ce0d38a788b3324ac0f845818aaa155c2a988cc88c70f84231833b103d001610080048a87077c0f9445d86c61172280c05b0775013e0aa804e896f23ac474431186b20d8c6768878801b00341888cfe895f12a463844ad894a3842245c39f09150b1e17282c680e301c4047449782be2502245c7370049063e0c78344853b140c60c418f870a337a0c4c18f0311082e012839f053905260a4820b12e5118e1f0880c88bb00746f14427884e2b2452682011515109e2138a3f03fa28c2213c1ff04062a021e3c1ff04062a0a1bcc80d10760f74428434187b20f7c422422d8ae223ba0dec13d04bd05be09f825e824301040a3805c821f2cdc29e8c80820f12ac0b781671b6903fe06780d115b503ee04e809513b502de25685d280f70b5415140799342222c4ed40679aae01e403089d2809f00f402e400b8016141c027807b18fe02dc1b580fb0a8e0d5c07681f503e2328c08382850512019c22e84b6816f141c34480b681d323f444c40b780f6042c0278c7f001603a46f480ff016e151c29d835706b207c421383ff058a2b0207fc289021e07c4076854706de10746d785b281d3042c63f828505020a2c07f8c6b03e2344c076853d0a8e165420e83bb002201740748e1904c1042e085823d03ed019e01e8067073d03fe041818b01fd03ee03f808306d60dc41ad835d0c120ac402b80fa81ff07d42a380b786de10746d7805c80f712d403d40a9840208b203dc5070b02324c054804f0016141c280807b06d6151c1ab854303e203fc1448121016d01ee0768c93009e002c5d6807b01fe043c0908a0e821f0a241418c6b03e2344c2a3841d00ba004413080e90bba38641dd40ff8016266407f8289095e273203dc04f001604c411e81c101fe07dc2a38497021e0dbc2458497004e06f430c8607078e01ec184808706822a8406783788683365c1a0846314750f1e4dc89bf078e26aa280c2850516121c0f881d50a7a151c5b7841d04c2017205bc371016e0b844bb44b7941e04844cc4497812a02744dc41218242181430b8d9b1479122e5028a090916269a05bca07140a282420480b689170c3c03dc027006a01ec3028617037a279c5028a0d1402032c2fc4487829a054c0fb41bd9b3602e40678a3881ff03fc4c4412193822ae46cb8abe81ff260c4cb8995132202641e340a9809e141c64980ff090e02a4090848a81530a24142800b1a1e0dac1b88ceb06ae150c05481bc8917013c07f848705120a14649800b0ea2122c20e83b30a760d642a181bd884e0ffc0de448b81fe03ac0278487050a0a24488827d18fa002c02e871505120a14554824516ed121e0fb81f10a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4eb89db059e010401f86110e1e26b44db81370196000c2218745067e1d0a054c041007e26b402189d706f627741b989b7120215ec05440bf9b3626a205bc03f135a010c4eb837b13ba0dcc02b83bb007e0104112856b03b60882054c9a91b36186c32b80a8808f196c05f400d801a28f40688abb019a011c5078173157e02dc53180eb1826266406d89c105262ae205bc00d147a034455d80cd008e283c05a86130c5605cc1b9811b15820ff41de80d9024a017c05b4173941e034455d800d122a28f208dca0f01a22aec006822281b7003451e837306f62ad41718c3705323572068cabf141e0c2c0688b77001a28f417783d314fe080c0cc84a704721c4a068caa9061603440068a3d008e05cc4cc80eb14c6283c5bb827d048a032405a811b0c260f4c31582eb05ca036c5588ab507b2106a0b9c0d115721014560830f02e60e1416389c1116e3302163c0d115721014560838117f6024c6098c0507aa10020b9cab9061e03442028ac1061609f416380930122100c0b9801b0d010b1e4e08cc1116e100c5eb82c686172a9c185800d147a283c2af8a7f00820662185c00d147a0bbc17582e515722ac455a830b0836283a11bc9170e250346391823701a22ae20ccc05d0262003451e80c9094e15ec4838aa70332182a068c2ef00ba003451e8a0f094e03444838aa6846f1c8c0068a3d046e2a9c5078d510abe07e453f81f709e207c45ba8145172614f43a8844a846f0cdc391800d147a08dc406830b15620bac5078907094d08de554823709be214407680830f6a09f412e8c7d0ff108de0068a3d12aa03ac2fc8321064a16cc50787b5094e241434a4217888233ba068c2250262003451e8a0f0a7e080453f80ad828a07da023c00d147a028c507400d815a2ae4507804701d62eb4609899913822afc04a821705960bbc17482e315762ac455a80d10019085e0fc803f00ba08dc098853f154d011e0568ab9141e011c06880cf15762a9c1778382808f283c53180a5015a2ae401f8217154e1384561838305de011a1c1c03f1259011e55d82df141e0ba41718ab1156a02d430986190ce219b447a838306e6011c22c8290870708cc0624217941e298c05280ad1572089410b861b0cae0e0c16582ef05e22aec5618bfd0866011c0fc83bf86e603121c1c03f00ba298c10b861b0cae283c1c18abb077e03140fc8625086629bc0a88ac2877f31b41c1c03f00ba298c10b86130c5625541e388ed071a0e0c1c58a0f14c6029401f89550b822afc1e885ff08420ca41df805f04160de21e3c38911d90efe5318ac1077e036210bcccf141d02de04889c0815b00fc0568a0f04fa2a9c23e8a631b96186c32b82170182008400c8598815b324c1468aaf08fa255406080c5015602b412a8549016e0e4c1c688e7078e2b0223ec0eb13322eb45078c1313822afc6cb86050ca611f45538217819e085a23ecc13138203ac4cc8abf1b2e18043068061013a2eb4108894116ed085e0fc8225051a08ac10b847c928335d453f493785e2052a149ccd11b2d088e1498a3c81f718546cd40798146088c664406781f601e407d80668ac31fac08c87d2835315840d4430381ce0c0a48ec5030ba5221e5ba80f1172a37d206bc24501ad13c6179831700b906a627881190351190e00588248c2326dc10089ac8bff0ca406045cf84ba1eaa2ddc00b0fd1051e0a3861089072d342e7423b8bce247411d848300b90f06005888682bf13bc20a82fb0b4613340af84970c8617fc37a83c10b7524be269892580162192491c00b09a6204a038cc5300e1247e2b488da837708cc0dd46119a46184244ecb3501c216140b6889c922b033465748398a962d4a24ac54b08aa2d4a074c0e91072201220fc41502c21252038c41f00e1192e20f864a8a53107c2944069883e01a2322c41f0c89244620f8d2a921b107c6c54189883e0622482c41f1365061e20f81868727107c1c94903883e240a037c41f00dd083620f820c91ff107c48f4733883e1cca3d7c41f0f5d02c620f80b080eb107c03a4449883e112247ec41f178923ee20f8c5a91db107c6b948eb883e364a474c41f1b01082620f820891c3107c6a648db883e350a194c41f0651233e20f8ce08dbb107c36e4623883e2e2225dc41f0975152620f854885230a4415e45d58552044a273c41f185a362a22dc92f119e00bc46d41fb8a9638c437d869d0b3a139c22d81fb0c450a5e40082670fd504be332812e8153032c054406b80d60a5a2a3c1e10a8d0f762ea83dc845b2f5c116430787be0c1a054c1370151189609e862491bb015c1a748d385de1212441c25d110523461c880c490f31f043dc864d0f55146e413851b0fb915d643c83ba83772e2c0dd821b0aea374a466c35918be343a231cdc919d233da1a1c34308c506e62a581b88a371fcc017882a83a712cc25581d308f6146c1748e0e918721941d3883288fb11f44c9407180e212ea460c8c10aae157443648c18fd615443f748bf95de2bac2048ae888c7118c42648bd87fa2f8c20048b98f5a1f043d5802f0f7922c666183fc816f15bc05b891e915f030c062801f015634ca2c1c5511966160a016c029005a28a244dc203150d1a16342889a915b1a0c5578a7f034e2702097c12f024d1c5e2558be488ef1c5c37e43c7880e2aea097c477025d04a622381288637) (ReplayFast.packedGroup 6 0x5c01f85c5008e0e9c00b83ed0ab6001419b811b0816088c35186a1093213d42748baf16721b2c2e5873f0efa098c0c0411b82360e9c00b83ed007e00144808057069e00fc00b85c5000a010c1fd8b29162601040e0411b874e005c1f6803f000a24042e2833707b60f6408d81990ec60fec1998b2900821e6a08dcb3f124500fe0b9811b034a019c0028057069e005c127803f0d461a845d78b391796094c27c845684a71dec3af83db0dc500fe0028017049e16b4021803f02360e641d183371242102a127c3e90e41046e00b85c50802094c1d183e3002e001419b824f01ce1c5403384110d422ce45e58bd50e4e046c38942539a1e005c2e28400849f001402b8d09069508de021803f16520ddc58c422396ca171a110c3ed07d21d9a08dc05702360d3a101c04300ae080a0d2c00500ae33b41a54017802e06942f3819884071bdc1a741a5834a005c002805704061e741a780418086010428b844e840706943d28791002e001402b82030bca1e9c1a58005002e145c0d28c070eca1e5c11083a3074e31b43b9422188b213142a5855308fe20e4378877307b61bb437383570f0a1ac42f88c61084a2fbc3a3829f04ba376c39d4203834a005c002805706a22cfc2f441a5802e17840cc41858efe0d543b7403d8086010401e4047800a015c357834a802f011c00b415b85022f8a02ac77b0e9a1e6c3b68bf10f31011e023872d000a015c26e834a808f019c3aa8005066e010c020803f00ae011c3a4856f0eae0d5c1a58d6f11220f8c1d1815b15362c5c20586a50d461a745d785f118aa01540c2875f0ec210e421b86f0830b045429585310e4e1cac21b857e80ab015402b877b0efe1ddc21c854b06d1056e2d68920808f1c7c002815b007e29740218b1706fa0cdc1bd840b0d4617c41b9804712021d5402b88dd0696246c0d2415b86e6001402b818512020d3c1a586f907c60ff45f6826309f615941d18005066e342c2248b350dba1c540ad80d503ae094432f81c98be610420c2c3db030907063bd82b90eb106166878720808f010c01f8514807b11b422740058e32061401e80470086072411180050442080c3898233046d00160c28223039200f4023804304fa070400282810019088e01e8047008600fc2858a5484432c0c1968afc84130a0429041c9807a011c0218041152a0cb454c41c195b20cb456a41a58086315458b876b0eba1e4a0c2c1850333002c39441858bc209820c0c041007a384a0b9c0150e59058e621840c802f015402b872e802b2d7c00a801700ae136406c88951975046e021804109f2370208ac3e71769044e304878e81ef15b407b40f998d603e2087c1c90b6d0426495854881e7132c279859d07be0fbc60586fd0dea19ec33f8b3916c20cd45dd85c70936069429786c481b707642ae84ae81b32cfc26c82b0819b1f840178842817f17fc1c680c480fb058c2da406780ce17042f2807c80cf02fc066807d10a6019c3fc872319261f8c13d802f109e179c087823f077221c2066c0bf10a601f403387f901b2033442740d9839a1c8c2f3823f166e0a3429e8482819b00bc64987e2817f01f4705885100fa1f8c066884901b21c8c217884f0a96019c3fc82f50f6a076405f87cf04ca220c68d837881b31c8c21780d186b2343c20e85e11c120eea066c07d10a2104c21184c5019a03441ac841d06de334c6c780d50562008c406881f05ee021c03387f90fc6076406c84d70f6a32ec12e84970a7a13dc31d87ce81b317843f184fb06921b343e78bb708aa2f6c42540d1819a203442887e300fa13ec03387f90e46034412e87b50bc2042c6ef86d105e20172068c83b00ce1fe426386f516d20342066c7e300fa13ec2d3885100ce1c8c26a80cd01b6036441783570ade23fc058843b0a8d036e03387f90e46097431e87b481b3104c03387f90b46158c0ec854f10760d5429b866101a3059405f87ce819b21442a784c500ce1fe43f181d900fa13ec3918b35089203540ad889d0f6a097412740bf8bc209dc45e85d680fb002c42640679926002c42684d310a2077403e80e70fc602fc49a88490a9e319c5de864910a6019c3e740bf8fc6002c42684d310a21ed426681dd03ea070403e80e71076038c06f87231916192442787cf0aae02fc4248113082603cc6a7825304c6214c59e82fb103d02fe26984d10212346c1cf802506f20aa41b68db50746125203ec5ab0e4601f463e81dd0016307c6fb8c6b1a0e1aac4268171041232ec26987cf0fc621446458271109e214c68d854b00cd01f6391892880cf214440683790919011e4e38047138a019c07589af00fa019c0758047138a1d0438a407d848a09f44e84067930a26a4033803f135a01044db89a9017e26c402389c5002a005c02a80571b36186430380d102260ac40bd830900fa026c06640d1935200fc4d68d9b0c3201044db80bf1362011c4e280c90086275c001842d13c604e4169849d0199019e01f89ad008226dc4c280bf008e27140338181019b0a1400640678086275c4e982cd007e26b40648985008e366c30986190c3a19c4303866d0d1e019c06689dd06f6118c1d78291022a23d2066c04313ae00fc4d680c9014633fc1848cd6817f06141f840b7884602a649380b4808f010401f89ad0c2202a402389a8815302dc01f89ad0152033430c80be819b)) (q (ReplayFast.packedGroup 6 0xac4a4803706ca106420b806d1296029c007893d004e018c2f58613199e2512007c9450062256c01c896112c60bac129802b129201b44a580a712be00dc1b28419082e00a405a800f0c3a017c0328667127e02741b980c712ca10141be83cf12ba0c24043808508e60432063c03112b60bac129850108062dc4047409d8056357c4a4406d80da00e44b0803112b6258c0158949128a028c175895f006e0d9420c8415013a0a4c05a893f0c26308c31b8017033604c408e8d71129e0b7429c8966811b304c4a5406d81d624f201cc95f128a00c44ad802b129200e4036407b8832105c046406d8056252416d86d50c521a3c08f840912c5011e018895b0056252401cc37306f601b2018c03112c2104c20b8039119500c601c841708260a8c03d895f05de005c09882d9059a011c4b3895d0c7200c431780c680f700e420b841300f503be49d813f026a050409d8957129e259c4a680f1088a07b401e8548808f00ac4a4841505aa0b64166895f12ce257449b82370062253c4ab8133129900e6337861d005625246cd8944805725140238bad12960294015895b06ca10540628373007219cc323895d071625846788380807300ac4ad866b07020a944b0402b808e031406080ab005604044b3402b808e03141b980ef128a00a401589510072257c04f8417082a104c0a082dd0a120b4c23389610d76101c3388965057a23444ae40ef808e00e44af802b12a2105420980c5018202ac07786a90202259c0a082dd0a12119a080c019004224ec08040ef808e030405580190042031449d80ef12ce040615c83610a5237144748573091103be3468047018a0dcc4a280290056254401c895f013e0d940a082dd05a60eb44b040bf81e22e3201cc047127600e405f8960818f040c4a640538052251201cc2e90056254402383650832105c4718bad0262252c060801901422514014805312ae0a441e98967129e0b7c01c8091127e025c03286f280a7006420a841300a6259c0a88937129a253c077819b0342023c49f4053928a252c1b386bd0c2a36ca015c02b05d204044ab88e3042a04c40a68967129a014c4b083670d7a18bc0814053808e24ec02980c7120223ac4b4405384c20854090814d12ce253c029894c8203054c080411f86ca0eb2036cc3712b900ae023802b12c20bac12780170242259c0a6894f129a0314029c413059618d433b402b850e255c4af83650832105416d806d0242005c4a7813102aa053401c8967129a0d9c01586bb0d821a7c029863711e6026408e893d127e066c5d3406d85b6011c20b841505da0b844b3895d06ce1aec33883bf0579011e108894f06d2256c03681310272011c4b3406d928a00a41b4895b192208444a78039041a25840fc83650832105408f86370c7e01b40a7810112be0b6c67c85f7127a026465f893e82030ba4471406d83f2106420a8211129e047c31c862f06d2256c648820d12c2104c4a6810102f606fc16d82df12be259c10a815712a201b40bf893c837f07e420c84150422253c08f86390c5e104c4a6810119221904360863f128a00a41b4895b00720d942fb829112ce119c0df8376820710642098102870705540234381882e104c4654211842232421b3c415082615f40a182df08d10b4e1c5895d00760d9416582d30cf1083649d838106ce0834648438186d2256a1bbc951050f0a1c4b44369928a07e41b28419082e10542098c910422253c05c86130c3218dc336811f00a20a8a165c417082a0dcc1c5895d05a60af2152c41708260a8c152807b11ea0b2c16c830912be25744b38351071608841dd436586ca0a244b4436592ae033c4a2421f8b56087c473435d84e20bd2084c26f02110d262f384750b25088e1f783df0446149c36b433f844221da007c00f19910c161ae81eb0a9109b61f48066800b0d7c1eb800481f3152c1d380f88427152c49241978d6e1b7a07cc3eb0dad01ce1ac8449166a1074039819901f105a61ed830480ff05a40cb4057803a006403f805683b7076c486821303e106ee2bb891082eb178436841098b56326c654826d0f5e05d427381ba800b00140844327800a13c2192c00509050c0e00283028477001411d430b800a234a0e9c00503a50bd6002864a859f001423d42c7800a0c9a15cc0050b310ac600285dc85330014245420b800a082a148c0050a890986002891284a700146b6424f800a1b2211bc00509c108860028b4c806700140194203800a10ba0f3c00505e907060028930834b001431e4199800a24b20c2c0050e610606002836482e70014495411b800a24a202ec00503cd015e002872480ab00143554047800a2d5a021c0050a8d01060028668807f0014242403d800a0e7a012c0050049005e002805c802b241c002c03f002e05cc0338221002a178c01e800500821cb2002c17300161df400b8173002a0014101803f0b8a010c2f383fb03822c62020c03d00ce0f6c0028337002e0d542ad86c30d42103a01ec03f0e3d005601f80170b8a011c00b803f007a1dbc2a880150ee2152c3b48005066e1d9c1f483db1886103a01ec017007a05cc3ba83f30b8a00fc0028901066e015c1a7875b07f60bec11b8ba500821e2a01ec173023600543d1801707da156c01f81850efe14942a787950016219468d803d0e9e1c3402a4173807e005c2e280468237) (q (ReplayFast.packedGroup 6 0x7bc0ea81d310fd00fe15682cf1c1d00e614285a4806b121c5b685bd01e9006601c80450082072c00c803f03f20a14140828b15a2033c025858f14a600d430581f30c3611c432b8b0b028608c2025c285008a072c0e380f48073011402081cb003200fc14282810516013c01c82eb0ea209845688b0315ea2bf4067804a809f01140e58019007e0a14140828b049e08541c1823501fe2c0c57a8afd009702e430c866d041e2c22022c01903f20a14140828b008a051c2c78034808b0064142828105162b4200cc1f9050a0a0414580450096013c0018051175a030400c80ab011e09545438a67138a09140d387c480a30a2c1408285008a012c027889b148d01360fc804c809f07e43328b731a9e2f5c026c5ef01d1012e0e681f9050a0a0414581f118d614f448e8046808b0a14635828b050a0114025846116dd012e02281cd03f2011e0058880808b07fc0fc828505020a2c0a3858f08a500fe0fc803f050a163a01fc2810516289c14589f3050a0a2c345401583fa005201ac03514a500e65688b050afa2c2a01ac201152500a62ef8cf2804f0f6c0dc40218c6217a200aca8d03fa293c1008aca80130bcc0a54003804e00545758003149600d41bd8ae706e60024026804b143e032404c809715d22aa41718b7d1b7200fc10a8507086a336c5798e0708d500260018a4b143e028c06480b5002a2bac0018a4b006a0dec573837300122ba416d8a1f019200a401b896b0c32110c0108ac700f204dc09f814314e22a245548af301e2111c0948217008e0b240d584ba8043000c5258037143e00a4064801515d6002457482db0c32110c309861f006a0dec5738373050a00340a0813515e62a244448b7e801300240108ae705c6005457580031496287c05180c906960c2401a8373074a30dc1608ae5051e33f2010c01515d6000c525837b0069002601a801515d6000c5258a1f0146032401b837306f62b9c05a86190042356c00440218006292c50f80a3019202d430e868f002a2bac1bd8ae700a20ec46a881f9044e2b1c142800d026a050409d8a8915e602fc53840158006292c0228af1002a2ba450f8d9b1abe184c30c837306fa187c5738d5305ca07e41dd8039158e16241008020808b005457480031496287c05180c9008a013c61180eb138e267c1498aee809f01140018a4b143e028c06480b50c2618ac6af837314d203b45d389c7183a0492022c19b0006292c50f80a3019202d4309860d008a03ac4cf888500bd01160018a4b143e028c06480b50c2618340cd801515d229a402289c7197e03b2022c0991ab100e60018a4b143e03240148037007e16440068af3013e0b74447401585de287c0018a4b094e005456382ef0006292c50f84a70072157c54440398af62b1c00b8a1f028a06f45384035943e000c6af8a4a80432dfc5444009986e2b92001c02118da25ac010838d06520304010800315e2002407584eb01ba1132004caef133e00841c58ae706e6000c57880ed006a1e0c66b8ae9080a002201ac02107162b9c0018af100ce304c20289c715d20cc466082ef06120d042698350804325ac0ed80c4800701bc00183891ace243c00f80ab043a100a001c061071e000c010899f012a026c4e38aa917f606c414083d511621002010c003004200d45734021997e35fc4e38021013201b201ac03915ca01bc5638061000629a450f80a515d62bbc01a8aa901a602a44ef842315d2062c10a8a711c0e06f201cc06f158e01840018a69143e02945758035155236cc30e868f12d600e457488bf013236c44e38af305da013a01cc31d00d214b201aca1f008a01341f08027896a271a001caeb004e267c0308a69143e02940378ac701a6000c573803b05a235c409f813d00a62aa45388ae5016e062a001c06114d202940378ac701a632fc01c80031ae204c40a1823515e5009e0378ac715d6034c0308a69004e2b9c1c880391afe00840508a1f199a2ba401a830d15ca01940298d70804f01bc5638aeb01a60b44013803b00c6110c30c806114d2333c50f406380c229a4031806f158e04fc0a1805315522bcc03d821515d101860378ac719462eb46bc8373072207e4575889f143e2b9c014803b05a203ac4cf8c13138e025403089430262050c00b82f115e501865778aeb15d222fc1878061068d01ee0e18ae480a72b1c09e805314e101be4b5839280730b6c01c806d999a2ba2029cac712d604dc09f814315122aa40298af280cb00ec61b8ae680c30cb402fcc13138d014e6898186808f0634215873880730b4416b8ae7052a2b9201ac633199d00c600a83ba8057008c2ea400f805625244a280a3001e258402380bd0c4200ac4a480fb1289003e01a893f0062256c00782e9127601ba01ac417083200ac4a489450146014c01b8039127a01842f686210c1e17ac02f895d001e0d9403286d51aa6221415a81f9033600d40988117129e049c691801b129a03bc09e89510616255a032c02b129225140518053006e00e449e8061012a01ea02fc039127a00ac4a489450146014c018895b006e106420b829505420dcc02f893f00c21de202fc0650062256c14a8039127a003c15083731b9e0c2402f4065807224f4007803112b624ec04d80951b9e254449f83190d1206b4470405f928a00ac4a486d50c42180c15d808c807300c44ad81af001f) (ReplayFast.packedGroup 6 0x206c0a9807d00ce03fc09e882b0852043a0a9c07d0b5603fc2a7854b1042209c0ee891f1036002c4128203123611e4707882b100e30dc37b882309da229c087c11b103901f6649807d024a20aa03ec14f0f921f7407f815300fa153c2a58821104e080c321407d8fe6076403380ff021e09941ed83df00fa207440384c506b2300c41041538fe603fc12e87b1001620942f0804e829f09dc2818030824b002c41285c502a6090c28d823f029e00642f387c909fa08842cd81250a45054e00588250fba03fc3f986ad00da172441387070a9617c40a9811b103a0f6c033415381fe322462a87b1126a20820a7c06d0c8505365248ac503fe2b8a02ec05d16a9052e34c870102d1051e2f884a080eb020c03f8075007904ae1fe815b0801044663481111a3e0aa40b682b0824b0d3466b407b87b61f32018c0310bc2009e45d80270ada0bd40138cdf07c615b449280670b4e002c07488250a9601ec69c835911861b5c4098549017b2cd4072804280f703a43ff8cdf07c6019c1fe884107b601ec1a188130bea1a8c207407b86ae209460180e900ce0f6c1ab856d10ae104c2628c550dfa198c3e88c7705ce0dac0fb8ce5031d009e013856f1a720bd42b7892500ce169c00588db0fd203a4412884110be1ffc0eb81df1272152c1ed807b04ba1eec04a810b036e04ac39a87d080f7217c07487e9021e057c3e887bb021604ac39a402780ce009c06f85d902360ff2013c925024a152c2ce858100f6009c3f488251082217c41987ff03b202f2013c147106220b4013881a828f051c3ee8823103a0f6c0fd4147874e13042a5878117ea20fa092c92501d2049408080ef01fe0cf410c87a1074e036c0738333186603ca03dc07b001620ca03dc643074e152c07c814710be2044125807b10a9051e5fa847f102601ec42b40318ba614ec2b7814700821074018414799d6174a0a1c0eb0959050600580e8827f031452940df98d614f413882550a7615bc09f8d4f168612e40bb80df004a05041b682a9197505065fb8030827f09c462e413d84e22e3c2f0802b0e2e0a14020413b832e10fa059c1e1016504162408105086104e612d86eb04ae0954259817703d6078c15f413784c60e5c10f41358806361204fc09f0ae901d603a80ec826713ec104412985e6005a02fc05f17f1008602f802080a3017c028412780be222a092c05f0321048602f83dc823f017c1bc411d80be242208bc05f0e09044e02f869a821b017c485410380be17a2080c05f106d03fe02f882881f7017c3ea40f780be1fb2079c05f108903c602f880281df017c43140e980be219a073c05f102d037602f87be81b7017c42d40d980be30aa069c03d06dd031e02f886e8183104c24840ab8a7a162c0f8409795f6025c4e5833115ed02861fa80a1018e02ac06040cf867213cc11140c78cea31b2060c3f5000a21b2055c827067213cc05540a187ea0c6c05082af102900161fc8004814316a41fa83570636107469083111b460f541f180a101aa039407380c10e66002c02188c9052e219446c80db049a1c4447e88a28183010c47c40a18c46343a027c4fb1bbe013c18b80a0817f340411740bd86aa155420a868706fd02ee062856b121901ee17f807a816b02d443540b9846602f205bc08301d902861788016800b15bc1b18004812b1eec0f3885680d302840344015812a0bf400a8896814f16446e84087814e02ea02fcc930cfa134c05b85c5016a0f0405b84d3016a017c01785ba80bf002c05c84d909a6231418088df016a15342e184bd094a13645af8b3f09a602dc1ac8d0f083a0dbc1d1888d053e021c06c86a700461c2c3848cbb0d621a7429e842500be1154225885e817302fc5af80b709a6171405a800b118a116c1ec85c109b20a2405c40bf967e134c05f800b11ad02fe59f80b709a602d4017800b118d001e0648006817b09cc02040b78bb602dc18484d300162d7c26c8c930b82235405e80f503ee07c40a28bc11ad61694141833b084d02f614485c0817303d40fb81450b4a0a0c00a40b7967e176c00584d311ed02d62f1892e81572d7411140a9860e03ca052c4cf167900ae63580a50a26145c0ee88e504fe08f45c78c7d1a9e05dc0ee81f501be00ac01240a583ba028c6288b8f1a9e01041d084ab046e005c1748db503e9028e13e8c6a8143068c4da819f137900ae0158db4813f0884291409d84c6010204cc35711fd025e197832b139102561618112811b32fc0d9408585020c4a03dcc0717860bc41a7407991f604242bc406f8ab60d5436186f50b72123c249865880db08ec2f3823f003201041038065033609ec0ee833f04b101a65478aad0342273a032c22109f600642f3834d17da09f400c85e70a46335c2cd40058b520012031c4ff01ed018604182c680bf153426d4053828a221a027c4fb02e901162d583048083006414640398772005a01ac4d5063d006614580390b4e00642b884eb006a24341c781ba806b006401c828505020a2c2df822c80330a141458035008200643f640418516010402280030032013a022c01903a216ea01ccc930516170402080390516000c00c8285050201140e380518fda013e2e787d8808b051c022804b81d21f6413487c2808b2b445298a93019604dc11586510c2a182c5134041850a0a041458d4f04de31445c781dd0742)))) (q (q (ReplayFast.packedGroup 6 0x1fa40b287d0803703a4002806707b6005400f80250dfa1bd4348802310d2006c40984cb17362f3406a8535006e1ffc123845f1926139401382770fa21b6c022403784e2306c01b401b800a03a400d88570826131401c84b30a061f4402282fb0cc60f343ff80d504e2095a01cc56f0b4e00141de80e9006e1ffc12e87bb09c602c405b403784e20212012c00501d2128460580248053006c409402381d200141ed869116720f2c0458bcb01aa0914131885f02721ffa00fc015000a03a42a5854f10ca215c1da823f0036320c237881310d21cdc42f4015800a03a4419806707ca0f6c00a87ff003e21a4214806f0a9e097404a401f9066019c00a87ff01d200141ed83e506aa007c432855517e2204c00d8c9310ae159c3f4401f8bbe08fc014832712650056033883301d2001401688690852322c1094005908200141ac8c610ffe00540748841000a2cd406a835910ca152c01181d901561eec2c2808309c601fc02e400580ce00544328005003e204a016c0df06b9005600a811b1081005600a88410bbe159400286dd047e00042cf40158ffe21a4033802303b207e44408841000a04d406a839517aa1c1c5a28251005a005439e402d804600141ca8bd50e0e17c40f38403108203a467688131166215a002c8410236008c1af839d000a00b201ac35f0b520dac05e8622805b07e40bc40259026006c42b402399261fa200fc0e9106603e4022401d81aa02aa00dc533180e0544157812906e10056137835911322cdc072817308061172009c5e117c500263e0878d00c5001e026804a8003014c20180350776001c01c8041002e04c42bd80530032016c16280130176000450e8ac51492053436780bf1b35000602980350776005c00485e71ad6016c1628309026215ec01c8019000e00045098a23141627bc01681ff045e193c328861f0c0600544c680eb010e27da000c053006a0eec00b80090bce35ac02d82c506121634098857b00720064003825f159a290c5518adf1b36184c30c862b0c0e19b400a899d01d614645328ad301ae0b64000401581361952009c953128e05bc4ac4009806a005c25a80390032004c0d983bb02460022009c035002e001c05684b50036014c01a83bb002e00fc02d82c50032011c2bd8039000e01a400f821b0082161c2c68023007a225461b801501da004c05781210416038c00580371151005601a83bb000e00e4029803f002e016c16284b5003e01042c3858d0032006c0348023007a225461b8451008e14140ac80eb00d60624012821b003a02040908014807b086c2a488cf06b600f41608451002a04840408320804704dc4b6401f800e02ec06285411971006e00d8091006a00e41dd8007003e030c0f2802300a600fc1608d4f008a002c01b405b862206045e984a9020900fe02984028027268c5838abd15ba296c516801315d900d60298039000e0ee401a8103008100d61dc82e505d60bbc179805b00a600e400c80070962144401f80931b1e095c1ff82c5011a32fc449803517b23674457812d11de01a43168121097e1a12049c03f00320bcc177851100b6001c075808d8a1e03d2029c0530072001c05383ba80a70bac00380528073001c01c83bb05d6014e44a81f0808f179c04f4039800e0a0c19385888013001c00481f700a605143a840378c2e0a0c2f38881012d00b606580c91425001e00382ef0331001e11980c100720eec1758289008e00dc05980190a4609f4112800b000e1b4c44982f4800f0eec175802d0032003406380068073090401c4047801609f41448bd7006e02cc00c8523012608cc63788ad0fa100de0608019051202cc13e803717ae09e448e853d0aca0eec28082eb053a1e24046403780320a2400680c10166148c13e823f07760bac01680b90336001c1378046800f04fc5818b0b144e00dc003408d811a07d2063c0190a460e8c25b886510d203a427a854b0b05030611e83b3002d02360da8107011a06546da801b012102ce0ab8128804b00f405980d3053203b420e8025054e36fa031c063018d028e01580190e2e028c5c740ab84ba21f204ec11b01e5017e04e805f001602ac19280e8813b08fc020405f990e017c63c8063018e040403383ed013a08e406280f704ce09ac07880fb0c9205244b7811b07fd027604e805f98f203bc11f839b0202018c063859b08aa017c060855880bf018c02f80c681831c2c35c86e90089029e2ef8040810b042401340638282018c06883fd0109018e06880f3027a03c404280451c1603dc2b78d9904c618ec07d816109ee01941ab80b50aae178409582fb0b4213ec02780dd014e19740b280c101b6104c26486c70d6a37540778063070a0daa060c16109a22d2428e80ef08aa107c0c181a8814f03ec27b86b90d66036c2688b490a3a03bc06c8e14810b019c6d480b5010a0e9c07f40859b5202d409e80f101a203cc03384fb021e03dc0ec80a701b60acc08080c101ce130c04282ab03321182053c2b30202134406880f300ce13ec1b983e50bc2130c0428b290a3a14f405381f0821f141c08b40ff85660402068c06501a101f6692883c808b002c08780ff0ad2209403e85ab0f5e247c02281e9027a0d242f3829b0606100207fc0ff00ce055440e83db104e20940a9807d027a20ac226855116820354654812482ab046c03e410f904a) (ReplayFast.packedGroup 6 0x59c63b819300fe217440c80fd00ee131445982f908ca1bf422a867b062a0082006c067002e0054000884707b6002c001805b10da152c46087ef03b21674655800f0df61bd437f85fd0d3a17cc1a9800d078a2efc043400d80ce005c00a8001108e0f6c005800300b621b465586f50fde07645b48691089a31ea001c2430002002c00c801500ce005c00180090096312c02b807510320f7c0068e1f00920edc42e84550e05003600180090096006400687d704f6022c04786828003002c00b803d002615b403d80110002013c001825d0f510046033802d0016004c2b6807b007a00640358053002e1fec02787ad00220f6c08e80730fed0046001800d02fa014c2328455068a020401a82e3069500060b0800b002600f400c806b0ba2014c00b804f000616c412e87b7082600041918011008a1ecc23b8c54800300041fe40138016014c032803d002e007c02e8c05064601141f1801100261f4c421815d009e1ef2009c00b003e00440098263007a008c01680170a9600943fe81d91106013c3dc401180a600f41918019023e020404c835706d6010c18b8010804b002c011803d003e30140298323008a004c13180170a96019c00c800d00ba0f8c2ab8025004e046401e85431535009e0168015002e1f143e3802903b2220c03787a8804b13bc20a854b0b3a132c1ef8c7305ee1b5c37e86fb09460ea41d5867b0cfe1a743138b61039e0cd404d803b033a143200fc0230016014c0168067002e1674022814f0062098c012801f099631cc17b80f90dfa1fd441887530f95007e022814f00a600c413180250aae006401e800d005a169c00b801f0fea1c6c38e883110121f2c0ec84ef008e020408c807108aa33bc70e843d136e081454a86b50112089c11482b70492071200fc0170a96014c01e8019074e007c40887c708fe22d440786b9007e1bb44398036803f0fac1d380170a96014c01e8019008e020400f8455066e1b940e486ee804b01940168017100220d443087d3116a158435a813b0492205403787bc8047002c03387e7004a1f7c0118044804b002c0338053007a005c02e8c05064601141f187c30fc20f6c0ae804f0f55008e00b80650fd6152c029803d003203e43ed88ab0101005600580270032008c01285c500ce005c0178733007223043f580150a960444121801700a2018c3d540158e6600e42e288c10486005c3f284c50a9e0054028805e802b005c39987e50a9e16a400a87db0152011201cc23f00b60e6a017c0250003000468740278046009400b802f004e02844664023804a046c0138067004a00e400b8d0f00460e8c3f880cf008900e601285c500721abc08e40399002019c3fa83a707da005c2a58c930fb215740b140258072324c01287e1005e009c4214025804a00e46498027019a005c2e2824304ba009c45c81e71182019c1ed826d00821fac3f2854b098a2d0412288a48083005c0178bd510b2051c38340398072009e11f800b03e2016c29e80410736009a01ccc9300ce01543fb87e10016210c137802b0f9a00e4416804d11e220fa026c01704de1f342e487070be231cc40581dd078601f43264039802e172438385f118e6202c02387090d3a152c00c86e508aa00e4026804507ee20fa02ac067002e0f6c136806900aa20043cf87f480ab005c1ed85c5118209bc02a80d516821a4c2a5874a80ab005c2e288c10122002c01581dd003231f46838259010a023413f81ef0e72016402a807880d31714460801700d2020c048cc1f18a2035413186928107005c1ed800b0b8a2304478808317620112041c02b04de077400c801707b617145a080d518fa09641318085093e115426688790f5101a600b80690f5a133448c804480d3006400b81110ff6131448c87f280c300640304063899a017a012c017004a019a02fc8a10089005e6498016803706140344017802e006c005805e802f002c00c801701ce090c07b8063022600ac04180db00b2301c2ca80ee8107002c0158243022603dc00b80e701061c2434e870b0d72017c05a8047003215346ea80ef009a23c401c810108aa1b94033408380c615742e480fb02e2020c02285fb01e5005e03180f704de03ec135809101ba046c184806301e6047c08680168123018c07b826f01f609ac2ae8dfd0e0e2ebc0b5804500c6019c1f781dd04b203542d7809c80bf016c02f400581460012009c0130009007e00f8004809f013c002402b80560012032c065000901b6036800480e701cc002408d8e2e0012045c12f0009021e43d8004810b144400240838c8a0012040c34d00090126024800480ff1b84002407b8c76001202cc059000901d60e0800480df0694002406b96920012034c8fd00090176696800480b7179c002405389f60012026c4f90009012e26b8004808f1354002403f89a2001201ec5e1000900e628f8004806f147400240358a460012014c06700f6018a013c27d0002165a011c03519d9007e2f081328037049c031401785f213d42e68707175e0f2429a85310149005608584e3016e00640a1801700ea1072002c067000a0ef43c380e9000a019c00d8015003e008c43480258db20112011c023005a1ffa011c0e9000a0f6c2db86f50d221bf40a586610046011408a8535004a1f4428185a71206009a012c00501d20dd43318857099600a2011c27504ee)) (q (ReplayFast.packedGroup 3 0x2143e0845510ea3222001c01500021fbc0058067002e090c0ec800300b621b42a580090fae001c006884707b6220c3e081e710ba104c2628c550dfa198c022400d802e152c0ec801500ce003c06a80e10d7e02ac33087c10e02018463988188013005c00a80010016000c02d886d0a961fbc0ec8019001216a4006800f01aa038405587c11896006a007c3591a1e36146c78135070e00ca006c0170952012c6c7801d0f81002600080150016000c02d801710da152c3f781d90032019c42383db0012012c01f87c11106098c0da8b87051207da004c067002e0054000884707b6090c005800300b60064006800903ce) (q (ReplayFast.packedGroup 1 0x4001880502360054000800b0006201413787d700da23044238067002e0f6c00a8005002e09bc3eb806d10da152c01581dd003231ac34b822511ca) (ReplayFast.packedGroup 0 0xc93002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18853 : (runProg 6 (evenMask 217) (s18853,get4 s18853 0) p18853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h90 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u96 (R u90 (R u78 Z1538 78) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s18853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4976 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1349,(R Z7107 u74 74),Z1349,Z1349⟩,(R (R (R Z2451 u79 79) u103 103) u112 112),Z3372⟩,⟨⟨(R u78 Z263 78),(R Z5140 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z7582,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2707,Z3690⟩,⟨⟨Z887,(R (R Z5725 u103 103) u112 112),Z887,Z887⟩,⟨(R u117 Z1907 117),Z7784,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2845 117),Z3879⟩,⟨⟨Z1090,(R Z6713 u74 74),Z1090,Z1090⟩,Z2216,(R Z3074 u64 64),Z4642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1391,(R Z7139 u74 74),Z1391,Z1391⟩,(R u121 (R u117 Z2551 117) 121),Z3424⟩,⟨⟨Z387,Z5252,Z387,Z387⟩,⟨(R Z1734 u42 42),Z7637,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2735 53),Z3758⟩,⟨⟨Z942,(R Z5819 u112 112),Z942,Z942⟩,⟨(R Z1972 u110 110),(R (R Z7839 u64 64) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2909,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z1135,(R Z6873 u64 64),Z1135,Z1135⟩,Z2241,(R u57 (R u53 Z3122 53) 57),Z4720⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5032 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1438 96),(R Z7244 u110 110),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2645,Z3506⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5301,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1813 u103 103),(R Z7686 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2755 53),Z3799⟩,⟨⟨(R u4 Z989 4),(R Z6098 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2042,(R u121 Z2941 121),Z4232⟩,⟨⟨(R Z1203 u32 32),(R Z6981 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2302,(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R Z4920 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5048 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z7292 u64 64),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,Z2678,Z3596⟩,⟨⟨(R u78 Z632 78),(R Z5662 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1848 68),(R Z7732 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2788 117),Z3841⟩,⟨⟨(R u53 Z1038 53),(R Z6549 u94 94),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 Z2125 121),(R u57 Z3014 57),(R Z4544 u103 103)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z7035 u64 64),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2370 u14 14) u42 42),(R u96 Z3299 96),(R (R Z4958 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4993 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1368,(R (R Z7114 u74 74) u110 110),Z1368,Z1368⟩,Z2465,Z3378⟩,⟨⟨Z291,Z5168,Z291,Z291⟩,⟨(R u96 (R u80 Z1651 80) 96),(R (R Z7596 u64 64) u94 94),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,Z2716,Z3726⟩,⟨⟨(R u90 Z899 90),(R (R Z5734 u103 103) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,(R (R Z7793 u64 64) u110 110),Z1924,Z1924⟩,Z2878,Z3883⟩,⟨⟨Z1108,(R Z6736 u74 74),Z1108,Z1108⟩,Z2222,Z3087,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1404,(R (R Z7151 u64 64) u74 74),Z1404,Z1404⟩,Z2585,Z3430⟩,⟨⟨(R u65 Z424 65),(R Z5264 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u106 Z1746 106),(R (R Z7651 u64 64) u94 94),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2740 117),Z3763⟩,⟨⟨Z966,Z5826,Z966,Z966⟩,⟨(R Z1976 u110 110),(R Z7847 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2916 57),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z1151,(R (R Z6900 u64 64) u74 74),Z1151,Z1151⟩,Z2259,(R u121 (R u117 Z3148 117) 121),(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5036 u15 15) u79 79) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1469,(R Z7254 u94 94),Z1469,Z1469⟩,Z2659,Z3550⟩,⟨⟨(R u4 Z548 4),Z5451,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1817 u103 103),Z7699,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2760 53),Z3806⟩,⟨⟨(R u68 Z1004 68),(R Z6193 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2068,(R (R u121 Z2945 121) u122 122),Z4482⟩,⟨⟨Z1212,Z7002,Z1212,Z1212⟩,Z2316,(R Z3233 u64 64),(R (R (R Z4926 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5053 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1568,(R (R Z7361 u64 64) u94 94),Z1568,Z1568⟩,Z2690,Z3620⟩,⟨⟨(R Z651 u79 79),(R Z5687 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1857 68),(R (R Z7758 u64 64) u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2808 53),Z3860⟩,⟨⟨(R u117 Z1056 117),(R (R Z6565 u64 64) u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),(R u121 Z3028 121),(R Z4596 u112 112)⟩,⟨⟨(R u121 Z1279 121),(R (R Z7043 u74 74) u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,(R Z3311 u112 112),(R (R Z4962 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4997 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1375,(R Z7122 u74 74),Z1375,Z1375⟩,(R (R Z2479 u16 16) u64 64),Z3385⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),Z5181,(R (R (R Z329 u72 72) u79 79) u103 103),(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨(R u1 Z1663 1),Z7603,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2722 53),Z3733⟩,⟨⟨(R u90 Z908 90),(R Z5745 u103 103),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1942,(R Z7822 u64 64),Z1942,Z1942⟩,Z2895,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R Z1123 u94 94),Z6752,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2233,Z3098,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5024 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z7221,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R Z2608 u122 122),Z3491⟩,⟨⟨(R u65 Z431 65),(R Z5285 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1761,(R Z7666 u64 64),Z1761,Z1761⟩,(R u117 Z2744 117),Z3780⟩,⟨⟨Z970,(R Z5838 u112 112),Z970,Z970⟩,Z1995,(R u57 Z2921 57),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨Z1165,(R Z6958 u64 64),Z1165,Z1165⟩,(R Z2268 u42 42),Z3178,(R (R (R Z4910 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1473,Z7263,Z1473,Z1473⟩,Z2663,Z3582⟩,⟨⟨(R u4 Z561 4),(R Z5490 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1827 4),(R Z7704 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2780 117),Z3828⟩,⟨⟨(R u68 Z1012 68),(R Z6453 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2082 u72 72) u112 112),(R u57 Z3000 57),Z4505⟩,⟨⟨(R u96 Z1223 96),(R Z7008 u64 64),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R Z2344 u110 110),Z3258,(R (R Z4933 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5069,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1583 96),(R (R Z7530 u64 64) u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2695,Z3642⟩,⟨⟨(R u65 Z840 65),Z5694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R (R Z7767 u64 64) u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2819 53),Z3866⟩,⟨⟨(R u117 Z1064 117),Z6664,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R u121 Z3038 121),Z4616⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7051 u74 74),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,Z2412,Z3331,(R (R Z4967 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5001 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1387,(R (R Z7131 u74 74) u94 94),Z1387,Z1387⟩,(R u57 (R u53 Z2525 53) 57),Z3417⟩,⟨⟨(R u4 Z341 4),Z5221,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1698 65),(R Z7622 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3741⟩,⟨⟨Z935,(R Z5789 u112 112),Z935,Z935⟩,⟨Z1951,(R Z7831 u64 64),Z1951,Z1951⟩,Z2904,(R (R (R Z4080 u15 15) u79 79) u103 103)⟩,⟨⟨(R Z1128 u94 94),(R Z6828 u64 64),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2237,(R Z3102 u122 122),Z4700⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5028 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1427 96),Z7227,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2633,Z3500⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z5290,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1782,(R Z7677 u64 64),Z1782,Z1782⟩,(R u117 Z2751 117),Z3789⟩,⟨⟨(R u4 Z980 4),Z5863,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2032,(R u121 Z2935 121),Z4181⟩,⟨⟨Z1179,Z6976,Z1179,Z1179⟩,(R u106 Z2282 106),(R Z3182 u64 64),(R (R Z4916 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5044 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1498 u94 94),(R Z7282 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2668,Z3589⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5529,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),(R Z7722 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2784 117),Z3835⟩,⟨⟨Z1018,Z6524,Z1018,Z1018⟩,(R u121 (R u106 Z2115 106) 121),(R u57 Z3010 57),(R Z4524 u103 103)⟩,⟨⟨(R u57 Z1248 57),(R Z7023 u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2350,Z3263,(R (R Z4952 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5134,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1597,(R Z7574 u110 110),Z1597,Z1597⟩,Z2703,Z3651⟩,⟨⟨(R u65 Z854 65),Z5706,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),(R Z7778 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2833 117),Z3875⟩,⟨⟨Z1070,Z6680,Z1070,Z1070⟩,Z2196,Z3050,Z4628⟩,⟨⟨Z1341,(R Z7098 u74 74),Z1341,Z1341⟩,Z2439,Z3353,(R (R (R Z4972 u15 15) u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4977 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1358,(R Z7111 u74 74),Z1358,Z1358⟩,(R (R (R Z2452 u79 79) u103 103) u112 112),Z3373⟩,⟨⟨(R u78 Z274 78),(R Z5143 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z7584 u110 110),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,Z2709,Z3691⟩,⟨⟨(R Z888 u26 26),(R Z5728 u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1914 117),(R Z7786 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2847 117),Z3880⟩,⟨⟨Z1091,Z6719,Z1091,Z1091⟩,Z2219,(R Z3075 u64 64),Z4644⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1392,(R Z7142 u74 74),Z1392,Z1392⟩,Z2560,Z3425⟩,⟨⟨(R u1 Z389 1),Z5255,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1736 u42 42),Z7640,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2736 53),Z3759⟩,⟨⟨Z948,(R Z5821 u112 112),Z948,Z948⟩,⟨Z1973,(R Z7841 u64 64),Z1973,Z1973⟩,Z2910,(R (R (R Z4096 u15 15) u79 79) u112 112)⟩,⟨⟨Z1137,(R Z6878 u110 110),Z1137,Z1137⟩,Z2242,(R u57 (R u53 Z3123 53) 57),Z4724⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5033 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1447,Z7245,Z1447,Z1447⟩,Z2646,Z3539⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5308,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1814 u103 103),(R Z7687 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2757 53),Z3800⟩,⟨⟨(R u4 Z990 4),(R Z6100 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2044,(R u121 Z2942 121),(R Z4328 u103 103)⟩,⟨⟨(R Z1207 u32 32),Z6986,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2304,(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5049 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1553,(R Z7342 u64 64),Z1553,Z1553⟩,Z2681,Z3601⟩,⟨⟨(R u78 Z633 78),Z5681,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1851 68),(R Z7738 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2789 117),Z3854⟩,⟨⟨(R u53 Z1041 53),(R (R Z6553 u94 94) u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u121 Z2126 121),(R u57 Z3015 57),(R Z4548 u103 103)⟩,⟨⟨(R u121 Z1274 121),(R Z7036 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,(R u96 Z3303 96),(R (R (R Z4959 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4994 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1369,(R Z7115 u74 74),Z1369,Z1369⟩,(R Z2475 u64 64),Z3380⟩,⟨⟨(R Z302 u15 15),(R Z5172 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z7599,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,Z2717,Z3727⟩,⟨⟨(R u90 Z901 90),(R (R Z5736 u103 103) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1935,(R Z7796 u64 64),Z1935,Z1935⟩,(R Z2880 u64 64),Z3884⟩,⟨⟨Z1114,(R Z6742 u74 74),Z1114,Z1114⟩,Z2224,Z3088,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z7162 u64 64) u74 74),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,Z2599,Z3441⟩,⟨⟨(R u65 Z427 65),(R Z5265 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u106 Z1749 106),(R Z7656 u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2741 117),Z3775⟩,⟨⟨Z967,Z5830,Z967,Z967⟩,⟨Z1982,(R Z7848 u64 64),Z1982,Z1982⟩,(R u57 Z2917 57),(R (R Z4112 u15 15) u79 79)⟩,⟨⟨Z1156,Z6905,Z1156,Z1156⟩,Z2261,(R u121 (R u117 Z3149 117) 121),(R (R Z4906 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5037 u15 15) u79 79) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1470,(R (R Z7256 u64 64) u94 94),Z1470,Z1470⟩,Z2660,Z3575⟩,⟨⟨(R u4 Z554 4),(R Z5462 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1818,(R Z7701 u110 110),Z1818,Z1818⟩,(R u53 Z2761 53),Z3823⟩,⟨⟨(R u68 Z1006 68),(R Z6253 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),(R u57 Z2947 57),Z4484⟩,⟨⟨(R u96 Z1213 96),Z7003,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2318,(R Z3234 u64 64),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5054 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1571,(R Z7387 u64 64),Z1571,Z1571⟩,Z2691,Z3633⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5689 u112 112),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u68 Z1859 68),(R (R Z7762 u64 64) u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2809 53),Z3861⟩,⟨⟨(R u117 Z1058 117),(R (R Z6568 u64 64) u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R u121 Z3029 121),Z4600⟩,⟨⟨(R u121 Z1280 121),(R Z7044 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2406,Z3317,(R (R Z4963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4998 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1377,(R Z7125 u74 74),Z1377,Z1377⟩,(R u57 (R u53 Z2512 53) 57),Z3412⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u103 103),Z5185,(R (R (R Z332 u72 72) u79 79) u103 103),(R (R (R Z332 u72 72) u79 79) u103 103)⟩,⟨(R u1 Z1668 1),(R Z7604 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u53 Z2724 53),Z3735⟩,⟨⟨Z913,(R Z5748 u103 103),Z913,Z913⟩,⟨Z1947,Z7824,Z1947,Z1947⟩,Z2899,(R (R Z4064 u15 15) u79 79)⟩,⟨⟨(R Z1124 u94 94),(R Z6805 u64 64),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2234,(R Z3099 u122 122),Z4676⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5025 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z7223 u110 110),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R Z2611 u122 122),Z3493⟩,⟨⟨(R Z436 u74 74),Z5286,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1765,Z7667,Z1765,Z1765⟩,(R u117 Z2745 117),Z3784⟩,⟨⟨(R u4 Z973 4),(R Z5839 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1998,(R u57 Z2922 57),Z4144⟩,⟨⟨Z1176,(R Z6967 u110 110),Z1176,Z1176⟩,(R u106 Z2270 106),(R Z3179 u64 64),(R (R Z4913 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5041 u15 15) u79 79) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1495 u94 94),(R Z7264 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2665,Z3583⟩,⟨⟨(R u4 Z566 4),Z5501,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1828 4),Z7709,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2781 117),Z3829⟩,⟨⟨(R u68 Z1013 68),Z6484,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2083,(R u57 Z3001 57),Z4506⟩,⟨⟨(R u96 Z1226 96),(R Z7015 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2345 u110 110),Z3259,(R (R Z4934 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5090,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1584 96),(R Z7556 u64 64),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2696,Z3644⟩,⟨⟨(R u65 Z843 65),Z5696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R (R Z7768 u64 64) u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2820 53),Z3868⟩,⟨⟨(R u117 Z1065 117),(R Z6669 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2189,(R u121 Z3039 121),Z4620⟩,⟨⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R Z7052 u64 64) u74 74),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,Z2413,Z3337,(R (R (R Z4968 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1388,(R (R Z7132 u74 74) u94 94),Z1388,Z1388⟩,(R u121 (R u117 Z2538 117) 121),Z3418⟩,⟨⟨(R u4 Z346 4),(R Z5224 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1700 65),(R (R Z7629 u64 64) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),Z3746⟩,⟨⟨Z938,Z5795,Z938,Z938⟩,⟨Z1957,(R Z7832 u64 64),Z1957,Z1957⟩,Z2906,(R (R Z4085 u15 15) u79 79)⟩,⟨⟨Z1129,Z6833,Z1129,Z1129⟩,Z2238,(R Z3104 u122 122),Z4704⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5029 u15 15) u79 79) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1429,(R Z7234 u110 110),Z1429,Z1429⟩,Z2634,Z3501⟩,⟨⟨(R Z514 u15 15),(R Z5292 u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1787,(R Z7681 u64 64),Z1787,Z1787⟩,(R u117 Z2752 117),Z3793⟩,⟨⟨(R u4 Z982 4),(R Z5914 u94 94),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2033,(R u121 Z2937 121),Z4188⟩,⟨⟨Z1180,(R Z6978 u110 110),Z1180,Z1180⟩,(R (R Z2293 u76 76) u112 112),Z3183,(R (R Z4917 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5045 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1499,(R Z7287 u110 110),Z1499,Z1499⟩,Z2671,Z3591⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5562,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u4 Z1836 4),(R Z7726 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2785 117),Z3837⟩,⟨⟨Z1023,(R Z6537 u94 94),Z1023,Z1023⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z3011 57),(R (R Z4528 u103 103) u112 112)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z7026 u64 64),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2351,(R u96 Z3294 96),(R (R Z4954 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z5135,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1605 u79 79),Z7575,(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2704,Z3675⟩,⟨⟨Z859,(R Z5717 u103 103),Z859,Z859⟩,⟨(R u53 Z1885 53),Z7779,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2834 117),Z3876⟩,⟨⟨Z1076,(R Z6692 u110 110),Z1076,Z1076⟩,Z2198,Z3052,Z4632⟩,⟨⟨Z1343,(R Z7101 u74 74),Z1343,Z1343⟩,(R (R Z2448 u103 103) u112 112),Z3355,(R (R Z4973 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4978 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1363,(R Z7112 u74 74),Z1363,Z1363⟩,Z2456,Z3375⟩,⟨⟨(R Z277 u72 72),(R Z5146 u103 103),(R Z277 u72 72),(R Z277 u72 72)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z7586,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,Z2710,Z3719⟩,⟨⟨Z894,(R Z5730 u103 103),Z894,Z894⟩,⟨(R u117 Z1917 117),(R Z7790 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2857 u103 103),Z3881⟩,⟨⟨Z1093,(R Z6730 u64 64),Z1093,Z1093⟩,Z2220,(R Z3077 u64 64),Z4648⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,(R Z7143 u74 74),Z1394,Z1394⟩,Z2581,Z3427⟩,⟨⟨(R u1 Z392 1),Z5256,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1737 u42 42),Z7641,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u117 Z2737 117),Z3760⟩,⟨⟨Z961,(R Z5822 u112 112),Z961,Z961⟩,⟨(R Z1974 u110 110),(R Z7842 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2911,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨Z1143,(R Z6883 u64 64),Z1143,Z1143⟩,Z2247,(R u121 (R u117 Z3136 117) 121),Z4728⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5034 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1450,Z7246,Z1450,Z1450⟩,Z2648,Z3546⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5427,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1815,(R Z7694 u94 94),Z1815,Z1815⟩,(R u53 Z2758 53),Z3801⟩,⟨⟨(R u68 Z999 68),(R (R Z6129 u74 74) u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2047,(R u121 Z2943 121),(R Z4344 u112 112)⟩,⟨⟨(R Z1208 u32 32),(R Z6991 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2308,Z3211,(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5051 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1564,Z7350,Z1564,Z1564⟩,Z2684,Z3603⟩,⟨⟨(R u78 Z634 78),Z5683,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1853 68),(R (R Z7747 u64 64) u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2806,Z3858⟩,⟨⟨(R u53 Z1043 53),(R Z6557 u94 94),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u121 Z2128 121),(R u121 Z3026 121),(R Z4552 u103 103)⟩,⟨⟨(R u121 Z1276 121),(R Z7040 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,(R u96 Z3305 96),(R (R Z4960 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4995 u15 15) u79 79) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1370,(R Z7116 u74 74),Z1370,Z1370⟩,(R (R Z2477 u16 16) u64 64),Z3382⟩,⟨⟨(R Z303 u15 15),(R Z5174 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z7601 u110 110),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,Z2718,Z3729⟩,⟨⟨Z903,(R (R Z5737 u103 103) u112 112),Z903,Z903⟩,⟨Z1937,(R Z7817 u64 64),Z1937,Z1937⟩,(R Z2881 u64 64),Z3885⟩,⟨⟨Z1115,(R Z6745 u74 74),Z1115,Z1115⟩,Z2225,Z3095,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5021 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1418 u26 26),(R (R Z7167 u74 74) u110 110),(R Z1418 u26 26),(R Z1418 u26 26)⟩,Z2602,Z3488⟩,⟨⟨(R u65 Z428 65),(R Z5266 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u106 Z1752 106),Z7657,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2742 117),Z3776⟩,⟨⟨Z968,Z5833,Z968,Z968⟩,⟨Z1984,(R (R Z7851 u64 64) u110 110),Z1984,Z1984⟩,(R u57 Z2918 57),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z1158,(R Z6916 u64 64),Z1158,Z1158⟩,(R Z2264 u42 42),Z3158,(R (R Z4907 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5038 u15 15) u79 79) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1471,Z7259,Z1471,Z1471⟩,Z2661,Z3577⟩,⟨⟨(R u4 Z555 4),Z5476,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1822 4),Z7702,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2762 53),Z3826⟩,⟨⟨(R u68 Z1008 68),(R Z6361 u94 94),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),(R u57 Z2948 57),Z4496⟩,⟨⟨(R u96 Z1217 96),(R Z7005 u110 110),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2319,(R Z3235 u64 64),(R (R Z4929 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5055 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1580 96),(R Z7397 u64 64),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2693,Z3637⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R Z5692 u112 112),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨(R u68 Z1860 68),(R (R Z7763 u94 94) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53),Z3862⟩,⟨⟨(R u117 Z1059 117),Z6592,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R u121 Z3036 121),Z4604⟩,⟨⟨(R u90 Z1316 90),(R Z7047 u74 74),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2407,Z3319,(R (R Z4964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4999 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1381,(R Z7126 u74 74),Z1381,Z1381⟩,(R u57 (R u53 Z2518 53) 57),Z3413⟩,⟨⟨(R u4 Z335 4),Z5188,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u65 Z1689 65),(R Z7617 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2725 53),Z3738⟩,⟨⟨Z917,(R Z5749 u103 103),Z917,Z917⟩,⟨Z1948,(R Z7827 u110 110),Z1948,Z1948⟩,Z2901,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R Z1126 u94 94),Z6823,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2235,(R Z3100 u122 122),Z4684⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5026 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u90 Z1424 90),Z7225,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2613,Z3495⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5287,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1770,(R Z7672 u64 64),Z1770,Z1770⟩,(R u117 Z2747 117),Z3786⟩,⟨⟨(R u4 Z976 4),(R Z5841 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2001,(R u57 Z2926 57),(R Z4148 u103 103)⟩,⟨⟨Z1177,Z6968,Z1177,Z1177⟩,(R u106 Z2271 106),(R Z3180 u64 64),(R (R (R Z4914 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5042 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1496 u94 94),(R Z7277 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2666,Z3585⟩,⟨⟨Z599,Z5505,Z599,Z599⟩,⟨(R u4 Z1831 4),(R Z7717 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2782 117),Z3830⟩,⟨⟨(R u68 Z1015 68),(R Z6492 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u57 Z2095 57),(R u57 Z3002 57),Z4508⟩,⟨⟨(R Z1231 u72 72),(R Z7018 u110 110),(R Z1231 u72 72),(R Z1231 u72 72)⟩,(R Z2346 u110 110),Z3260,(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5130,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1586 96),(R Z7566 u64 64),(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2697,Z3645⟩,⟨⟨(R u65 Z845 65),Z5703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z7775 u64 64),Z1871,Z1871⟩,(R u53 Z2821 53),Z3873⟩,⟨⟨(R u117 Z1067 117),(R Z6672 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2191,(R u121 Z3040 121),(R Z4624 u112 112)⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7062 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,Z2415,Z3341,(R (R Z4970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1389,(R (R Z7134 u74 74) u94 94),Z1389,Z1389⟩,(R u121 (R u117 Z2544 117) 121),Z3420⟩,⟨⟨(R u4 Z347 4),Z5250,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1706,(R Z7631 u64 64),Z1706,Z1706⟩,(R u53 Z2731 53),Z3749⟩,⟨⟨Z940,(R Z5801 u112 112),Z940,Z940⟩,⟨Z1963,(R Z7836 u64 64),Z1963,Z1963⟩,Z2907,(R (R Z4087 u15 15) u79 79)⟩,⟨⟨Z1132,Z6836,Z1132,Z1132⟩,Z2239,(R u57 (R u53 Z3110 53) 57),Z4708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5030 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z7237 u64 64),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,Z2635,Z3503⟩,⟨⟨(R Z515 u15 15),(R Z5294 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1789,(R Z7682 u110 110),Z1789,Z1789⟩,Z2753,Z3794⟩,⟨⟨(R u4 Z984 4),(R Z5989 u94 94),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2038,(R u121 Z2938 121),Z4222⟩,⟨⟨Z1182,Z6979,Z1182,Z1182⟩,Z2295,(R (R Z3205 u110 110) u122 122),(R (R Z4918 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R (R Z5046 u15 15) u79 79),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1509,(R (R Z7289 u64 64) u110 110),Z1509,Z1509⟩,Z2672,Z3594⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5568 u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u4 Z1837 4),(R Z7727 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2786 117),Z3839⟩,⟨⟨(R u53 Z1027 53),(R Z6541 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u121 (R u106 Z2119 106) 121),(R u57 Z3012 57),(R Z4532 u103 103)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7030 u64 64),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2356,Z3295,(R (R (R Z4955 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z5136,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z7576,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,Z2705,Z3683⟩,⟨⟨Z864,(R (R Z5718 u103 103) u112 112),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z7781 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2836 117),Z3877⟩,⟨⟨Z1087,(R Z6708 u64 64),Z1087,Z1087⟩,Z2207,Z3072,Z4636⟩,⟨⟨Z1346,(R Z7105 u74 74),Z1346,Z1346⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),Z3357,(R (R Z4974 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1367,(R Z7113 u74 74),Z1367,Z1367⟩,Z2459,Z3376⟩,⟨⟨Z281,Z5166,Z281,Z281⟩,⟨(R u96 Z1650 96),(R Z7587 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2715,Z3722⟩,⟨⟨(R u90 Z895 90),(R Z5731 u103 103),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u103 103),(R Z7791 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2859,Z3882⟩,⟨⟨Z1103,(R Z6731 u74 74),Z1103,Z1103⟩,Z2221,Z3084,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1403,(R (R Z7144 u64 64) u74 74),Z1403,Z1403⟩,Z2582,Z3428⟩,⟨⟨(R u1 Z398 1),(R (R Z5261 u103 103) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u106 Z1743 106),(R Z7642 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2739 117),Z3762⟩,⟨⟨Z964,Z5824,Z964,Z964⟩,⟨(R Z1975 u110 110),(R (R Z7845 u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2914 57),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨Z1146,(R Z6889 u74 74),Z1146,Z1146⟩,Z2248,(R u121 (R u117 Z3142 117) 121),Z4732⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5035 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1455,(R Z7247 u64 64),Z1455,Z1455⟩,Z2649,Z3548⟩,⟨⟨(R Z545 u79 79),Z5450,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1816 u103 103),(R (R Z7696 u64 64) u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2759 53),Z3803⟩,⟨⟨(R u68 Z1002 68),(R Z6160 u74 74),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2052,(R u121 Z2944 121),Z4420⟩,⟨⟨(R u96 Z1210 96),(R (R Z7000 u64 64) u94 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2313,(R Z3232 u64 64),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5052 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1566,(R Z7352 u64 64),Z1566,Z1566⟩,Z2689,Z3613⟩,⟨⟨(R u78 Z635 78),Z5685,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1854 68),(R (R Z7753 u64 64) u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2807 53),Z3859⟩,⟨⟨(R u117 Z1053 117),(R Z6561 u94 94),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2164 106),(R u121 Z3027 121),Z4592⟩,⟨⟨(R u121 Z1277 121),(R Z7041 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2403,(R u96 Z3308 96),(R (R Z4961 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4996 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1374,(R (R Z7117 u64 64) u74 74),Z1374,Z1374⟩,(R (R Z2478 u16 16) u64 64),Z3384⟩,⟨⟨(R (R Z328 u72 72) u79 79),Z5179,(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,⟨Z1659,Z7602,Z1659,Z1659⟩,(R u53 Z2721 53),Z3732⟩,⟨⟨(R u90 Z905 90),(R Z5741 u103 103),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1939,(R Z7819 u110 110),Z1939,Z1939⟩,(R Z2883 u64 64),Z3914⟩,⟨⟨Z1121,(R (R Z6747 u64 64) u74 74),Z1121,Z1121⟩,Z2228,Z3097,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5022 u15 15) u79 79) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1419 u32 32),(R (R Z7172 u64 64) u74 74),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R Z2607 u122 122),Z3489⟩,⟨⟨(R u65 Z430 65),(R Z5267 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1755 106),(R Z7659 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2743 117),Z3778⟩,⟨⟨Z969,Z5834,Z969,Z969⟩,Z1986,(R u57 Z2920 57),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨Z1162,(R Z6931 u64 64),Z1162,Z1162⟩,(R Z2266 u42 42),Z3175,(R (R Z4909 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5039 u15 15) u79 79) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1472,(R Z7261 u110 110),Z1472,Z1472⟩,Z2662,Z3581⟩,⟨⟨(R u4 Z560 4),Z5484,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1825 4),Z7703,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2763 53),Z3827⟩,⟨⟨(R u68 Z1010 68),(R Z6409 u94 94),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),(R u57 Z2951 57),Z4504⟩,⟨⟨Z1221,Z7006,Z1221,Z1221⟩,(R Z2342 u110 110),Z3237,(R (R (R Z4930 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5056 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1581 96),(R Z7511 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2694,Z3641⟩,⟨⟨(R u1 Z814 1),Z5693,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R (R (R Z7765 u64 64) u94 94) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2818 53),Z3863⟩,⟨⟨(R u117 Z1062 117),Z6661,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R u121 Z3037 121),Z4612⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7050 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2409,Z3323,(R (R Z4965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5000 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1384,(R (R Z7127 u64 64) u74 74),Z1384,Z1384⟩,(R u57 (R u53 Z2524 53) 57),Z3415⟩,⟨⟨(R u4 Z340 4),(R Z5211 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1692 65),(R Z7619 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2726 53),Z3739⟩,⟨⟨Z922,(R Z5750 u103 103),Z922,Z922⟩,⟨Z1949,(R (R Z7829 u64 64) u110 110),Z1949,Z1949⟩,Z2902,(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R Z1127 u94 94),Z6827,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2236,(R Z3101 u122 122),Z4692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5027 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1425 96),(R Z7226 u64 64),(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2623,Z3498⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z5288,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1771,Z7676,Z1771,Z1771⟩,(R u117 Z2748 117),Z3787⟩,⟨⟨(R u4 Z978 4),(R Z5849 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2030,(R u57 Z2929 57),Z4168⟩,⟨⟨Z1178,(R Z6970 u64 64),Z1178,Z1178⟩,Z2276,(R Z3181 u64 64),(R (R Z4915 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5043 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1497 u94 94),(R Z7279 u110 110),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2667,Z3586⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5528,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),(R Z7719 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2783 117),Z3833⟩,⟨⟨(R u68 Z1016 68),(R Z6493 u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 (R u106 Z2112 106) 121),(R u57 Z3003 57),Z4512⟩,⟨⟨Z1235,(R Z7021 u64 64),Z1235,Z1235⟩,Z2347,Z3261,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,Z5132,Z228,Z228⟩,⟨(R u96 Z1588 96),Z7567,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2699,Z3649⟩,⟨⟨(R u65 Z851 65),Z5704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),Z7776,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2822 53),Z3874⟩,⟨⟨(R u117 Z1069 117),Z6677,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2194,(R u121 Z3041 121),Z4626⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7065 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2418,Z3351,(R (R Z4971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5005 u15 15) u79 79) u103 103) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1390,(R (R (R Z7136 u64 64) u74 74) u94 94),Z1390,Z1390⟩,(R u121 (R u117 Z2550 117) 121),Z3422⟩,⟨⟨(R u4 Z353 4),(R Z5251 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1712,(R Z7632 u64 64),Z1712,Z1712⟩,(R u53 Z2732 53),Z3756⟩,⟨⟨Z941,(R Z5817 u112 112),Z941,Z941⟩,⟨(R Z1971 u110 110),(R Z7837 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2908,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z1134,(R (R Z6847 u64 64) u94 94),Z1134,Z1134⟩,Z2240,(R u57 (R u53 Z3116 53) 57),Z4718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5031 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z7242,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,Z2639,Z3505⟩,⟨⟨Z517,(R Z5296 u112 112),Z517,Z517⟩,⟨Z1805,(R (R Z7684 u64 64) u110 110),Z1805,Z1805⟩,(R u53 Z2754 53),Z3797⟩,⟨⟨(R u4 Z987 4),(R Z6061 u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2039,(R u121 Z2940 121),Z4224⟩,⟨⟨Z1198,Z6980,Z1198,Z1198⟩,Z2299,(R (R Z3206 u94 94) u122 122),(R (R Z4919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,(R (R Z5047 u15 15) u79 79),Z175,Z175⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z7291 u64 64),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,Z2677,Z3595⟩,⟨⟨(R u78 Z631 78),Z5573,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1838 4),Z7730,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2787 117),Z3840⟩,⟨⟨(R u53 Z1032 53),(R Z6545 u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2121 121),(R u57 Z3013 57),(R Z4536 u103 103)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z7031 u110 110),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2362,(R u96 Z3297 96),(R (R Z4957 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z5139 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1639 96),(R Z7577 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2706,Z3684⟩,⟨⟨(R Z885 u26 26),(R Z5724 u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1905 117),(R Z7783 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2843 117),Z3878⟩,⟨⟨Z1088,(R Z6712 u64 64),Z1088,Z1088⟩,Z2210,(R Z3073 u64 64),Z4640⟩,⟨⟨Z1347,(R (R Z7106 u64 64) u74 74),Z1347,Z1347⟩,(R (R Z2450 u79 79) u112 112),Z3359,(R (R Z4975 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18853 ok18853)
