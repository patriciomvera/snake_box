import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s40193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072825) (lf 7674701295563557027852) (lf 155653)) (node (lf 90673421238057828838834188) (lf 981880382318559239) (lf 8117540266714912718896) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 1008900881242652716) (lf 14027399365) (lf 14027399365)) (node (lf 15101206689) (lf 1144037459110953056) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624270987) (lf 3457325) (lf 8560009908611962896406) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1144034161180262490) (lf 8560289157077627813956) (lf 11216124826914660876304)) (node (lf 14966939791) (lf 1035923578652753966) (lf 14966939791) (lf 14966939791)) (node (lf 909387) (lf 1022424877619511318) (lf 909387) (lf 909387))) (node (node (lf 1269787) (lf 3342681) (lf 8560027928508030550048) (lf 1269787)) (node (lf 66524279119897) (lf 819252) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232641470535) (lf 9371783759039157452854) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074449) (lf 1022435873809694758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88858040197222780681601030) (lf 3408255) (lf 8560118002699601379364) (lf 88858040197222780681601030)) (node (lf 12819341497) (lf 138553901154406) (lf 12819341497) (lf 12819341497)) (node (lf 9224371956382669815962) (lf 9298239979323086733370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 1022438074980466758) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597603) (lf 3383707) (lf 6789077437138304417806) (lf 1597603)) (node (lf 8707709976289488486540) (lf 138546787024901) (lf 8117450199120411656248) (lf 8707709976289488486540)) (node (lf 1794251) (lf 9372080991117006307372) (lf 1794251) (lf 1794251)) (node (lf 108203214782563847118798918) (lf 9372026979807314968678) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401546) (lf 3211577) (lf 8117396137233185439766) (lf 918828891648401546)) (node (lf 3959873587) (lf 1080990363466727526) (lf 8560289170271767347292) (lf 3959873587)) (node (lf 62128917192721) (lf 1144014369366392884) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859755) (lf 1022424877887946778) (lf 1859755) (lf 1859755))) (node (node (lf 1810587) (lf 3490145) (lf 7674674284960909033504) (lf 1810587)) (node (lf 94905178124558541550665770) (lf 139650191573046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 8265123229802647207990) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 846777891659677752) (lf 958563) (lf 958563))) (node (node (lf 8486322024707362447494) (lf 12483354682) (lf 6789194543922755797030) (lf 8486322024707362447494)) (node (lf 1450145) (lf 8855220876281263800364) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 1135019264605716556) (lf 16980353243) (lf 16980353243)) (node (lf 16712130777) (lf 1022439175968505948) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 335879) (lf 3260687) (lf 7674638246268285353998) (lf 335879)) (node (lf 91277957943850287122137102) (lf 1144016568389681157) (lf 7674728343549600366652) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 9150404811357684154414) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642343) (lf 1022420478901846028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 3162431) (lf 8191291199919214952470) (lf 3288473613)) (node (lf 31339772796951) (lf 11543150636) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178579089) (lf 1144026463994478644) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980517101) (lf 1022425977802244128) (lf 16980517101) (lf 16980517101))) (node (node (lf 158336117121040) (lf 3391851) (lf 8191210140623480274976) (lf 158336117121040)) (node (lf 68723570860085) (lf 131955086458956) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526963769417) (lf 9298194941127789690934) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023651) (lf 891816086956720188) (lf 2023651) (lf 2023651))) (node (node (lf 15637749927) (lf 15436144742) (lf 8191246172719034187814) (lf 15637749927)) (node (lf 13490495683) (lf 8264961094718503436332) (lf 13490495683) (lf 13490495683)) (node (lf 17114603743) (lf 1035945568885309526) (lf 17114603743) (lf 17114603743)) (node (lf 2056379) (lf 7231844329804901122060) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3277089) (lf 8191345238716696985614) (lf 1384593)) (node (lf 131404458745999) (lf 1144026464598868044) (lf 7969930293024530235454) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 846754801915494414) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570224147) (lf 3457357) (lf 8191201130125690634266) (lf 5570224147)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443482329) (lf 136347495727156) (lf 16443482329) (lf 16443482329)) (node (lf 16175194287) (lf 1022424878559035428) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351717) (lf 3408249) (lf 8560262115688654241824) (lf 1351717)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398278171) (lf 9298122885732774887482) (lf 51133398278171) (lf 51133398278171)) (node (lf 7852564533) (lf 1022425979815510078) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550774955) (lf 963864884028997637) (lf 7969840213335401267248) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 9371954915616207143002) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529086) (lf 7231916387398939181068) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286727) (lf 2040033) (lf 8560172032700990390284) (lf 286727)) (node (lf 95119232770189) (lf 1080959577141149742) (lf 8560280138883256778800) (lf 95119232770189)) (node (lf 15638077641) (lf 1080958476085919788) (lf 15638077641) (lf 15638077641)) (node (lf 811075) (lf 9298240000213807661152) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3178801) (lf 7305658333195195957270) (lf 1155085)) (node (lf 11879702673) (lf 1035951068658057312) (lf 8191327255104513048646) (lf 11879702673)) (node (lf 1071978771065159878) (lf 1144009971320258606) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 614443) (lf 1022435872735952918) (lf 614443) (lf 614443))) (node (node (lf 1270064574753816586) (lf 3473755) (lf 7969741125347505913888) (lf 1270064574753816586)) (node (lf 11511308765289616048152) (lf 16912449588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103366625961301253300994070) (lf 8855355989767643299894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 1022418282294476848) (lf 16175177961) (lf 16175177961))) (node (node (lf 88859811120685952352403462) (lf 3539327) (lf 8117414159328276348964) (lf 88859811120685952352403462)) (node (lf 12819308705) (lf 139654083887216) (lf 12819308705) (lf 12819308705)) (node (lf 68725718605901) (lf 9372080998813587701818) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783959) (lf 1022435876628267088) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3260681) (lf 8559964868217642598414) (lf 565253)) (node (lf 26941189349415) (lf 918834388602028086) (lf 8560226100085774745656) (lf 26941189349415)) (node (lf 1679437) (lf 981880382318608430) (lf 1679437) (lf 1679437)) (node (lf 135805324288167) (lf 9372081028500401651824) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1215997189231337478) (lf 3326265) (lf 7969840199041750106134) (lf 1215997189231337478)) (node (lf 12282388643) (lf 1144040757645852679) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 1008908577555300404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224444023323630321834) (lf 1130522264061280282) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1548449) (lf 3424613) (lf 8560118000500578123808) (lf 1548449)) (node (lf 94905178124557991190806554) (lf 123157785346106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653068439) (lf 9150566945342316298294) (lf 135804653068439) (lf 135804653068439)) (node (lf 974931) (lf 1022425979412856888) (lf 974931) (lf 974931))) (node (node (lf 3288670247) (lf 14362001413) (lf 6936804525309719674918) (lf 3288670247)) (node (lf 5570601027) (lf 918828887084269612) (lf 5570601027) (lf 5570601027)) (node (lf 16980353229) (lf 9371981929517390020684) (lf 16980353229) (lf 16980353229)) (node (lf 16712016089) (lf 1130531064717836382) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 335877) (lf 3211543) (lf 8560117990604973473806) (lf 335877)) (node (lf 97318524510351) (lf 981896878013235276) (lf 7969930291925018607676) (lf 97318524510351)) (node (lf 114912724082829) (lf 837765194913890350) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 1022431474018287628) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 3195205) (lf 8191345243114743496726) (lf 5436219409)) (node (lf 34638307581975) (lf 117659287601196) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1144031961552699444) (lf 6107586627) (lf 6107586627)) (node (lf 16980484269) (lf 1130522264463933472) (lf 16980484269) (lf 16980484269))) (node (node (lf 15100813457) (lf 3408241) (lf 8117450185926272122912) (lf 15100813457)) (node (lf 1423205656064065580) (lf 119861129461846) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 103972048137830297584074776) (lf 9372062982216054931510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 1130517868296405052) (lf 2056403) (lf 2056403))) (node (node (lf 12416589993) (lf 16643981319) (lf 8191327237512327004198) (lf 12416589993)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 1144037465621479638) (lf 9150621006130030886998) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68727329235005) (lf 8191075021639542636556) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1138699) (lf 3195173) (lf 6051252714582900473878) (lf 1138699)) (node (lf 8781505959783715651726) (lf 1035945571099918422) (lf 8117540274411494113342) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621465800) (lf 1022431474152505358) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10256632912558071889926) (lf 3244369) (lf 8117504225823265783834) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 11677761582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2007257) (lf 1117019159478976564) (lf 2007257) (lf 2007257)) (node (lf 2089199) (lf 1022438072698765348) (lf 2089199) (lf 2089199))) (node (node (lf 88253503491431971867082756) (lf 3506553) (lf 6936723459416915230756) (lf 88253503491431971867082756)) (node (lf 1432213954964701238) (lf 126458870415456) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 50033349713947) (lf 8855419042361449857082) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 1130522266477199422) (lf 2023543) (lf 2023543))) (node (node (lf 11745452171) (lf 94564711235591) (lf 7674701315354766327856) (lf 11745452171)) (node (lf 5973286983) (lf 963864884968865836) (lf 5973286983) (lf 5973286983)) (node (lf 12986944727638820388896) (lf 1144034160576069722) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17114783967) (lf 8191147079233580695564) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 8117504218126684389388) (lf 548875)) (node (lf 130304007577765) (lf 112155286732805) (lf 7969840217733447778360) (lf 130304007577765)) (node (lf 6107537483) (lf 8855473077860397006892) (lf 6107537483) (lf 6107537483)) (node (lf 1859747) (lf 1135033558256894052) (lf 1859747) (lf 1859747))) (node (node (lf 9887797121270128132100) (lf 3309873) (lf 6789194535126662774806) (lf 9887797121270128132100)) (node (lf 16174686381) (lf 126450683117575) (lf 8191327260602071187536) (lf 16174686381)) (node (lf 1071978771065127054) (lf 9371981913024715604014) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056429) (lf 1044959918186889238) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868939) (lf 3244381) (lf 7231916398394055458848) (lf 120409073868939)) (node (lf 16711622825) (lf 117659958689846) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 8043744286519220420662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177905) (lf 1022424879364341808) (lf 16175177905) (lf 16175177905))) (node (node (lf 127005875314855) (lf 11677319173) (lf 8191210142822503530532) (lf 127005875314855)) (node (lf 1564833) (lf 783720896652492844) (lf 1564833) (lf 1564833)) (node (lf 1567320846489067596) (lf 9371927886321861476428) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 16577650871) (lf 1022439175163199568) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 319495) (lf 3195149) (lf 7674566188674247294990) (lf 319495)) (node (lf 26941189316623) (lf 1144014369366392839) (lf 8560289150480558047288) (lf 26941189316623)) (node (lf 51132458688525) (lf 1116988373152989230) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266394278) (lf 1022399588180606988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11745222795) (lf 3473723) (lf 8191210135125922136086) (lf 11745222795)) (node (lf 31339638579237) (lf 1135043454599921784) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 1144016568389681204) (lf 14027432081) (lf 14027432081)) (node (lf 7584194637) (lf 1022407286104293408) (lf 7584194637) (lf 7584194637))) (node (node (lf 1810573) (lf 3408231) (lf 7969840204539308245024) (lf 1810573)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061571222) (lf 8855446061760190873654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 1022438074040942648) (lf 679987) (lf 679987))) (node (node (lf 3825541157) (lf 14630469639) (lf 7010609516003201613862) (lf 3825541157)) (node (lf 14161600707) (lf 94564711301164) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 6051207673089068548108) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598033) (lf 3326231) (lf 8191201123528620867598) (lf 598033)) (node (lf 105015240155279) (lf 112159246549068) (lf 8117540273311982485564) (lf 105015240155279)) (node (lf 130306155323589) (lf 9371783754641110941742) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738601) (lf 1130525561656688652) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3342661) (lf 7674566195271317061658) (lf 14026940559)) (node (lf 101717107957927) (lf 126455380754476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1135026961187029044) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 1130525562998865952) (lf 7584211047) (lf 7584211047))) (node (node (lf 2886000675) (lf 3539313) (lf 8191246169420499304480) (lf 2886000675)) (node (lf 12685107373) (lf 131955757547606) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 918836585276473402) (lf 16711885015) (lf 16711885015)) (node (lf 1728691) (lf 990895278759051324) (lf 1728691) (lf 1728691))) (node (node (lf 1400875) (lf 16912539772) (lf 8560289140584953397286) (lf 1400875)) (node (lf 12027736550504451858438) (lf 9150422824656682041388) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690051105) (lf 9298239994716249522262) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088513050675216444) (lf 7305649320498383061004) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 5033271307) (lf 3326245) (lf 6936696430122569564182) (lf 5033271307)) (node (lf 62125695688749) (lf 1135024762902249558) (lf 8560280146579838173246) (lf 62125695688749)) (node (lf 14966988999) (lf 8855419035764380090414) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579047833768) (lf 1044959917650018318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14362534022) (lf 3424599) (lf 8191345245313766752282) (lf 14362534022)) (node (lf 9076653869361651826838) (lf 138550143057966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2007237) (lf 1144046255204073524) (lf 2007237) (lf 2007237)) (node (lf 62129856913457) (lf 1022413883576811558) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94569275629730) (lf 3391869) (lf 7969786163542802956324) (lf 94569275629730)) (node (lf 12819292335) (lf 139653010145376) (lf 12819292335) (lf 12819292335)) (node (lf 104576584816600607743361050) (lf 1008908577824047162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 1022425980218163268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1417261) (lf 1116987274648551468) (lf 7674728336952530599984) (lf 1417261)) (node (lf 7047028805) (lf 9298122878036193493036) (lf 7047028805) (lf 7047028805)) (node (lf 15101321425) (lf 9298239996915272777818) (lf 15101321425) (lf 15101321425)) (node (lf 17114587327) (lf 8117396131735627300876) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 8191327223218675843084) (lf 1138823)) (node (lf 130304812884109) (lf 123151745187847) (lf 8117423177522647384120) (lf 130304812884109)) (node (lf 13758980291) (lf 9298239971626505338924) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 1135043453861691492) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3522869) (lf 8191147084731138834454) (lf 112711552835723)) (node (lf 1466419) (lf 136348502524004) (lf 8560289163674697580624) (lf 1466419)) (node (lf 62127843418185) (lf 9372062977818008420398) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056431) (lf 1022418280818081818) (lf 2056431) (lf 2056431))) (node (node (lf 12684894363) (lf 3318163) (lf 8191147090228696973344) (lf 12684894363)) (node (lf 34638710399003) (lf 126456051843126) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881991) (lf 8855401025763917086774) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 1022438073504071728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 127005875364007) (lf 1105972) (lf 8560226089090658467876) (lf 127005875364007)) (node (lf 1548449) (lf 7895990184446622285868) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 9371954907919625748556) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466164312) (lf 1130524467245318232) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1368199) (lf 3326221) (lf 7674584203072756809742) (lf 1368199)) (node (lf 91276186993368266130636814) (lf 1008908577555300359) (lf 7969849227131725791292) (lf 91276186993368266130636814)) (node (lf 51132458639373) (lf 7896026214343152943150) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243941) (lf 1022408384273760268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731791) (lf 3244349) (lf 8560172038198548529174) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 1144052852273938437) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101206673) (lf 1035940071326974004) (lf 15101206673) (lf 15101206673)) (node (lf 7315693613) (lf 846764697520144416) (lf 7315693613) (lf 7315693613))) (node (node (lf 1318945) (lf 3178857) (lf 7231979448788838760480) (lf 1318945)) (node (lf 9224218816401005428890) (lf 119860458373196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 1116992771199893558) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 1022421581634715708) (lf 2007267) (lf 2007267))) (node (node (lf 7046897705) (lf 15033491552) (lf 7674701309857208188966) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 1135001672419278892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 8559964867118130970636) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 8117504219226196017166) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 1117004866834595916) (lf 8560289152679581302844) (lf 96218744414351)) (node (lf 130306960629957) (lf 9150503890549486485550) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751456828358694338600) (lf 1022407284896333838) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027071633) (lf 3260743) (lf 7231916395095520575514) (lf 14027071633)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 1135030259721961524) (lf 1777875) (lf 1777875)) (node (lf 7449927727) (lf 1022418281489170468) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476983971) (lf 3506547) (lf 8191291205416773091360) (lf 11476983971)) (node (lf 16980091053) (lf 123159932829786) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 9371864826031473524794) (lf 16711885001) (lf 16711885001)) (node (lf 8121131109) (lf 1130525564877914172) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959775267) (lf 94561490010117) (lf 7969822198936891752496) (lf 3959775267)) (node (lf 14430036163) (lf 8265060173910305767468) (lf 14430036163) (lf 14430036163)) (node (lf 53332555800657) (lf 9372081014206750490710) (lf 53332555800657) (lf 53332555800657)) (node (lf 9335178535360133824700) (lf 8560027917512914272268) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11476770955) (lf 3260711) (lf 7674566193072293806102) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1035947770123173978) (lf 8191291225207982391364) (lf 11215841098488869093392)) (node (lf 14966988943) (lf 1008901980754280494) (lf 14966988943) (lf 14966988943)) (node (lf 893003) (lf 1022413882503069718) (lf 893003) (lf 893003))) (node (node (lf 5972893719) (lf 3211609) (lf 7010501426313609642016) (lf 5972893719)) (node (lf 66524279136309) (lf 13690830900) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587159) (lf 7527109351664846848054) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510795824) (lf 1022421580158320678) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1368103) (lf 3506557) (lf 6936804524210208047140) (lf 1368103)) (node (lf 140200551866551) (lf 16912449636) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675210) (lf 1080966172667314234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798679) (lf 1022439174357893188) (lf 7986798679) (lf 7986798679))) (node (node (lf 33538393350157) (lf 1144008872412823596) (lf 7969930285327948841008) (lf 33538393350157)) (node (lf 13490512069) (lf 8486484153190006341676) (lf 13490512069) (lf 13490512069)) (node (lf 15101304993) (lf 9372081016405773746266) (lf 15101304993) (lf 15101304993)) (node (lf 2089201) (lf 7969840193544191967244) (lf 2089201) (lf 2089201)))))) (node (node (node (node (node (lf 548869) (lf 2072817) (lf 8191210129628363997196) (lf 548869)) (node (lf 97318390292645) (lf 981880385338818606) (lf 8191327243009885143088) (lf 97318390292645)) (node (lf 14564270277) (lf 8855446056262632734764) (lf 14564270277) (lf 14564270277)) (node (lf 8302034753247350751392) (lf 8855473106447699329120) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476885643) (lf 3522861) (lf 6936714444521079078934) (lf 11476885643)) (node (lf 11879702701) (lf 123152013983751) (lf 7969930297422576746566) (lf 11879702701)) (node (lf 14966907023) (lf 1080959575597547566) (lf 14966907023) (lf 14966907023)) (node (lf 909355) (lf 1022425977131155478) (lf 909355) (lf 909355))) (node (node (lf 50031738707987) (lf 3359067) (lf 6789149504627947126816) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 15435874356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 47834326425623) (lf 8265060179407863906358) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194321) (lf 1022438072832983078) (lf 16175194321) (lf 16175194321))) (node (node (lf 88859811084653856798556166) (lf 3441023) (lf 7010609514903689986084) (lf 88859811084653856798556166)) (node (lf 12819341489) (lf 139653412798566) (lf 12819341489) (lf 12819341489)) (node (lf 1810525) (lf 9372026955618059157562) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 1022439174492110918) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 106663500660870) (lf 3178761) (lf 7305586271203111387150) (lf 106663500660870)) (node (lf 8707709974640019669132) (lf 138546787024903) (lf 8560172056890246201400) (lf 8707709974640019669132)) (node (lf 1663115) (lf 819750793317351470) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798886) (lf 9298276032309361573990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3227961) (lf 8191183113528157863958) (lf 1171471)) (node (lf 3959840803) (lf 1117019159478976517) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632368042000) (lf 918836583665713204) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056395) (lf 1022431474957811738) (lf 2056395) (lf 2056395))) (node (node (lf 14832328845) (lf 3514795) (lf 7969822190140798730272) (lf 14832328845)) (node (lf 94905178124558541550665754) (lf 112162668904506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 981884781036519478) (lf 122609976631447) (lf 122609976631447)) (node (lf 958547) (lf 1022420481854636088) (lf 958547) (lf 958547))) (node (node (lf 8486322024707295297670) (lf 13690830853) (lf 6936768496512700645414) (lf 8486322024707295297670)) (node (lf 855787295642878112) (lf 9150368781461153497132) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101305037) (lf 1144026463994675276) (lf 15101305037) (lf 15101305037)) (node (lf 16712130745) (lf 1130525567025397852) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 598023) (lf 3293455) (lf 8117360104038119899150) (lf 598023)) (node (lf 91277957943849737030778894) (lf 1144016568389681159) (lf 8191237177614407335996) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 9297978763947629002798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243913) (lf 1022421578413490188) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 3350935) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 34638441930791) (lf 100067101294636) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 981902372551442484) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177933) (lf 1022431475360464928) (lf 16175177933) (lf 16175177933))) (node (node (lf 1297089471455625232) (lf 3457387) (lf 8560145022098342395936) (lf 1297089471455625232)) (node (lf 68723570860077) (lf 136353133035596) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526963769369) (lf 9371981917422762115126) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023635) (lf 1022425979681292348) (lf 2023635) (lf 2023635))) (node (node (lf 11879653541) (lf 16107044869) (lf 8117504232420335550502) (lf 11879653541)) (node (lf 13758931139) (lf 9150404810258172526636) (lf 13758931139) (lf 13758931139)) (node (lf 14967070935) (lf 1117010363385938006) (lf 14967070935) (lf 14967070935)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3293473) (lf 8560280120191559106574) (lf 1646737)) (node (lf 7010555477762724118670) (lf 981902375571374166) (lf 8117504245614475083838) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 8486466139891008454702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 1022420479036063758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422773267) (lf 3490125) (lf 7674701303260138422298) (lf 3422773267)) (node (lf 105015642742935) (lf 117659421818926) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810649) (lf 138546787418164) (lf 1810649) (lf 1810649)) (node (lf 17114718439) (lf 1022425978070679588) (lf 17114718439) (lf 17114718439))) (node (node (lf 29140078370853) (lf 3424633) (lf 8191345248612301635616) (lf 29140078370853)) (node (lf 69823216705591) (lf 138553095848026) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398212635) (lf 9371909862027747311674) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980582645) (lf 1022431477373730878) (lf 16980582645) (lf 16980582645))) (node (node (lf 11611234443) (lf 1008900880973791239) (lf 8117414165925346115632) (lf 11611234443)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517664) (lf 1035947767908565082) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14093884496544902398014) (lf 7674638245168773726220) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548871) (lf 1974497) (lf 8117459182130410602508) (lf 548871)) (node (lf 103915460059277) (lf 1116988374160179246) (lf 8560289146082511536176) (lf 103915460059277)) (node (lf 15638143177) (lf 1116987273641754668) (lf 15638143177) (lf 15638143177)) (node (lf 811043) (lf 9372026976508780085344) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3211569) (lf 7674593214670058078230) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 1080987063388209159) (lf 8191345269503022563398) (lf 16174686383)) (node (lf 999913480043151502) (lf 8855473078959908634670) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 109412288176133264657432618) (lf 1022438071759241238) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12550627467) (lf 3490139) (lf 8191102054232423186464) (lf 12550627467)) (node (lf 12416639145) (lf 17046683700) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 9150503894947532996662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 846773493613166640) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96218610196643) (lf 117656804573189) (lf 8191201135623248773156) (lf 96218610196643)) (node (lf 1564857) (lf 138555109113976) (lf 1564857) (lf 1564857)) (node (lf 68725987057741) (lf 981896875664425036) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114783927) (lf 1130522267685158992) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1105927) (lf 3293449) (lf 6493974567954688507918) (lf 1105927)) (node (lf 34637904994347) (lf 981884783385329718) (lf 8117540271112959230008) (lf 34637904994347)) (node (lf 44535388921925) (lf 1008901980485484590) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 9372081032898448162936) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1215997189164187654) (lf 3359035) (lf 8191201127926667378710) (lf 1215997189164187654)) (node (lf 12550824099) (lf 1144040758250029158) (lf 12550824099) (lf 12550824099)) (node (lf 14027432137) (lf 102261292744756) (lf 14027432137) (lf 14027432137)) (node (lf 1941613) (lf 1022438072027676698) (lf 1941613) (lf 1941613))) (node (node (lf 1810593) (lf 3457381) (lf 7010609512704666730528) (lf 1810593)) (node (lf 105015911276715) (lf 12483067962) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804116066455) (lf 9371927874227233570870) (lf 135804116066455) (lf 135804116066455)) (node (lf 974899) (lf 1022431476971077688) (lf 974899) (lf 974899))) (node (node (lf 3825541159) (lf 14362001415) (lf 7674674288259443916838) (lf 3825541159)) (node (lf 5033746499) (lf 963864884029063212) (lf 5033746499) (lf 5033746499)) (node (lf 1810637) (lf 9298239989218691383372) (lf 1810637) (lf 1810637)) (node (lf 16712016057) (lf 5903597691702104670220) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 598021) (lf 3227927) (lf 7010609502809062080526) (lf 598021)) (node (lf 105015240155303) (lf 1008918473160097799) (lf 8117504244514963456060) (lf 105015240155303)) (node (lf 112713566560397) (lf 8855274920576303972398) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 1022435872064864268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731956877) (lf 3227973) (lf 8560280124589605617686) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 119858310889516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107586579) (lf 1008926169741606964) (lf 6107586579) (lf 6107586579)) (node (lf 15906480301) (lf 1022438072430329888) (lf 15906480301) (lf 15906480301))) (node (node (lf 1843361) (lf 3441009) (lf 8191237162221244547104) (lf 1843361)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449987383320) (lf 9372080996614564446262) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056371) (lf 972880880249536572) (lf 2056371) (lf 2056371))) (node (node (lf 15637815465) (lf 16644104312) (lf 8560262118987189125158) (lf 15637815465)) (node (lf 12027664485213765386246) (lf 8043618180232095678508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843297) (lf 9298194958719975735382) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 8560009903114404757516) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1006739467) (lf 3227941) (lf 6125039690877872898070) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1080981565829988359) (lf 8191327250706466537534) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 8265123225404600696878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117024664621465768) (lf 1022435872199081998) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10256777027746147745798) (lf 3260753) (lf 8191291202118238208026) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 126455514972206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482309) (lf 1144040757645852724) (lf 16443482309) (lf 16443482309)) (node (lf 17114718383) (lf 1022439172210409508) (lf 17114718383) (lf 17114718383))) (node (node (lf 88255274378863047984037892) (lf 3187075) (lf 8560036937906308562980) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 131956428636256) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961290) (lf 9150566947541339553850) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 1130524465500487742) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550758563) (lf 1035922479140667399) (lf 8117423173124600873008) (lf 12550758563)) (node (lf 7047028807) (lf 8486466138791496826924) (lf 7047028807) (lf 7047028807)) (node (lf 15101321437) (lf 9150621008329054142554) (lf 15101321437) (lf 15101321437)) (node (lf 17114783935) (lf 8560081960708442816524) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 8191291194421656813580) (lf 286739)) (node (lf 130304812916909) (lf 112159246352436) (lf 8191201146618365050936) (lf 130304812916909)) (node (lf 6107521091) (lf 9150620983040286703660) (lf 6107521091) (lf 6107521091)) (node (lf 57731139018789) (lf 1144040757645852772) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797121270329483268) (lf 3375413) (lf 6936768487716607623190) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 126452897726564) (lf 8560262142076933308496) (lf 16174686377)) (node (lf 1071978770662473870) (lf 9298239972726016966702) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941707) (lf 1022405086678351898) (lf 1941707) (lf 1941707))) (node (node (lf 119859250946186) (lf 3277149) (lf 7674638256163890004000) (lf 119859250946186)) (node (lf 136351858475176) (lf 119858981978166) (lf 136351858475176) (lf 136351858475176)) (node (lf 122610110882003) (lf 8265105215404137693238) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057660081) (lf 1022425978875985968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100617059360931) (lf 11677319175) (lf 8560145024297365651492) (lf 100617059360931)) (node (lf 12685090993) (lf 6715398563727063498796) (lf 12685090993) (lf 12685090993)) (node (lf 15101305051) (lf 1008918473428697164) (lf 15101305051) (lf 15101305051)) (node (lf 9372063017957162926262) (lf 1130525566220091472) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 581639) (lf 3244301) (lf 8117288046444081840142) (lf 581639)) (node (lf 34637904994319) (lf 1144014369970962486) (lf 7231979464182001549372) (lf 34637904994319)) (node (lf 51132727140421) (lf 1135002771930906670) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 1022401787203895308) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 783705509597364358) (lf 3506491) (lf 8560145016600784257046) (lf 783705509597364358)) (node (lf 33538930286629) (lf 1144050653250650117) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206729) (lf 981896874993221684) (lf 15101206729) (lf 15101206729)) (node (lf 7584194605) (lf 1022408385615937568) (lf 7584194605) (lf 7584194605))) (node (node (lf 1810621) (lf 3424615) (lf 8117414157129253093408) (lf 1810621)) (node (lf 9224227824150620029098) (lf 138550948364346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076770979996205891734) (lf 9298167919530025418806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 1130525564609478712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7046766629) (lf 14630838362) (lf 7969840207837843128358) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 1035922479140732972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 9372081008709192351820) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 6493929530858903093260) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3162395) (lf 7674701296663068655630) (lf 335897)) (node (lf 131404458762415) (lf 1035940073541779532) (lf 8191327249606954909756) (lf 131404458762415)) (node (lf 114912724033677) (lf 8043699246124900122670) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 1044959917515800588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3162439) (lf 8191075029336124031002) (lf 10805715085)) (node (lf 101717107957911) (lf 131952938975276) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 1144034160575987764) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 1044959918857977888) (lf 8523751535) (lf 8523751535))) (node (node (lf 11208532131) (lf 3359091) (lf 8560181050895361425440) (lf 11208532131)) (node (lf 139100906021037) (lf 136353804124246) (lf 139100906021037) (lf 139100906021037)) (node (lf 136903762043081) (lf 8855355991966666555450) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1022438074309378108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3154485291) (lf 17046683653) (lf 6936804530807277813808) (lf 3154485291)) (node (lf 14430052551) (lf 9297996777246626889772) (lf 14430052551) (lf 14430052551)) (node (lf 53332690018385) (lf 9372026971011221946454) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050138345532) (lf 7674584201973245181964) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1812062219) (lf 3162407) (lf 7010483406417541988374) (lf 1812062219)) (node (lf 62125695688745) (lf 1144031962157006934) (lf 8560289153779092930622) (lf 62125695688745)) (node (lf 16040730823) (lf 9150566940944269787182) (lf 16040730823) (lf 16040730823)) (node (lf 1117024664621220008) (lf 1022405086409916438) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 117659959222406) (lf 3473751) (lf 8560289133987883630618) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691524) (lf 1135043453861691444) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129454063665) (lf 1022418281623388198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11275640994) (lf 3416479) (lf 8117360116132747804708) (lf 11275640994)) (node (lf 17114325175) (lf 15435874404) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825607806998102042) (lf 8855446063959214129210) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 1022431477776384068) (lf 8523800679) (lf 8523800679))) (node (node (lf 26941055131661) (lf 1135001672419213317) (lf 8117450194722365145136) (lf 26941055131661)) (node (lf 5973352521) (lf 9371909854331165917228) (lf 5973352521) (lf 5973352521)) (node (lf 15101321377) (lf 9372026973210245202010) (lf 15101321377) (lf 15101321377)) (node (lf 9408965512754617893054) (lf 8560117989505461846028) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 8560262104693537964044) (lf 1335431)) (node (lf 6936768500368374268044) (lf 123154362794036) (lf 8191210153817619808312) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 9372026947921477763116) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 1144050653250650212) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11611021453) (lf 3408183) (lf 8560081966206000955414) (lf 11611021453)) (node (lf 3691421747) (lf 138547525812324) (lf 8191345279398627213400) (lf 3691421747)) (node (lf 62128917192781) (lf 9372080992216517935150) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958091) (lf 846761398985261082) (lf 1958091) (lf 1958091))) (node (node (lf 14832378011) (lf 3375457) (lf 8560081971703559094304) (lf 14832378011)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804653084887) (lf 9150548930943806783542) (lf 135804653084887) (lf 135804653084887)) (node (lf 16174948529) (lf 1022439173015715888) (lf 16174948529) (lf 16174948529))) (node (node (lf 6715398561535624495238) (lf 12214255621) (lf 8191327236412815376420) (lf 6715398561535624495238)) (node (lf 12416589985) (lf 8043564137036567134252) (lf 12416589985) (lf 12416589985)) (node (lf 1810651) (lf 1035940071327170636) (lf 1810651) (lf 1810651)) (node (lf 13872496543863466164280) (lf 1022439175700070488) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1630343) (lf 3162383) (lf 6936723447322287325198) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 1008908580172857402) (lf 8117423179721670639676) (lf 91277957943850287122169894)) (node (lf 59929625468941) (lf 8043600166933097791534) (lf 59929625468941) (lf 59929625468941)) (node (lf 66527500755045) (lf 1022413881831981068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473615) (lf 3277117) (lf 7674737329858134196246) (lf 3288473615)) (node (lf 11363716799950764785700) (lf 1144052852273938439) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16174948497) (lf 1080976068271767604) (lf 16174948497) (lf 16174948497)) (node (lf 8389501005) (lf 1022420480244023328) (lf 8389501005) (lf 8389501005))) (node (node (lf 158331889188880) (lf 3309929) (lf 7674701306558673305632) (lf 158331889188880)) (node (lf 9224227823600260169882) (lf 123158993305676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769431) (lf 1135007169977810998) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 1130507972691607612) (lf 2007251) (lf 2007251))) (node (node (lf 11342766245) (lf 1106020) (lf 8117423167627042734118) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 1144008871808237612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1576329145255452762) (lf 9298140915524447191126) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 2072827) (lf 8191048000041778364428) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187975) (lf 3178785) (lf 8191291195521168441358) (lf 1187975)) (node (lf 105015105904783) (lf 1135019264605519877) (lf 7674728344649111994430) (lf 105015105904783)) (node (lf 121509793800333) (lf 9298077843139431333934) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205487591464) (lf 1022408384407977998) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14027202705) (lf 3293511) (lf 8191147086930162090010) (lf 14027202705)) (node (lf 135802102669463) (lf 11677368366) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1144037459110920244) (lf 1810643) (lf 1810643)) (node (lf 8523735087) (lf 846766896543399972) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013854883) (lf 3539315) (lf 8560226086891635212320) (lf 12013854883)) (node (lf 2072765) (lf 14630551642) (lf 2072765) (lf 2072765)) (node (lf 1117015867454570696) (lf 8043744288718243676218) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 1044938474623098940) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959775243) (lf 94561490010119) (lf 8560118009296671146032) (lf 3959775243)) (node (lf 15503777987) (lf 918828888695078956) (lf 15503777987) (lf 15503777987)) (node (lf 53332555800609) (lf 1008926170010091610) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089087) (lf 8117315066942334484492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624254603) (lf 3309863) (lf 7969714098252183502870) (lf 13624254603)) (node (lf 11216124826914795126824) (lf 1080983766396960858) (lf 8560226106682844512324) (lf 11216124826914795126824)) (node (lf 16040730767) (lf 8855446057362144362542) (lf 16040730767) (lf 16040730767)) (node (lf 892971) (lf 1022418280549646358) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3227993) (lf 7674584212968361459744) (lf 3825475609)) (node (lf 66524279136297) (lf 14362001460) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232775721031) (lf 8264979114614571089974) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 1022424878693253158) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 30239724199971) (lf 3539325) (lf 7010591500505180471332) (lf 30239724199971)) (node (lf 140200551866543) (lf 17046683748) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029675162) (lf 1116994970223149114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798647) (lf 1044959921273897028) (lf 7986798647) (lf 7986798647))) (node (node (lf 33538124849165) (lf 95661001654277) (lf 8117504237917893689392) (lf 33538124849165)) (node (lf 14027399367) (lf 9150566939844758159404) (lf 14027399367) (lf 14027399367)) (node (lf 15101272273) (lf 1035951066443448416) (lf 15101272273) (lf 15101272273)) (node (lf 2089185) (lf 8117414146134136815628) (lf 2089185) (lf 2089185)))))) (node (node (node (node (node (lf 90119) (lf 2072801) (lf 7305793435686459179020) (lf 90119)) (node (lf 103915728511147) (lf 1008901980485435399) (lf 8560262124484747264048) (lf 103915728511147)) (node (lf 15638012101) (lf 9298167914032467279916) (lf 15638012101) (lf 15638012101)) (node (lf 827491) (lf 9298194964217533874272) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3457327) (lf 8117306065240637866006) (lf 13624369291)) (node (lf 132503030849709) (lf 123154362826848) (lf 8117504250012521594950) (lf 132503030849709)) (node (lf 16040648847) (lf 1116988373153382446) (lf 16040648847) (lf 16040648847)) (node (lf 811083) (lf 1022431474689376278) (lf 811083) (lf 811083))) (node (node (lf 50031738707979) (lf 3391835) (lf 7010510433512864399392) (lf 50031738707979)) (node (lf 94300641405253634983526424) (lf 16107044916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232641372183) (lf 918834386253217846) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194289) (lf 1130525563401519142) (lf 16175194289) (lf 16175194289))) (node (node (lf 88859811120682653817520134) (lf 3473791) (lf 7674692301558441803812) (lf 88859811120682653817520134)) (node (lf 1564861) (lf 136355548954736) (lf 1564861) (lf 1564861)) (node (lf 53332555817037) (lf 9298276008120105762874) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 106501) (lf 3211529) (lf 7674521152677973508110) (lf 106501)) (node (lf 8707709976289488437388) (lf 138547525812276) (lf 8191246182614638837816) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 837765192095268910) (lf 14698504387) (lf 14698504387)) (node (lf 108203214755541699262988326) (lf 9372063008604333998182) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1215980696489771014) (lf 3277113) (lf 8560117995003019984918) (lf 1215980696489771014)) (node (lf 3959840787) (lf 1135033558995271782) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226405969936) (lf 963872580610506804) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056363) (lf 1130517866014703642) (lf 2056363) (lf 2056363))) (node (node (lf 14832607387) (lf 3375461) (lf 8117396142730743578656) (lf 14832607387)) (node (lf 94905178124558541550600218) (lf 117660227125306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 8486484158687564480566) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 1022421581366280248) (lf 958515) (lf 958515))) (node (node (lf 1384489) (lf 13690830855) (lf 8117360117232259432486) (lf 1384489)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 8855473095452583051340) (lf 1843421) (lf 1843421)) (node (lf 16712114409) (lf 1044959922884509788) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 139269) (lf 3326223) (lf 8191147080333092323342) (lf 139269)) (node (lf 97318524510375) (lf 1144016568994218042) (lf 8560172059089269456956) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 9371765740242601426990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454243881) (lf 1022424876948422668) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288604689) (lf 3547567) (lf 8191327228716233981974) (lf 3288604689)) (node (lf 34638441930775) (lf 102266124582956) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 1008923970718318644) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 1130517866417356832) (lf 16175177901) (lf 16175177901))) (node (node (lf 1297089471455625232) (lf 3285391) (lf 7305793446681575456800) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 138552156323916) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691792317210438467608) (lf 9372026953419035902006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023603) (lf 936852083230507068) (lf 2023603) (lf 2023603))) (node (node (lf 12416524453) (lf 16107044871) (lf 8191291208715307974694) (lf 12416524453)) (node (lf 13758963909) (lf 9297978762848117375020) (lf 13758963909) (lf 13758963909)) (node (lf 17114587355) (lf 1144031961552814166) (lf 17114587355) (lf 17114587355)) (node (lf 68727329366109) (lf 7969714092754625363980) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1646761) (lf 3326241) (lf 8560289127390813863950) (lf 1646761)) (node (lf 8781505959783715651750) (lf 1008923973335646294) (lf 8191291221909447508030) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 9150548926545760272430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 1022424877082640398) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3178833) (lf 8117423161029972967450) (lf 1237015)) (node (lf 135802505322647) (lf 119858445107246) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443449541) (lf 139646433263668) (lf 16443449541) (lf 16443449541)) (node (lf 1958119) (lf 1022431475628900388) (lf 1958119) (lf 1958119))) (node (node (lf 55528894308389) (lf 3449251) (lf 8560280130087163756576) (lf 55528894308389)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905995) (lf 8265123232001670463546) (lf 52232909905995) (lf 52232909905995)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053))) (node (node (lf 11745452195) (lf 1008900883591462956) (lf 8191201142220318539824) (lf 11745452195)) (node (lf 4899528773) (lf 8043744281021662281772) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600452128) (lf 1080983764853358682) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093884496544365527102) (lf 7969786150348663422988) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 1144052860462170336) (lf 8191246158425383026700) (lf 155659)) (node (lf 103915728511141) (lf 1135002772669693998) (lf 7010609525898806263864) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 1135001672419672108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892579) (lf 9372081019704308629600) (lf 1892579) (lf 1892579))) (node (node (lf 9887797105876965343236) (lf 3244337) (lf 8117315072439892623382) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 1135030260460388448) (lf 8560289158177139441734) (lf 11879686313)) (node (lf 1071971074081079438) (lf 9150620984139798331438) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958125) (lf 1022439171270885398) (lf 1958125) (lf 1958125))) (node (node (lf 14698111115) (lf 3539291) (lf 8560036935707285307424) (lf 14698111115)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 9298077847537477845046) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 1022420481317765168) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100616656707747) (lf 11543085063) (lf 8560136017098110894116) (lf 100616656707747)) (node (lf 12819243169) (lf 139654620758136) (lf 12819243169) (lf 12819243169)) (node (lf 1567305453124927564) (lf 8855419052257054507084) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16577781975) (lf 1022438075651555408) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3326217) (lf 6789122473134578204686) (lf 122887)) (node (lf 26941189349391) (lf 1135007170716205110) (lf 8191345261806441168952) (lf 26941189349391)) (node (lf 44535388921869) (lf 95664222928942) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 138001326563388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956875) (lf 3391803) (lf 7674701301061115166742) (lf 9731956875)) (node (lf 102266796662946) (lf 1135039056553410672) (lf 102266796662946) (lf 102266796662946)) (node (lf 15101206733) (lf 1080966172666970164) (lf 15101206733) (lf 15101206733)) (node (lf 7584194661) (lf 1130525562596212762) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832607393) (lf 3506533) (lf 7305757417884556427296) (lf 14832607393)) (node (lf 105015911276699) (lf 126456320278586) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571270) (lf 1008906378800791606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 1130517868027969592) (lf 811091) (lf 811091))) (node (node (lf 7046766631) (lf 14362402902) (lf 8117396146029278461990) (lf 7046766631)) (node (lf 13356277955) (lf 981879282806980652) (lf 13356277955) (lf 13356277955)) (node (lf 2072797) (lf 9372026965513663807564) (lf 2072797) (lf 2072797)) (node (lf 16711884985) (lf 6493893502061884063756) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 204817) (lf 3277079) (lf 7674692289463813898254) (lf 204817)) (node (lf 97318524477583) (lf 1008918475777507404) (lf 8191291220809935880252) (lf 97318524477583)) (node (lf 121509793849485) (lf 9150422825756193669166) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454227497) (lf 1022438071088152588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715087) (lf 3260741) (lf 8560289131788860375062) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761491) (lf 119853479051316) (lf 1761491) (lf 1761491)) (node (lf 1135039063399170220) (lf 1130524463487221792) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1335331) (lf 3457393) (lf 8560172043696106668064) (lf 1335331)) (node (lf 1548475) (lf 14362116182) (lf 1548475) (lf 1548475)) (node (lf 15101272279) (lf 8043699252721969889338) (lf 15101272279) (lf 15101272279)) (node (lf 1859795) (lf 1022435875286089788) (lf 1859795) (lf 1859795))) (node (node (lf 15637881001) (lf 16912449541) (lf 8191345251910836518950) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 8264979109117012951084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690051161) (lf 9371981935014948159574) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020088513050675347548) (lf 6936714439023520940044) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1812045835) (lf 3260709) (lf 6493974572352735019030) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1080981567373705302) (lf 8560262132181328658494) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 981880382990008366) (lf 14027415751) (lf 14027415751)) (node (lf 1080992019110232232) (lf 1022438071222370318) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 84023517546404981246148614) (lf 3342673) (lf 8560226083593100328986) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810629) (lf 1117024657037197364) (lf 1810629) (lf 1810629)) (node (lf 1958063) (lf 1130525563267301412) (lf 1958063) (lf 1958063))) (node (node (lf 88255274414891845003001860) (lf 3219847) (lf 6789194542823244169252) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 136354475212896) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 9298140900131284402234) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550758539) (lf 1080958476085460999) (lf 8191210149419573297200) (lf 12550758539)) (node (lf 5436416069) (lf 8855401020266358947884) (lf 5436416069) (lf 5436416069)) (node (lf 15101321433) (lf 9298194960918998990938) (lf 15101321433) (lf 15101321433)) (node (lf 17114718431) (lf 7231952416195958210572) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 8560226075896518934540) (lf 548883)) (node (lf 130304007577741) (lf 117653515960325) (lf 8560136028093227171896) (lf 130304007577741)) (node (lf 6107521035) (lf 9298194935630231552044) (lf 6107521035) (lf 6107521035)) (node (lf 59930162274341) (lf 1135039055815114852) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11610988683) (lf 3424565) (lf 7231916392896497319958) (lf 11610988683)) (node (lf 16174686353) (lf 131948912345095) (lf 8191345275000580702288) (lf 16174686353)) (node (lf 1712209) (lf 9372026949020989390894) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1022407285701640218) (lf 1941675) (lf 1941675))) (node (node (lf 1319067) (lf 3342685) (lf 7969786161343779700768) (lf 1319067)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 963870382527004726) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145169) (lf 1022431476434206768) (lf 16175145169) (lf 16175145169))) (node (node (lf 127005338427555) (lf 11678048302) (lf 8560172045895129923620) (lf 127005338427555)) (node (lf 1548473) (lf 6862972516317008347180) (lf 1548473) (lf 1548473)) (node (lf 15101305051) (lf 8486511192379956658252) (lf 15101305051) (lf 15101305051)) (node (lf 2039929) (lf 1044959922079203408) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3260685) (lf 8191075022739054264334) (lf 1171591)) (node (lf 61026184060943) (lf 918836587625283642) (lf 7305766440476973973564) (lf 61026184060943)) (node (lf 44535388872717) (lf 1144009971319865390) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 1022405085738827788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3522875) (lf 8117450180428713984022) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1144050653250650119) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 1008918473160097844) (lf 16174948553) (lf 16174948553)) (node (lf 8389501029) (lf 1022413883174158368) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832607373) (lf 3457383) (lf 8191201133424225517600) (lf 14832607373)) (node (lf 9224227824150620029082) (lf 139650460008506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061472918) (lf 9371954895824997842998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 1044959920468590648) (lf 2023669) (lf 2023669))) (node (node (lf 3825606697) (lf 15033171973) (lf 8191201136722760400934) (lf 3825606697)) (node (lf 1613893) (lf 1080958476085526572) (lf 1613893) (lf 1613893)) (node (lf 69825498701915) (lf 981902373222563926) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040507) (lf 6789077436038792790028) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3195163) (lf 8117423154432903200782) (lf 598041)) (node (lf 131403519221903) (lf 1080976068271767559) (lf 8191345264005464424508) (lf 131403519221903)) (node (lf 121510062301325) (lf 8265060175009817395246) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 1022399588314824718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 3211591) (lf 8191093043734633545754) (lf 11879456909)) (node (lf 105015777091735) (lf 136350985551916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 123152013983796) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1022408385884373028) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476967587) (lf 3391859) (lf 7969930276531855818784) (lf 11476967587)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 15101272265) (lf 9150503897146556252218) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 999902478013808700) (lf 2007157) (lf 2007157))) (node (node (lf 3959791659) (lf 17046683655) (lf 7231952435987167510576) (lf 3959791659)) (node (lf 15503794375) (lf 9371783753541599313964) (lf 15503794375) (lf 15503794375)) (node (lf 53332690018337) (lf 9298276023513268551766) (lf 53332690018337) (lf 53332690018337)) (node (lf 114852565098911132447113276) (lf 7969732107153134878732) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597722763) (lf 3211559) (lf 7231844335302459260950) (lf 9597722763)) (node (lf 62125695688721) (lf 1008926172358901850) (lf 8117459212916736180292) (lf 62125695688721)) (node (lf 14027382927) (lf 9298140893534214635566) (lf 14027382927) (lf 14027382927)) (node (lf 909421) (lf 1022407285433204758) (lf 909421) (lf 909421))) (node (node (lf 2214797335) (lf 3490135) (lf 6493992592248802672672) (lf 2214797335)) (node (lf 1515577) (lf 12214255668) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1144050653250650164) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 846767996055027750) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11544076450) (lf 3441021) (lf 8191147092427720228900) (lf 11544076450)) (node (lf 17114325167) (lf 16107044964) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 9298167921729048674362) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800663) (lf 1022435875822960708) (lf 8523800663) (lf 8523800663))) (node (node (lf 33538393350181) (lf 1135001672419213319) (lf 8560172052492199690288) (lf 33538393350181)) (node (lf 7047094345) (lf 8265123224305089069100) (lf 7047094345) (lf 7047094345)) (node (lf 15101305049) (lf 9298276025712291807322) (lf 15101305049) (lf 15101305049)) (node (lf 2089213) (lf 7010609501709550452748) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 8191345237617185357836) (lf 1335435)) (node (lf 8707709976289488486564) (lf 6711312391) (lf 8560145035292481929272) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 9298276000423524368428) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1144052852273938532) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 3424567) (lf 6936804516513626652694) (lf 13758505101)) (node (lf 3959857203) (lf 139646433263621) (lf 8560280160873489334360) (lf 3959857203)) (node (lf 62127843418129) (lf 1008906378532012084) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958059) (lf 1022420479841370138) (lf 1958059) (lf 1958059))) (node (node (lf 1269901) (lf 3408225) (lf 7010591498306157215776) (lf 1269901)) (node (lf 33539064422427) (lf 136351656640566) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610110881943) (lf 9298122883533751631926) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 1130525564072607792) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8486285992611741450374) (lf 12214255623) (lf 8191345250811324891172) (lf 8486285992611741450374)) (node (lf 1515697) (lf 8264925065921484406828) (lf 1515697) (lf 1515697)) (node (lf 139103053766861) (lf 1080976068271964236) (lf 139103053766861) (lf 139103053766861)) (node (lf 13872496543863466033208) (lf 1130525566756962392) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 139271) (lf 3211535) (lf 8117315068041846112270) (lf 139271)) (node (lf 91277957880799342247591950) (lf 1080966172666970119) (lf 8191210156016643063868) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 8264961095818015064110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273498697) (lf 1022418279878557708) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957263) (lf 3309885) (lf 8191246163922941165590) (lf 5435957263)) (node (lf 1499191) (lf 1144052852877934716) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1117004865827602484) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389500973) (lf 1022421579755667488) (lf 8389500973) (lf 8389500973))) (node (node (lf 1297089471455625232) (lf 3342697) (lf 7969849211738563002400) (lf 1297089471455625232)) (node (lf 1548349) (lf 13691027532) (lf 1548349) (lf 1548349)) (node (lf 66526426882121) (lf 1144014369366769718) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007219) (lf 882808887701962812) (lf 2007219) (lf 2007219))) (node (node (lf 11879653543) (lf 15435874309) (lf 8191210143922015158310) (lf 11879653543)) (node (lf 11953940561512599404548) (lf 6863008545114027376684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321435) (lf 1008923970986836054) (lf 15101321435) (lf 15101321435)) (node (lf 2089211) (lf 6051252709085342334988) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384583) (lf 3211553) (lf 8191327224318187470862) (lf 1384583)) (node (lf 105015105872015) (lf 1135019264605519879) (lf 8191237178713918963774) (lf 105015105872015)) (node (lf 130305886822541) (lf 9371864819434403758126) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 1022413881966198798) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7674638256168252850316) (lf 3342663) (lf 7674674281662374150170) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 100067235512366) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728709) (lf 126450683117620) (lf 1728709) (lf 1728709)) (node (lf 16175194343) (lf 1022420480512458788) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013887651) (lf 3252619) (lf 8117540257918819696672) (lf 12013887651)) (node (lf 16980091053) (lf 126458467762266) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 8265105217603160948794) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 1044959920737026108) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745468587) (lf 94567060111404) (lf 7010609521500759752752) (lf 11745468587)) (node (lf 127008023044291) (lf 8855355984270085161004) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332555735073) (lf 8855446081551400173658) (lf 53332555735073) (lf 53332555735073)) (node (lf 69826975227967) (lf 8560036924712169029644) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10403045515) (lf 3326247) (lf 8117288050842128351254) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 1117012563415990362) (lf 8191327254005001420868) (lf 91882494582086001678942224)) (node (lf 14966939847) (lf 9298167915131978907694) (lf 14966939847) (lf 14966939847)) (node (lf 909411) (lf 846759199962005526) (lf 909411) (lf 909411))) (node (node (lf 5972959257) (lf 3277145) (lf 8117306070738196004896) (lf 5972959257)) (node (lf 66524279136281) (lf 14630469684) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232775720983) (lf 9150422830154240180278) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 1022425978204897318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 56628003266595) (lf 3359103) (lf 7674674287159932289060) (lf 56628003266595)) (node (lf 140200551833775) (lf 131956831289446) (lf 140200551833775) (lf 140200551833775)) (node (lf 9224371956933029609626) (lf 1135009369001066554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986667575) (lf 1022431477910601798) (lf 7986667575) (lf 7986667575))) (node (node (lf 90673421238059478307651620) (lf 963865986829303854) (lf 8191291214212866113584) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 9298140892434703007788) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 1080987063388242016) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980582641) (lf 8191201122429109239820) (lf 16980582641) (lf 16980582641)))))) (node (node (node (node (node (lf 155655) (lf 2040049) (lf 8191237151226128269324) (lf 155655)) (node (lf 97318390292621) (lf 1080959575597105159) (lf 8191345257408394657840) (lf 97318390292621)) (node (lf 14564335817) (lf 9371954890327439704108) (lf 14564335817) (lf 14564335817)) (node (lf 843875) (lf 9371981940512506298464) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3522863) (lf 8191093041535610290198) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 1035951066443415559) (lf 8560226107782356140102) (lf 11879702697)) (node (lf 16040845455) (lf 1135002771931299886) (lf 16040845455) (lf 16040845455)) (node (lf 811051) (lf 1130517865746268182) (lf 811051) (lf 811051))) (node (node (lf 1270046982567772170) (lf 3440987) (lf 7674593220167616217120) (lf 1270046982567772170)) (node (lf 11511308765289750265880) (lf 16643981364) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038939215151174) (lf 8486421108292781178934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 1044959919260631078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811120685952419553286) (lf 3506559) (lf 7969840206738331500580) (lf 88859811120685952419553286)) (node (lf 12819308721) (lf 138554572243056) (lf 12819308721) (lf 12819308721)) (node (lf 68725987057755) (lf 9372062984415078187066) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783975) (lf 1044959921408114758) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3227913) (lf 8191029986742780477454) (lf 303109)) (node (lf 1433647) (lf 139647037456436) (lf 8117504242315940200504) (lf 1433647)) (node (lf 14698504331) (lf 918829986595897390) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 9372081023002843512934) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961448974183116652550) (lf 3309881) (lf 7010609507207108591638) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1144040757645852677) (lf 12550856883) (lf 12550856883)) (node (lf 12396716473473078722576) (lf 981886979388424244) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1663147) (lf 1022435873004388378) (lf 1663147) (lf 1663147))) (node (node (lf 1319053) (lf 3391845) (lf 8191183119025716002848) (lf 1319053)) (node (lf 94905178115550791936065562) (lf 119859250413626) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 8855419040162426601526) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 1022424879901212728) (lf 974947) (lf 974947))) (node (node (lf 2751782949) (lf 13691314252) (lf 8560081975002093977638) (lf 2751782949)) (node (lf 4765294659) (lf 9371729710346070769708) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 9150621000632472748108) (lf 15101305037) (lf 15101305037)) (node (lf 16712114361) (lf 1044959923018727518) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 204805) (lf 3162391) (lf 7674674275065304383502) (lf 204805)) (node (lf 105015240155307) (lf 963882479503720524) (lf 7969885255928744820796) (lf 105015240155307)) (node (lf 114912724082885) (lf 8264979110216524578862) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755017) (lf 1022425976460066828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3178821) (lf 8560262110191096102934) (lf 5436088337)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 1135024762163740724) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 1022435873407041568) (lf 16980484301) (lf 16980484301))) (node (node (lf 1319057) (lf 3375473) (lf 7674728328156437577760) (lf 1319057)) (node (lf 1423205656064114732) (lf 139651667968076) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 12691900403601495359512) (lf 9298276005921082507318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056419) (lf 1022431477239513148) (lf 2056419) (lf 2056419))) (node (node (lf 15637749925) (lf 16107233392) (lf 8560226090190170095654) (lf 15637749925)) (node (lf 112163609419970) (lf 9371765739143089799212) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587351) (lf 8855473100950141190230) (lf 17114587351) (lf 17114587351)) (node (lf 68727329366077) (lf 8117288045344570212364) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 109962438246534) (lf 3178789) (lf 8191048005539336503318) (lf 109962438246534)) (node (lf 8781442908838841073806) (lf 117656804687958) (lf 8560226103384309628990) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 1022425976594284558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 47832447000599) (lf 3211601) (lf 8191210137324945391642) (lf 47832447000599)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777861) (lf 1080990361923141684) (lf 1777861) (lf 1777861)) (node (lf 16040911023) (lf 1022435873675477028) (lf 16040911023) (lf 16040911023))) (node (node (lf 55528894341157) (lf 3473785) (lf 8560289137286418513952) (lf 55528894341157)) (node (lf 69823216672815) (lf 15033204832) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909905947) (lf 981886980059775034) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072821) (lf 1022435875420307518) (lf 2072821) (lf 2072821))) (node (node (lf 12550791339) (lf 94564711235589) (lf 8560136023695180660784) (lf 12550791339)) (node (lf 5436416071) (lf 8265105209906579554348) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738332016672) (lf 1135026961187111002) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 115457101795695841518534718) (lf 8117360102938608271372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 7969930265536739541004) (lf 286731)) (node (lf 97318390243469) (lf 1144009971924451374) (lf 7674692312553558081592) (lf 97318390243469)) (node (lf 1663051) (lf 1144008871808630828) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 1117019159478976612) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017446539126980612) (lf 3260721) (lf 8191102048734865047574) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1144037459110920199) (lf 8117540284307098763344) (lf 11879686289)) (node (lf 1071978771065159822) (lf 9298194936729743179822) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941731) (lf 1130525562327777302) (lf 1941731) (lf 1941731))) (node (node (lf 14698373275) (lf 3195229) (lf 6789194540624220913696) (lf 14698373275)) (node (lf 136901614297257) (lf 112162400469046) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215052822) (lf 9371864823832450269238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177937) (lf 1022421580829409328) (lf 16175177937) (lf 16175177937))) (node (node (lf 100617059377319) (lf 11543830572) (lf 7674701308757696561188) (lf 100617059377319)) (node (lf 1564849) (lf 139654889193596) (lf 1564849) (lf 1564849)) (node (lf 1567320846287716428) (lf 9150566957436944203852) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 16577781943) (lf 1130524466708447312) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 188423) (lf 3178765) (lf 6936696425724523053070) (lf 188423)) (node (lf 34637904994343) (lf 1144014369366392837) (lf 8560280143281303289912) (lf 34637904994343)) (node (lf 42336231399437) (lf 1080959575597154350) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 1022395190134030348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11745239183) (lf 3440955) (lf 8117423158830949711894) (lf 11745239183)) (node (lf 33538930286643) (lf 1144046255204073479) (lf 33538930286643) (lf 33538930286643)) (node (lf 16174948557) (lf 1135009369000722484) (lf 16174948557) (lf 16174948557)) (node (lf 8389533805) (lf 1044959918455324698) (lf 8389533805) (lf 8389533805))) (node (node (lf 1548429) (lf 3359079) (lf 7674692299359418548256) (lf 1548429)) (node (lf 105015911211163) (lf 131953878499386) (lf 105015911211163) (lf 105015911211163)) (node (lf 8191327264458147414166) (lf 8486511180285328752694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 1022435875017654328) (lf 811059) (lf 811059))) (node (node (lf 3288670245) (lf 14630469637) (lf 8560118003799113007142) (lf 3288670245)) (node (lf 13624713411) (lf 1008900880973856812) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 9298276018015710412876) (lf 16980353229) (lf 16980353229)) (node (lf 136904835801273) (lf 7674485122781442850828) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335889) (lf 3293463) (lf 7969840194643703595022) (lf 335889)) (node (lf 131403519221927) (lf 112156897542151) (lf 8560226102284798001212) (lf 131403519221927)) (node (lf 121510062301381) (lf 9297996778346138517550) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500738633) (lf 1022439170599796748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456911) (lf 3293509) (lf 6493974574551758274586) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 11543543852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794259) (lf 1080983764853276724) (lf 1794259) (lf 1794259)) (node (lf 1957999) (lf 1022439171941974048) (lf 1957999) (lf 1957999))) (node (node (lf 2617548835) (lf 3482023) (lf 7674737335355692335136) (lf 2617548835)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 8265060181606887161914) (lf 14564384969) (lf 14564384969)) (node (lf 1859763) (lf 1130522266342981692) (lf 1859763) (lf 1859763))) (node (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560280133385698639910) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 8855274919476792344620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690051153) (lf 9150666042126304673878) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050675347516) (lf 7231862344203410636812) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2885787659) (lf 3309861) (lf 6789122477532624715798) (lf 2885787659)) (node (lf 1450033) (lf 1117010364392734806) (lf 8191345265104976052286) (lf 1450033)) (node (lf 14027415695) (lf 8486484154289517969454) (lf 14027415695) (lf 14027415695)) (node (lf 1117020816129196200) (lf 1130525561790906382) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12215050374) (lf 3359063) (lf 8191327230915257237530) (lf 12215050374)) (node (lf 9076626847213796245654) (lf 136351119769646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2007261) (lf 1135039055815114804) (lf 2007261) (lf 2007261)) (node (lf 1974385) (lf 1044959919126413348) (lf 1974385) (lf 1974385))) (node (node (lf 94569275629730) (lf 3375485) (lf 6936768495413189017636) (lf 94569275629730)) (node (lf 17114325179) (lf 138553498501216) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 9371927876426256826426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 1044959920871243838) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862972516324592599178) (lf 1116987273641295879) (lf 8560145030894435418160) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 9150548925446248644652) (lf 5973286981) (lf 5973286981)) (node (lf 123710025179297) (lf 9371981937213971415130) (lf 123710025179297) (lf 123710025179297)) (node (lf 17114718399) (lf 7674674273965792755724) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8117540246923703418892) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 119855827861556) (lf 7674701319752812838968) (lf 130303739076749)) (node (lf 1679563) (lf 9371981911925203976236) (lf 1679563) (lf 1679563)) (node (lf 107598678076773038304280644) (lf 1144046255204073572) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758472331) (lf 3473717) (lf 7674638250666331865110) (lf 13758472331)) (node (lf 8855234388183685070992) (lf 131950455947364) (lf 8560280156475442823248) (lf 8855234388183685070992)) (node (lf 53331750395977) (lf 9298276001523035996206) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958115) (lf 1022413882771505178) (lf 1958115) (lf 1958115))) (node (node (lf 10805797005) (lf 3277151) (lf 8117360113933724549152) (lf 10805797005)) (node (lf 34638710399019) (lf 12214632502) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311441748119) (lf 8486466144289054965814) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145137) (lf 1022435874480783408) (lf 16175145137) (lf 16175145137))) (node (node (lf 127005875298467) (lf 425989) (lf 8191246171619522560036) (lf 127005875298467)) (node (lf 1548465) (lf 7527055302971760164908) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9298167931624653324364) (lf 14832853197) (lf 14832853197)) (node (lf 66527500640313) (lf 1022438076188426328) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1237127) (lf 3293453) (lf 8560009904213916385294) (lf 1237127)) (node (lf 34637770711055) (lf 963872580610506757) (lf 7674701321951836094524) (lf 34637770711055)) (node (lf 51132727140365) (lf 6863008546213539004462) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 1022407284762116108) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3195197) (lf 8191237156723686408214) (lf 1140973581)) (node (lf 11363716799950966136882) (lf 1144050653854679160) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16175079633) (lf 112156897542196) (lf 16175079633) (lf 16175079633)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 990895282853200012) (lf 3539303) (lf 8560136014899087638560) (lf 990895282853200012)) (node (lf 9224227824150619963546) (lf 117661435084876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798001593970114710) (lf 1035927976699265078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 855787289937690684) (lf 2056437) (lf 2056437))) (node (node (lf 7046832169) (lf 15033171975) (lf 8560136018197622521894) (lf 7046832169)) (node (lf 11953832472922519257092) (lf 1116987273641361452) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825498701911) (lf 8486484176279750525014) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 8191029985643268849676) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3244315) (lf 8117459183229922230286) (lf 598057)) (node (lf 105015105904807) (lf 1080976069815566412) (lf 8560280145480326545468) (lf 105015105904807)) (node (lf 130306155323533) (lf 918829988206706734) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807456308923179341512744) (lf 1022405085873045518) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940557) (lf 3227975) (lf 8191102050933888303130) (lf 14026940557)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1080987063388209204) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 1022413883442593828) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013838499) (lf 3424627) (lf 8117504229121800667168) (lf 12013838499)) (node (lf 1548461) (lf 139652339056726) (lf 1548461) (lf 1548461)) (node (lf 16711950553) (lf 9298077849736501100602) (lf 16711950553) (lf 16711950553)) (node (lf 8389599349) (lf 1022439173821022268) (lf 8389599349) (lf 8389599349))) (node (node (lf 3959808043) (lf 17046757502) (lf 7674674293757002055728) (lf 3959808043)) (node (lf 127008023060679) (lf 8043699245025388494892) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332689952801) (lf 9372062999808240975958) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980549869) (lf 8191093036038052151308) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10403029131) (lf 3227943) (lf 7305631311597431685142) (lf 10403029131)) (node (lf 62125695672337) (lf 119855827943514) (lf 8560181070686570725444) (lf 62125695672337)) (node (lf 16040845521) (lf 9371927869829187059758) (lf 16040845521) (lf 16040845521)) (node (lf 893027) (lf 1022408384944848918) (lf 893027) (lf 893027))) (node (node (lf 3825410071) (lf 3178841) (lf 6789140497428692369440) (lf 3825410071)) (node (lf 31339772813353) (lf 12482723892) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106587207) (lf 1144052852273938484) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992432) (lf 1022420480646676518) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11544101029) (lf 3473789) (lf 8560081973902582349860) (lf 11544101029)) (node (lf 105015911309487) (lf 16643981412) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 9371954898024021098554) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800631) (lf 1022438074846249028) (lf 8523800631) (lf 8523800631))) (node (node (lf 26941055082509) (lf 1144008871808172039) (lf 8191246178216592326704) (lf 26941055082509)) (node (lf 7047159881) (lf 981879283478380588) (lf 7047159881) (lf 7047159881)) (node (lf 15101305041) (lf 9372063002007264231514) (lf 15101305041) (lf 15101305041)) (node (lf 2089209) (lf 7674692288364302270476) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 8560280119092047478796) (lf 1597579)) (node (lf 8707655931444491223180) (lf 126450682724359) (lf 7674728341350577111096) (lf 8707655931444491223180)) (node (lf 1663171) (lf 9372062976718496792620) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 9298240003512342544486) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758734477) (lf 3178809) (lf 7674674279463350894614) (lf 13758734477)) (node (lf 3557187619) (lf 139646433263623) (lf 8560289168072744091736) (lf 3557187619)) (node (lf 62128917192777) (lf 1135007169977434164) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859787) (lf 1022421579353014298) (lf 1859787) (lf 1859787))) (node (node (lf 1548443) (lf 3473761) (lf 7305739403486046912544) (lf 1548443)) (node (lf 32439015923739) (lf 138550679928886) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415303) (lf 9371909859828724056118) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 1044959919931719728) (lf 974965) (lf 974965))) (node (node (lf 8486322021408760414342) (lf 12482723847) (lf 8560280132286187012132) (lf 8486322021408760414342)) (node (lf 1515681) (lf 8486285994806401679404) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 1117004865827799116) (lf 14832853197) (lf 14832853197)) (node (lf 16712130793) (lf 1044959922616074328) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 204807) (lf 3244303) (lf 6936768483318561112078) (lf 204807)) (node (lf 91277957943850287122169870) (lf 1135009369739460666) (lf 8560145037491505184828) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 819750796404375598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273498665) (lf 846753702403866636) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731789) (lf 3326269) (lf 8117504223624242528278) (lf 2214731789)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 1135019264605519924) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315497005) (lf 1022424878290599968) (lf 7315497005) (lf 7315497005))) (node (node (lf 158336117121048) (lf 3359083) (lf 8117423164328507850784) (lf 158336117121048)) (node (lf 33539064504365) (lf 126457528238156) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426882073) (lf 9150620988537844842550) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056439) (lf 1022424880169648188) (lf 2056439) (lf 2056439))) (node (node (lf 12416524455) (lf 15435874311) (lf 8560145025396877279270) (lf 12416524455)) (node (lf 11953940561512800755716) (lf 7527091331768779194412) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101321431) (lf 9298167937122211463254) (lf 15101321431) (lf 15101321431)) (node (lf 2056411) (lf 6493974566855176880140) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646727) (lf 3244321) (lf 8560262105793049591822) (lf 1646727)) (node (lf 131403384938639) (lf 1135019265344110668) (lf 8560181067388035842110) (lf 131403384938639)) (node (lf 130306960629901) (lf 8043744282121173909550) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803303) (lf 1022418280012775438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 3375437) (lf 8191183115727181119514) (lf 1812127763)) (node (lf 105015642841239) (lf 102266258800686) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832836805) (lf 131948912345140) (lf 14832836805) (lf 14832836805)) (node (lf 1974511) (lf 1022421580024102948) (lf 1974511) (lf 1974511))) (node (node (lf 8338730055520019054755) (lf 3375481) (lf 8191327234213792120864) (lf 8338730055520019054755)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 9150548933142830039098) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566517) (lf 1022424880303865918) (lf 8389566517) (lf 8389566517))) (node (node (lf 11611234467) (lf 918828887084204039) (lf 7674692308155511570480) (lf 11611234467)) (node (lf 15503909063) (lf 9150503889449974857772) (lf 15503909063) (lf 15503909063)) (node (lf 53332287299617) (lf 9298167939321234718810) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529118) (lf 6789194529629104635916) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11476787339) (lf 3440941) (lf 8191075027137100775446) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1135026961925505114) (lf 8191345268403510935620) (lf 11216124826914795094032)) (node (lf 13624729743) (lf 9371954891426951331886) (lf 13624729743) (lf 13624729743)) (node (lf 1007727) (lf 1022420479572934678) (lf 1007727) (lf 1007727))) (node (node (lf 5973155865) (lf 3293529) (lf 8191093047033168429088) (lf 5973155865)) (node (lf 66524279119913) (lf 15033172020) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106488855) (lf 9297996782744185028662) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 1022431475763118118) (lf 16175194345) (lf 16175194345))) (node (node (lf 56628540203047) (lf 3383707) (lf 8117396144929766834212) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 136354877866086) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9224362949183415074970) (lf 1144016568390025274) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114800375) (lf 1022435875957178438) (lf 17114800375) (lf 17114800375))) (node (node (lf 90673421238059478307651596) (lf 981880382318559237) (lf 8560226095687728234544) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 9371927868729675431980) (lf 15638012103) (lf 15638012103)) (node (lf 15101272225) (lf 1135030259721994336) (lf 15101272225) (lf 15101272225)) (node (lf 16980582625) (lf 8560136003903971360780) (lf 16980582625) (lf 16980582625)))))))
set_option maxRecDepth 524288 in
private def p40193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352a44ec9651139500e3b0940192ca255e4ab8732a7ff257447d53fd92d620ea9fdc95d10bd4fe63b986d7091e12342d883c90fce4d9c31053f786c2352a9fac96d10614fce0678066a7e30d8c9f7c36518854fb606c8066a7d716d46da4a7794ee019a9f4c8691049226e962889a9053016441488fca7cb4f9441353e787e603f42ef854b095223ec9f2c95d11d121ae4ae886aa7c7034403353e1852a0a4c03353df850a4f763708268a7b71eec2d692aca7b303c417953d7835e05a29e4c7bf0afa15ec34d93c8a7ab078c0ef8022a6b30ec41d684f2927f1ee41b1892091e32594478466b899e19aa345c68b0dea4d6449f53d381b6019a9e8c8c511694f3e1418264926b253c49a53438d164d0c45853398f720d8c99c497d87be18ba3f0c97d11561ed43f0872b06414f36974896ea7971bdc1378264a7931d0c3f953c7898e16cc2b553c5869a043c9ce53c3869a4e729e0c7730dae1f7a9dfc69f0e9a15fa970c4210d51241648292e0a77b1cf415593bb89e64ee61e18022a76f1bb435453b5895e12329d9c41708c14ec62028066a75f106c26785970afd4aa63e092a906724aac155937090a725ac42953ad827a0fa49d5c861275320a402c52a98f821a9c0f581ed25514e9e42f88a392ba228a9d2c1c70ce14d06153934091ff23fc453c919114d142e263850aa72f15349cb53a38da6240a9d0c6d30fbd250e4a1868aa73f1b149b7c421270525c63e0875105564dbc2c0481b903625c29a9c7b708221aec9a94821904225bc3e7539d8f82079c1b68336a737079c35449038f6e241448192e0a73312b43015397899a14c29c9c6cb27254e560f083512727027c110490392061f7c410871f12de1f329b2c97f12054b863db856f0ada1a049b241118f82044421392e127251f963da87e4a7271f040f6811106714e461ef92a4a5b71f0496d538f8dbe4c32490c7770fc524163d9897d1302208440d896f120a4e3a40ec81d12414e3e2b7856d0cf21c8c3e6538d8da61ddc3ef538b85ea4e2613783a2a6f31af49bc87dea70f134401145358f820dbc3f9452f8a6a1d0c29753858db61ed43bb83670fc14e0e36f86a8a7031ed43e6888726ff1ed43b986d70fc1189e3038626a6fb183437283df0f1a18d29bdc54d0c054d5e20b9356a6f3221c3e953338c1a18440ce52b3a5661f7a46fc4432666237c3969377904224fc345490b903a242a9aac7c126a94dd64b98904a6e7108c20f8022a6e3109c9b7c42500454db620e841900454b8e9718904a6d70d4c364821ca6d318e431153679266260a9b2c7290fbd4d8e3078611004523864a788e0a6c31bdc9afc97112e625229aec1b9036645ea9add2af128d4d664bf8946a6af1b2c9865355869e1f629a9c981103624144be882112de16243e687230ad54d46369934f8f6a1f829a6c1e704d14d2e051848c910f4cb44be481f903e221a499c96512654d260eb823aa68f074c138823a9283250434553458d1624249a1c94f12854d0634e869906d60cca99fc29104394cf61ab821ca677027c111533985420c8299bc1d705420ca23efc7b50fbd4cd624a86f4a66715ac221890312fe237a998c8d312714cbe481932d92fe25ba442c94f11094cae3da81d706ca090c3f38885129e2612994c19b0dce067a993c785061a1ec2992c30700b22294414c94510514c8e03d844b01414c860dd815302e54c7e4b6885ca63b02fc09d531b81de1e4407852a58f1e4a9298cc7450ea214b2289c5130a361d4a98bd317221e06e488d5317836a06dc89452ff8c560ffc97f531582a605c2989c03903ba077c0ce5311837a06ec10e5145a62245341f6915a865f0cbc8a983e522990cbe1f583f12289095e12b832f02b207ba988c3f507e2451a23ec47d261e0f8423883ad08c14c3e1fc83fb08c14c363e081e10d514c2e37284170d514c2610b845701414bfe01c92fea60f06d4181530583ba1b2c981c41b0d514c064b6888aa5ff067c01083e0a5fb00ec1ff8066a5f718343de87870ea54be620487ab0e2a19c2434c96d10d14bde0dd803902a6067a97ac24b25dd4bce01c92f1837e019a977c039037a0682469c96b11a50c461888066a5db102403352cd92ae25944574593899e164c3df85bd25994bae3768492a5d325fc455418d85520c2c0c682eaa5cf1ed4150877706524b1c3f052e5a5a21782971c81b13014b863a88580a54f4a9c2c052df87b2008a96ec7c103c20d2c19b43598d920d6411043258f6a0d9436d81d70fca4b1c19252bd8c0a1d8435c92bca5b70cd419b873d0d2a1f6296cc84b12ba20fa96bc7910ea54b563df841b0afd4b4e3dd86c708361f6439d857ea5a34abc48d52cf8f7e134c2e192cd884215e2965c7bf09a6170c2108580a5931d7c35e83450f9d4b0e3da92c8915b1ed4961882112de4aec456881b13024b263f187e50e3e19d43e752bb86461c9495d52c793024b164b988aca5871ed4455897d06461cac3f152c1853a0c8295fc7bb0b5a1f6295ec1670c354aee192867b0f9d4ae63e0834d06654ade3da8903120a208440d896f13021f3433a87dea56b1ed436d81d30fc24ace3458981128325cc4a052b18eae1aec3e752af92fe25f2956c7670fb14aae2bf875106714aa62bf92a789ae008a952c60d0dce066431a52a38f161fca335c5990af119a633480650cd5) (ReplayFast.packedGroup 6 0x525603e80b2a927206c4b05491839a19b2a47c7590c761e6aa46c1e10671522e134826b03ca067aa44c8911049521e0f38332a90b2094448827ea9071084267859b0af15206408883ca8ff211c40c547d895a105c244547b85120a1c03354798b0a10444a754778b2e51d62678578a88b1614a225473853a0ca2a38c58b28df1aec3e6546d8eae51ae35d858928c251a699787cca8cf14642ad5461898e1624a22c4110ad550de0e18176a8430a3c1468066a83710442b75419904a2244140540d8d76162c9c053fb89a615e29fcc1cb0cd94f9e29d8798a7b3075c194448b8d36122a9ebc3ad07c14f1e31d8798a6f303ec99253478f6a4fe246fc7b711bd4cee012940ca66f1ecc9bc532d806a519a995c7b328354b9ea1f93d8a54f1efc95352bb8f664aea960c0c727cd4aae36d932a88fb00ec23e497f8f824aaa4b9c36325cd25b6303946092d71efca2249658f724b024b1c60728312576362943692b700e49fd4959854e50824a9c7b52659253e3db93c6929b009c9eb49458daa4d1a497c6cb2675249e1b0933692431ed449046258c0e189230bc6050c2d1886303862082d7009c0b5416d804e05b20b4c02702d10ef601483bc877300a41dc43b780520eda1ddc0290775023e012808e81230094048408b804a022a046c0250119024e012809281db00bc07640eb805e03aa074c02f01d1029e01680a6814b00b405240ab805a02aa054c02d0151060e0188182830b00c40c24181806206020c4c03103110efe01483be830f00c40c343cd80660f321e7c033079d0f2e01983ca87a300cc1e847e38f6a1f8a311c6070c45248e4b98926905725fc41548ef92fe24ba475c97f11dd20564a28814919b25144664879928a21e2436c94510d920d64a28834911f25144474841928a210246cc94511d5235e4a288d89027257440948cb92ba232a43bc95d10ed212e4ae884a918b257446b4899918a2262441c8c5110523d649188f491c7248c4714943929e250a49ec94f129924a64b28962912b259444a491592ca24a2461c8c31229234646188d09277230c49e490191862402476c8c311d9237646188dc9233246449d48bd923222f2448c919112121ee48c887a90df2464437481192da2042487c96d121d23264b688c8916f25b445b485592da2152407c96b101d23064b588c090e725ac439473392b61cca416c9590e6520ae4a9873280b320b402c482590560162411c82500b120664118058802f206400b4815902a005a40bc817002d204e40980169023204400b48b5916a23144c487e6a6d31b44303936886431ee419043298f720ca2191c7b906450c9e3dc83268f9b1ecc3e647d58f661f523e9c7b30fa54ac63d992b08fcf1ed43f3456f8f6e15ba2b9c7b70ae515ae3db856a8adb1edc2b645718f6e15c230cc6050c31186e302861aa897183ca25541f8c1a507aa24c4af28914e563659394a7bf07749ef531b806e4c6a994c03926514ab63dd92aca6d707849b5531583764c5212bc08304ad4bfe0e092fea613035c98452f9839a4be20cdc0390335067601c819c833f00e40cf41a38072068a1f0c03b07c11fce3de87f2a5471ef495141a1807206822bec7bf0af915ee3df857a86771f0419d45818f7e16022bcc7bf0af115fe3df857e8cd71efc33552d38b3a4b4a0afc61102bd0ece30783b28c6b183431a40f1806e03c2079c03701e502ce01a80b281df00dc07746338c1a18ca318c60d0c6118be306862e86671f0419943358f820cd219bc7c1066d0ce63e08338a5931ecc96447d98f761f62a2ec7b328b9515e3d99456a75f1efc9d753bf8f7e4efa999c0392665203e4078016a8cf02cc03f80810d510ec61f0860f07621d4aa32c6a103da07ac3a9946389aa008a043c6a10d3e021c9b154618dae188aa2fc0350072099aa2ec7b70f7235b2a2dc6b902ce07f2a2ccb6f0b6a2d8aa2bc7b70f6a37e24bec7830dbe183432f897ca8ab00ec29754538c0a181c7084dcb8ee61dd46e55451a5424674309927ea89f1b6c36b8c8ea89b452430990fca8970ff420183b2a8931b7ca23c417091d51163b284cf0ea5510e3c2943f05d60c3e1878066a883017400d8172a87f00dc01c82f2a85322d4462942890431ecc410543da78250ee9578924a873181c36c877b02fe188aa1bc29104491f863d987e0a86b1d7435a87cf8f661f3aa19c8971103253c44047d18f661f42960c1d7258150c610286a8a65b131c2dc856c8fc31f3c99687e0a46748fc3099232915716e43ef4821904222aa28ac5150ea550be0bc8264a85b0ab43a9542b8f72075c1b08320a85326249bf492b9256253c44b487f9252259443f5427910a22c24abc965098a255a966d2cd0e6550960b38edca847069c783540d80b250340495421861a0dac175541f8dba18c2a0ec94f1255506e2c385b526f120ee016896b107602920a1c8610285506636b8620904f2574413805890cb23b409e88c310c94f969f28058a7d301649f48168a82f24a44b28974a7f7092c0ce48f791ee211e4b5884692ab25cc4aa8732a60304f49fd884a9b3316246cc483190624c04140541586822f32a09cbbb28230d045ea540f87de152aa06d3f5104923ee47d895d2817217c0a254098b12161c526488d914622326dfcddf0b7236faa03c13b263f4c7c418540586ce313a9f7ccff27de)) (q (ReplayFast.packedGroup 6 0x53022b8d32f0ae159ae3b785870a7659a63e694930f31599e14d877d105559963108799079214e4296566387be59860778536acbf0f2424a8488acbb23bc4b7565b92ee24f437a49718b02109c4b8565989a614b2455c7751155502e413940aacaf1e14aaa56558c921e62b29c2b30c3116a62d492acaca31664956564f869e5542985c60d261555563e09554ac9b260cb25c9290f3159269e88989269d5916b10861884fb022cb22827cac8f030413c808b2c8b4fd44455643ac421e62b20d34f0d060c82b1fc79b2c7b24a44a5563b8f1a18bab1cc2a7066524b630b843d11c624b2b1bc29b105558d620283c6ac671b4c358849b0de958c60ea8320ac5f18dcb16c26f0ded58ae0a9819aac171b4c3b586492c164d3aa65c7512bf6532c19c53b3895a4ecab14c3c30765586eb0d8984ac4f248c4a455a9ab52260ab12c6490c3258843cd56238c92185ab10c92312c1587e957934eac3b18e430b561b927a1bdab0cc4f32c2f1d0c3d85615a55e1f7ab09c75f06821f3ab08d35b0fbd583e08793aeac1b134c9f2560ba6b61bd2b04c4c32c0f03442495605817204eab01d30b07c1578620b86ed2bc121161e588dd108958063738264abff007406680b3032603baafed5ef103111ae29080f088c719b4a8d867288bf11ac3498462889b117c22686a890cb031c43284a2abf70aac0f58338abf321bc46755f78c3e060aafac021078d57ce002808cabe3237443e55ef908e03a2af6c6950d4e119a380c40909861c2c38086a891f7015c029804f10a323ec2a2449191ba2142245c48b092142f6019802f2179574e37187f290cf574c43355eb876e234441c55e981b6130aaf3d5d9098557960748013030153862cf94e0a8ef106ca3b54478dd2511aaf1c68d0d36119aaf0c6cb2a6d577e31c8dc8907701cc41d55b18d5e56c2aeec78f0dce066431855db8d261a9c10e55d98892115c35442f18072019c0c780ee85d30bc43a282e8abaf105c23355d58abe2c4aae9c8730305574606595acab9f1d4cae6c15702e5572e1708752922f21bc41b486b90d620cc04548419082245aae4c55f0211571e006808cab8b0614ae1c87310cd5706163814f0309215e0358856ab7f4fd441e55bd80d6029a42bc0a52b7a20f2084c0df021203ac4258856ab7b4fd404655bb8e9e1d0417755b98e4e1cbcadbd34f2b6b4b1c19055b3838605caad8d3610f9956be07a958f01be20fc42580ea802b4ea402c884d11ba03b400a83caab5b01d405045a7882e169ca6155ab89a614c2ad4c9290f35535e2dc94d6ab4f16d462f55a58ede14ec2d98506ab47494c92485d7226156862db85b91bb5567e33a934eab3b1edc3da8df6ab3720ac4af5599a82e185aacbc72b064156567ac85d31e91564e06f80e8ab2302ec05c9112ab1f01cc052558d818e02f481541878352061aac5c3f31f2912960d384a4ab133dfc780861f1f3d197641289190cb9561e88b92010bbe47ea9ebc3f927ad56164948982ab07053c0b45581841e05c29f5cdc527d636f2abfc75d270155f63f2957ba5a2179296bc7c1054e4b5aabcc1e1066d55de39e8338aacf0a9cab355758dca065c31a55738db61f9aab8c895056d55be15382ecaadb0d3cab4556b8eae1f42ab4c2a706d60cd2ab3c37703ce0ceaab0d3a92ac1559666b8dfd02ce300aab1c76b0fc5558647e8546aabf5194199555d8eea1f8aaadc7290d0215aaaacc98712f2555e3f287e30cea1c7c3e65555854e1d4aaa9c76b2a495546153836b0665553e372878d07be18baaa6c40b0ce5552e0b387610c31552614d9400aa8f1a24194554586822592aa1c7a50c5d55061a594daaa7f0d2445e8816aa7b1db4a00553b85520672a9cc1dd04d154de0ee86a8aa6b02fc049553382ce0ad2a8ac6bb2a2954c635a86bd181154be375837b0fe554b624a848caa574b8c2b75529a6e61aa2a93c75f28e154963e688870fc5548e2d2880ca98f1b94a6355218d0a15aaa87c75f0d7a543aa8fc0750045539637594e4aa3b14ec3ce551b8f0218d2a8cc6db1915545e3af92b7a56e2412a8ac6bd17b9544e9b39438aa231e34318550f868a1f52a86c6070ef65002a85c1ed066d542631b8630aa0f1d7c3e85505813e1b2c0ee82830441540e415896eaa031cb44a154ff87ea53f606393aba75604eaa7dc75728e153e63538220a9ef19f43ef54f5a65e15baa79c3c309e553c626794eca9df1ba43f9488d911a0a02a76c4210af152361a8948ca9d71ba424754e9871e1fcaa73c6010bf6457aa72c3750fe5538e08792a8a9c3106ca6154df83aa0cfc19354dd853a0c9aa6dc1e106654f9620d859f0afd12969f284a4a9b3242c4c387e2a9af1dac3ab94c0a9ab0d6c95654d39302206c3e654d18d6a1d743e654cf8b5e1f62a66c1eb299707b49c354c98f1a0f7c266854d0a59531e1ef8488a98b0db4a4354c38d96027c23354c1a56e15ac33c86810f9a221c3ef54bf921615b2a5ec4cf09e552ee44387cea9731b9c31754b782ae05baa5ac10f069a4aa2a59c40b0ab552c63e793cd064552be371878707fa102c31754ad8dc61e1c31a862f2957070433954a9899a13caa53c1c10335529646583bea9474dd42b554a1876e234402c549f8eb2185aa4ed32d0919526e3cc949991de257a2cbc4cf078a165c279549792aa2602416c90b1059) (q (ReplayFast.packedGroup 6 0x3b63cb8306802b00cc27f80150006000442680ecafcf00bc07c8826afcb06b4309814f02d55f8e00880a68c530704314879f0cdd5f86349848eafbf1bb424657dd8d8a1c72bedc0ff0f2e152a005c0291196209c00583b6afb3033ca4a57d78d3a1a9c249531fa63e4c7242bc43910ad52b6a568668afab1a3434e821cafa7223c43057a781ae5e9a976c1cb25d95f4604280830d515f3e23686a8af9b036c0e58719052d5f2e06c84c2af931aec20885890879226e15082cf11360c82be3c10b26c55f16067932ca5b3563c06f92d884d7018c2ad426384d61a7413153778c0e1b449bb57c38b8234cabe0c6950fb15efe4c487e4af7b0a9c1b59540af7725dca0e861aaf730a9ca43561d8d5a5872bdbd3a125a2179a9eec28b27b95ed61d0871caf671abcb0957b18eae59b2bd7c1d712e55eb636e862eae474c6cb918752918b2314bad57ab85aa03babd4d3f52efd5e9e22980a0af4b5d2c1f057a380d602dc04657a184121aa2bcfc14f03015e7601483ed27515e6e09e97999076216ab69d6d301195e5e1fe8066af2b03d4bab5793886e215ab66d6cd16f95e4647684a2a3a7477416291d2af1f01b4bc055eb886a57acbc0578d88121c2c339422589820f1a10dc21b0d2a0892bc5c8d307955e260768491079d5e1e42688d707954b6696c80e88f5f1ebc1895785879e5ceeb9d83baaf070e9c1e556d182620882420d6d1027516ee05e85cf0abe029442085baaf03030c21a808caeff01b404657618f12171ca7748c591d2239c46293f52ec20f9c1e5577d8abe2d62980c0f5260203aabbdc1cd00cd5de62cd9777899e15fabbac0b710ad5dce3498492aee301ac05b80a4aed75d8cbb5576f82764e9c183576d90ba04ea172c2df05ca1d4abb5c85d02895da60e392fcaec74fd44649762aecf133c2bd576593ae019a2fec4070bfa156abb1c439076e5d86008808caebf055c156575d8032019abadc3e709455d6621c808caeaf00bc9d543af875e0f1abaac7830f020f82ba9c033074e5282ba8c1cd0cdd5d3e6c98ddb0b1237faba6d3d72e971b94318574980f201ec354574790be04eaba2c3a70c3e0f32047c06b086a023aba1c4cd0a6d034e0698066ab5b115cad6574188de11ec354573f880e17ec261573d87ca0e9c1e583b72e77232446a56f58dda5bd2b9cc7570f9d5cde23f84850d515cd612482550d515cce27f80eaae63035c224807b0141245e04889172b055cbe01083db03395c060d59700ae5b1014339572b8062229e41288a706055ca601883eb0c3e2094b93c87b03095c9607a80df260203a2b91c52301e15c860d882c506055c7e210857eae3b067400e80b2ae37069c0a7816c8007235c9d4800307955c663618468a5db036c976571780520fbc9d4571589fe3a42491c619124624c2b89ce490bbe392a7b3cf670bbe3d8ab88cf9f0baa3e9ab87c07d26c556be05c95aeae1b3a9c2ef8ea2ae0f1a84b83570b806e00e4add5709817239a2b83c2231b9e0882b82c6f31d854afe364873906ba4afab81c4350186024ab80c2c306055bfe31c8da6addf183466e8ce10c82337ab75d6eb1ef60fb47ca5423adde508c77756fd802605a2b7dc7170cd15be616b819eadef032cb7ac07501655bce05f95df80da022a6e7c6112b65370e3068dcf2bbe370a676cced19d15bc67a385df1e995bbe0d981ad1da95bb601480271dc15bae1fa83f11ee54fa60a793e8add302fc0638e48adcf1a5c34f8488adcb3e542ef8f9eadc75b8c78f81a91e0d5b8e0db81ad1de12a1e0188a871e0d5ace1fe96b29f373e6c7638ecf0ba63b0a7cdcf9b1f1217547c84f9b8bbe175c7cd56e1ad622172b6fc94311620c9ab6ecf8d2db71bcc78c4dc98c1a37046e486491b8d582e356960a91ef03ac47b854499db18e467656d999be18ec67356d7a7fa029ab6ac0bf00da022cb69d31f02795b46af7885aad9f1844b4d4e039e621e5c7cb4dfbad9a37ec3248e02ad9b18ec3208dfc91274ba444956cb8c263afab64c0f501d55b1e019802f1d055b160629418ad873adc2ed8f30ad831d043a6853308e214c2b5fc7410e9e1834308819f033a0df417656bdad7a177c2ee8f96ad7b3e342ed8f88ad771844b5cc1c702e55ade2d996b5898e15b2b59c60d0c1e14641f056b1a7ea022ab57c44f2d5b10041e356ab858e39cab54c05911a20efab53c40101ae114c26154298c1a017c02e866c95170d94a148964950f18345418a870c722a2ab52c19f04c95226a448278ad474c8413256a181624d8ab4fc3fb09255a764398818ad3707140b956999f063e6c27f8e8cad2f01dc9b15695821a008ab49c6d30ed64d3a6aec5b90b6a35726adcd5b0b6e3592414c8290a8923fe18388ff0a8d5a46346869504d15a3e46b88fcad1b056c15648cd8a4203ca295c8cd11f91496292852b0ea55a2e0df819eab974c6cae580eea34708dc8d155a5898e5692b44c75f0eba30b2b43c1732642071c3185685855607ac19954a78c6a529c31756838d96088a841d18322d20b2484156238eb2588aaa1c7812a861d4ab40cffd231607dc8f2567f8f461e9c3a9567d8e360e8ab3dc0cd292959e638987070d5125c63a88970acef1a9c0f581ed254d59d62638572ace70de495156718eee4d3ab0ad61512bd59be0e28176a9831dd426394c0acdb52ec3ef54c18b0e) (ReplayFast.packedGroup 6 0x43cc76c34d2ad163ae18582ecb1230c2cc4858e9853a075c193538b8c8261dc9c586f6b047167cc11496586822592c73c29d2a06584ac72c1dd05065802c71c6ad1285638635e980ab1bf06f414b58dda642099ac6dc2a9004504962bc81250b0163662d092ceb1af1714a7758d582024b2ac69c3df0f1a1b94a5358d187be529ac67c6db297563363a287f2b19725e4a3758c982fe189a2cec59d0fb1631ea0093752a41631636f84af0e391cce3da8732b1871b6c9a758c1a55e5a4aa0fc78f283d5fee36986af2975587eb0f896eab7322bcbfd4733ab721ccca0093d12ff7260cb2055b98d0e56e2a4cc63b291e52644b644c189824bca4b2d7fb12c94e6e370939ab0271b84c0952d386aa043c96955d78d8612bcaeb58bf8b8e2d2ac5ec4af3177105c23258b9850a07749c958b7895e105ca6151f98bba47e2b39c6e92ce562d6a3f80eab1670f74a5358b1981218ec60858af86f6521ab1bc7712c6d62b6371862eaa6f1b2495f9536b0db61b407558ab8c6e553a21ec8e1087962a63c782eab14f05e4a0f553d8c0e54f2c52c63b1b51226644c897ab1471e44a3258a18d3e1d4ac4fc77926d162762ca857cb1371b94317589981fa5b52c4bc4950c0562563799272ab571e0cad558938c6e624ab17c1952c5d624e17a87b08773184c1dc589181e20bb2b0bc73b2c2d1e063c0862eb11f1cf43a287b0b11b21dc0c2588b807200ec31a58898d4e087ac43c18110f22132c28c6d130a162162088442a9c70d44a71588382f2189ac40c153033961fe36886410eda188ac3ec681088561ee0369879817e5b4ac3bc6410eda1e6ac33c60730cd61d643d8816b0e704042be5829855260a22bec4210b7a15f2c38c021285961be35c8616b0db205442652e18dda4b82c17d5dd305e4a92c35c6ed09115c960639724b0d33fbc2198fecac4f589c37a58678ef25002072c0e50a6d5426442893d04761bdc0bc9508b0cb1904708586390de205ac30c6e30f0e18c2c2fc6930d4e088ac2ec6eb06fa4a8ac2dc1790c6110b621686f8b0b31ac43568da0b0af12b4aeb4ff1a44e10d47f853038d864c0aaa4c7712a9161563c6941eb0a70354050583982fe60e2c28c6410ded59de0f3833692e359dc4b883389c3f385431d8e1eb09f1924711584d97022c7c0bf8af08897112c22e86a8ac4b1ab4b12584b8d1a1a6c23057c1af820ce2c24c6d50ded611e3c08630af730ddcbdc584587e65e46bc8805887bb00ec1ee8022b08706fc0ce58418c72389a477c8ef128d60fe3768264a93b1a7435086a7293958060cc9600b07b1904709583b8326098ac1cc76d0da2190431194990f3560de35981feb06b4db42335833acee25c419d58318326008aa51c8ab098e16e4a518980b05f07341ff8672b05b507449e861903ea1bdac15c1990f1e5774175863705ea1e6ab17c6e704ca58bc318582983ca064c0af58278d064d3ac12c6b50eba1862212c4252d2a15f4213802289af065c0af442589ae10942bc58238836027c3658468a9eb10442c494f529a160861ef94c72aea4dcac0fc6ad0c92507449e962308661bd2c0ec649303756a4b4956df8f725b7ab0dc6d30d5a5a4c324961ab033074ca2d58178c7650e29e5c6e72bba066431b93cab02b1b840ee82850d8a0994990821caff325bc34197f8b027077436286a88b4f12b42d354e38b2a538ab41c7610c92601a9c7c6c508424e3aad9c6cb2d0656cc110563fac7e1bdac04c6b90ec21924c0396212a95248e356863912466022c08d5852d25603e1a281d304e24b24a2d888312f552eea5d934eb01b1abc3af876b2d2619244c2898313025074494881b0c321e6c15987ceb017584c9e69544b01318e4a1c5631853a0cfcb18580785f21dc43cd48ff81fe23faaf3c0d72bcd557e3e0955ea68f181c9a353bd8ea24ef246fc41111bd534e35794d2afff1abcbff401587d20052462c0c311895d4e1f29752922f069c48b5729835a5ca2aa1c60d2a85000e0198002a8cb1f04a3243b180760ec2b24c7772c9114ae1f4852a81db03fc0764857816e215a980c0df26015c8607a97208b7701cc2dd57b18ed65ec2bc9c0bd2f255d8e05f97629abb03d409e4d5b9aba356ab02c0fb2c0956e633e95b8b0070a84c0158018dc66002b38c6d32ce15f6e1fb97daa7db00dc9f6574587e25d12b99c0f92e65023e05e808eabef03d4b6a54e7835a57da2f8c5f129cd523e3b6948eab5b032cad6572d838e5cb23d7c1cd0f5d560e0d39582ac471ab4b1157078d1e5c1aabac78f2ae9601605b95bcab03070cac05591817a5642ac6c0c92b1954563579514aa631abca98550586ae54124b6c77312d9258e3b9896292b706f44ad49598f0a2562493c7b9124d5b5e05d827f2dae2222b7ac0cb2de958ae0dd962aaba71e1cae945a98d8e16a2b24c3632c924ce2c01c1d506c60c82c00c787294d02160428112a9a7534cb3857ffa97659c2bfec76f28015fee9e8897b0fa15fe69748320afef15bc97187e6afeb19d433d95b68a471e3c31a40ad8f1e1b941ef8635032255d4aa782a70f8218343d595430cca0bb4291946326e6124c056975cafe7072403357f18dce18cabf7c3c7003e0282bf6c1c302dd5fae20487190a8f072c339452b81f20e9c27f83bb0a56151abf4c3f30192206226ec4dd09e21d4ab47d68f0a89)))) (q (q (ReplayFast.packedGroup 6 0x24a44ab8c092d062de2671c3632d26260c489991b3006338a489c929181a5a0c5dc42fd8eae534cb49898312522614a0e86d30ee2586cc0e960b2c465954c0f80c905fa0becb8b89130b1965be1b19693130624a44c2941d0ee20a843dc86050eb2586cc0e960b2c465954a0080c905fa0bec1f784c7105162e6cc09977068262e466b98b9330265dc1a08757056e0d8c3b882a102961694cb799a1180232eca82809f185e657c09b59a1b2ee0d042c98cceb2df6604c5c99770682279c5da58b9b3021d5c15b83630ee20a84cb78c0110166684cd198b91675668ecc0880b0ee2640e1b19902b343660440599a0aa8f551c2b9596fb30265dc1a0880b19960adc40599a305221b14cb786e103ba517ccd4c221012a669e3df936325c165becc099770682166c3b8996eb34b1ad430d596f9856075ccb759a3b3026686cbb8341333f279c5d7598192ae2e1c4ab880b16dd609e2cd996e9813164c6684c018d761624a92946f2c3e159c4b792af25d2609a5fbc1d73342103cc9a4bdb884216f42c049e7868665da4abc2b706c61dc415087b917ee30243699693130a260c4c3941d127a20742d487670b5a4f6c35586c912ae30042da999f13ce2f6c4f4849b0b0a1bd437c85e133021792ccfc5b52d2626049629375130a1b4c0ea991b0652666ca228cb698031ee4150877118120d8cb498983130a50743b385ad12ae0adc9ed86c9100a667c60049579252255accfc80506c63024c8d980319a9660632a8653018a667ac01c75906c65a4c4c092c5130a1b4c359980298130adc1b185a927b6200c3648c091b3a2f74ca08cba98132fdccc085b5127e26049629375130624a444e8985056e4f6c36486ab10060d8c1508411288a1cb4cd08c092c622c12cc0c2b727b61b24401880506c637f46019941330166863dc86db03ae250aca0c75905420be40b39631067e0ad44574bf7b2820adc1b1877105421ee4cd09693130a260ca0e89290ece16b49ed86c917ee255e302875912ae6652cd0d94110062d7a5fbcbf732363332ccfc543275566763ad980682f71dc416582cd0f3a05ecc36c0f930d9666e396856933331ee40ea86b31285665e1b19693130a50744c1877105421ee430287592c366074b0596232802032417e82fb093e0ea4a5059419006168440282b70ee21d9c9ed84cf0d261b2433599350b62075449f89851306507444e89293282665456759418ee2133cc9a81d503ae0d8c3ed82a1328230265d08bb518121d643b882f9300e1e741658637316214ec0bc996717d9600ec169802b32b588cb2a83b50a7213cab2ac7592ca954de3dd9536b3271d64c165991980a58c466c598f880213cacc6d86302d5662eb188ceeafef0ca434186892fed66260ea8ba4b30f193c1db59858eb21adc30c5983a6ea15bacc0c80319ad65fe0ee821caa731bb4a9c596d829e65b2cbec53b0bc10ade19e9977056e0d6c584428583ba1b84142826491674f444c488b31216131c2dc87e732f71a042b959798d4e099acbbc7710eae654a15bc75b056d65d62da9444b2e713d40845971829e219c0b6596f899e1084c9a596d90f621bc0c1948f02d556e624d960a856f0cf43b88363054256e444a82f9056d65ae1ef8536b2a70a841b197f50f9e654ca5d596989021aa2cb3c78d0dce18c2cb2c0610625658e10182110d51609ec138328b2c31b7431943d78cc21e3436e83d70c5d657e08097af8db65ebacaed8d315d5656eaa78aeab2b3553c59658978f321bd429c9896883b025c20e8466b13b043cc4e59578c82258acaac595259d52eebfa94bab2a725bc34192e926711f560eb87d4aa6f1bb4a9b563b8dce58eac68c6e52bf61e34c6859518c822da2c97c85b027d1f5619093cd0fa9587ec9786770cfa587c3e659419c16650460157ff8da65ffac2dc6e30f0e616ac16c64930590ad644a82b4b29f2f349648ca8b29b0f7431a594b8b4252d2ca4c6af0f994d1630386d92689533e36394ceaa071814a8194d0b28f0f641d95945aae225d2c53c78d314d650e1b398c2b237646cb49594183aa64d61b182a10af215fc2d88101326a1f8a8bdc16722f559260ea9648b27f05fc457889d059554863208771126624a4c3f82c30f3505064ba896f28024d94a90413f827e01340a0538b8da20d5c9c5562f83ca58bac9ec59f316d64ee1a294baa9a71b4ca69593989a6170cb315937927e631c4c1867d2801590e32496432c4564d69638328acc71e34b3159338d060ca2c98c17f30fd64be3d98955280226044ba959eb25b1904310592b8ed64e824a9c95325c74b8c45559298da622aac63c7b70fbe260cc63898090ff1ab4138954b10fe516ac93c2711e3d626e3c7989ab24b0d94b49492b82ce552c49582ba8b3b1b1c2ce4893853a07540b3832711260aeac91c29d0ed656de1b286db03ae56da158c61905621e6a2b6d2e30ad9648626294ecb23f5004483856ab23b4ba4492591b93024b14b1859198516098ac8bc2a7322b0d34a625913818e06e49d55911a59e046c965590f8b3e4b3ac86c81510c1642e34e8220b2131b6cbd8590783260baac82c6bd2f61567eacf87ccb2072b9c57f980b06820a74bfa59018c7625b2c7fc6c5044163f62c192ceb1f718ecaa558f98dae189ac7bc5b9169563d61b298c2b1e7204446a83cab1e35ee4b42819cb1df) (q (ReplayFast.packedGroup 6 0x368636886f499c70d8461a4ccfa9a25974c0b4ccd86ea5d82613cb810c822e1a606c2a1285530060a58a5b8b7e4e62510c6052b3659524f9c1d70641255e3c6996a8cd719ac427c69325590c8ea0b87cc863b0eb41e342fda58a4dd4aa3417b92ae0bf42e5831d109e05ec19142b78dbe12320bdc36313024b140bd9631056d244e396944482f7260c494889d02f60c7417e895706c60a844898c0d13e630624eec49b0d621be2427c31d05fa255c1b182bd109e260496282a10ee20d8c4c1889d2e2e28843dc86050eb250044ee892902f60c7417e895714b607544f9cbb90eb21dc417c980705961e74a47863702f214ec60a985517e12776262817b063a0bf44ab877113ba10a42cf841b326a07544f99997183127760bd831d12ae0d8c4ee998b18312ec636986f494bb1ac45f04a2192ae0c740bd8a2114b71dc4c134a2183aa30324f3d54f1699277618e82fd12ae0d8cadc8a5b332d24fe3df860d0dce4c120bdc31d12ae1a1c0bd456188ee1aa20bdc17b063a0bf44ab8363057a213c15b898312520bf417c87710f3a14ec2b0484f927e4dfc2db8b8132722d5215bc31d12ae2c220bdc31d12ae1a1c18e82fd0b96255c19182b703e20c7417e85cb12ae260c4c08895113a24a4962945916c60c744ab83630ee20a843dc97f7326e2c2408281030992131c3b8971705f2601c16682cb0f3a03e407581ad109e0ae4013817b32d915864c18929113a0c744ab836305422de45aa8b090ee20be4b419807291e0b2c5c38637314e2e02191d459127d0ade15b831d12ae2d8a15bc95713ba0bf418e82b706c61dc415087b90b6a161449f8da114ba296c4c2898313021814191941d12524b14a008dab0ac2132426582910d8a0ca40e8867b03b6076410e8017197e05844689807330e186a4eec5ab12ae0bf42e587db0f2a62dc4064733882e11a218ec31d0b361cca18ec2a10ee20d8c17e875713ce65dc1a0831d13ba2ec45d486bb0b1610845104bb185421dc41b1875713ce65dc1a0831d13ba2ea46008bac9723161c2c58bd693bb0c7417e873308361efccbb834113ce1d5c1b18771054227745d886b514420c8c5da84cf275e64d408681d103ae4d8c98186e117211cce18e99770682279c3ab82fd06c61dc45d8873317592886b0f84c52a4a1f342d8896f0b024abc9748a208e671ad43994c0992c2257c40d92af2b3d2fdebe9813a94434d3c08099329423040409b48178dbe54a218ec31d32ee0d043ab82fd056e1dc440b49fb820227662108580902f0d8c1508b010c0a1ad439988170b1651c4a92896f0b624abc974934f0d060ca40808afd1173166cbb34817902e16ac2cd8cb2902f205c65d8cb31426133c45c8c2732862fdc4c248b98d8a0a440ee99a8902f205cbd78101275e62dc6674817aa0a30bc6148291099e106c9c981d132691cce2da85872a490c763b8836305fa1d5ca6983230b16161ccbb8341063a040465b93af19990c76bd7831c8ac71efc9704323ad26260c494960b0bb2595218eccb72a0a30b217ec95706c662e4b498983130224a440d831d05fa5a0cbd98dfe85fb255c18e832306c662e4b498981258a0bf4cc8432385fa0c74ccf42fd92ae0c7466c836331720a843b8969313062274b8b831d06460bf466a432385421dc41b1875718020c7465a950532050c76150877106c662e4b498983113a5c5c494889512ae1ee46048323020a040c45c831d05f21d6cb41991b300e0b343ce86550ca623dc26387332a920d04304860b13e6205c437816b05710c7645c98b912ae338c45c832318120d8cc5c9693130a1b4c3dc87572ffe279c35794d3063a158c4a18605176122e64ab88b90d0e07c4604832302060414150877106c662e4b498983113a5c5c49488950f72276417c9683300e0b343ce86550ca623dc26395490c12182c15c8027331923de07c88f693b322e4604832302060414150877106c662e4b498983113a5c5c4ab87b913f61ac44ec873330c650024fdc8b9064604040a58957056e169409b809f197d276660483230ac215a4264872d1172040c082814b05421dc41b198b92d26260c44e9717130a1b4c4ab82b70f72250c0ec831d0b4a44cc09f8a21321922e660483230202052c150877106c662e4b4989831302206c15b87b90eae1abca6996131802160c2b081372802027c3028cb68647255c4ec83230d0f1d6c584432393b20a841b198b92d262604962832903aa07640ed868706465ebc604877113062274b8b892912ae1ee4a0084cb0992131c45c82f9300e61dc16682cb0f3a195432980f903061514480887c93b33024150836331725a4c4c092c506521dc43ab8c010cf6206cb0989d92f5e54fc4fd9505142154fe150877106c65a4c4c1889d2e2e65bc2d38cb693b30a841b198b92d262604962832903aa19ec604881b2a7e584c4ec82a106c65a4c4c1877103aa2274b8b996f176154fe15083632d262604962832903aa255ca9f875b177154fe15083632d262604962832903aa255c4f981d903b61a1c19197af0ee2260c44e971712521ee4a0084cb099254fc40b82f9300e21ecc3b82cb0caa060ac31c1f10c16182445cc34911722884409553f93e654fac01c02730c65c6ab8bc031005e0b3aa9fc9f52a7d30261b198b92d26260440d8c090d5e584c2c98afc981362e41b196931306) (ReplayFast.packedGroup 6 0x5a549df5a7f8b6637a2d3ec11f025e021ac1ed83d0c9218e4712583d8c1a60f470d5a7b8e821ce42ab87b0841b184410697ecadbb5b747d257059da65c1475a48c19dd2184c7bb4369826613ca11cc0fb264a0c1c05c80c5113e08e411e88c103ae0da2a4dc76d0eb218eca4d8622b4f30cfc67857f98dca5fe243fc1d310fd69de2049a22b4eb33d4672863b19d569ce1e49366b4e3101c9f15367a7824d9cc5e50fda1fa445c0fb8fc6b4df5dd411e57e18d1a5f82d29c4cd34a569b6a87941731f169ae266876725ad69a61ad93daa9af131ca6b5a678d761d5c320965b28dd5dce3469772b3971d5cce55a31884268c2d32c6e9082e124a982c587260a4dd440d94450e4668d29dac6df007600d420b93b4a78f1db49e35a638dc61e1cc455a6187fa101c2445a5fa2ce187c8a857c58dbe10843df871d2f8a1232d2ec65f0f01696e44c82bab4b300dc01d8536b4af1d14b305481a9020292072c77302fe4e141b38985130624d444e80e5317969562e9913ab4a71d9496b5a51ae6a4cb2d27c4130ae510ee21d8431128569363c2896aaf9f11ccbe7579780765e5ad25c0cd32ca0e8ad24c4170786651ad23cb1d06ce2bbad22cb610b6a2e32d21c6c90fb169062cd92ceb47f260c44a829d067e1d84d1ec167057568ee2639866afc71af4481405980b2209c46e883f2fc60f32120c417095a123211cc2410d0608e2a13c6d9284d68e61a181d506ca1f8636d87e0b46f072414b55778d920d4c0f095770fb164ee35e993ab46b1624a375a33868a59b2a85c0b3292a542ad18c6e9092522ce0e1829685fb16e426388b305fa0ca44c086830fcd68be9bf936712d968b61fd83e0b4571c943e75a298b36628626794ec8b031efcc508580b44f1dcc3f358278ef6609ac71c60531c5689604b8468904325bc3e9444590420c9a21fc4450cf210fad11c60d0cdd621635d8589310967c6cf8896eab6b5074aa547e18fc2688c39295b4b4474d3c38f87e0b4430d8cb385a1f8d5e1f3ab20c7772c8168763928326a84f0d84606817f284e08ead0dd63127a225ec9645a198d5e602a9e7c1dd279d685e0e68312b42b071c0b85a13855607ac19d5a1182ce3b7acbdd2af26ca131c2dc997b1155683e2d8966ca79f1bac9e754d9a9b215baabfc6b52afd68361b8947b04c95fe61ef8522916b1cc43948365116a4f62a5dd7f529765fe43e75a0ba54a06642418262b413553c5885a07a62a673e31a99cf0c6168162eb92608583141c28583cd058212440745a038c6e1924c038e1eac3f105cb0f55c586de5d82ac1c14f2b8a560a9f4c03127d168069e69434b3ff11c41d953e78ede4f9aa53c6dd294d67f636c8620b3f71a3424456658eda5992cfcc6a708c1374eaa78dd2b3ef18dc1e49806b0231dacc0859f586ca2bc2cf9c97712ea24d449499010586523ac08d8112ca967becf78302b3e34abc9c259ef8ca206c4c1259ed86ce33fac0fd81f294567ae1ec8488b3d303ec0a293a70605679e2df852cb3cb576c36584608a2314f41e68510b3c71dacc9595852ca9678663395dd1a39677ecad8ae2b3bb1b6c3ef59db910e1f92acbc3650fc94ce66208363189948ce3f287e30d06565a436d23323050b3e43688a481cb0b3c1e480e4a59b1ed415092cd2671676631c8b7eb3af18141a1999912ee50d2ceac6d30fc9167e2cf94ecb3a718e46d059538eee654ace8c37331ad4c0e3709302b39f0ffc0e38672b39b24d431059cb8eda1abc3209668acbb1abcc3f965d0f99672607b88a6b38f2bc41388ad6ab531dacad4992ab38b4d6c9a7532fa65e15cace1c6410c723862ce0c6e9091166fe1fe83e0b37b1e0c3d859bb8d8e16a40978468b3730f0cc1159b7876a13cacdac29131fd66ce1ab9814b36352140da81b70f3566be09584f2a8d31aec2c287290e3e51a4a2255598b0a4d4caac87e312161ca4cba59ad923a246c9ba92af32ea1ca43f159abafa2044acd4c07d02255e460649790b3471024bbd59a18da6528accfc5b7326f1dd49d0429f81c60a7c2098415326d665e0dc998d81f64eaacc5c5b928d5661e1ad85a8b303161ca68597f880258222b1c1e50ac565de03383fd080e122acb8c3d3091565be07e81b7275565b626685510a6165ae2d681368e6f1b9439a87370c624c2c0de8159048a066aaf2c77f0fe54fa60d393e890ef212c43b95e4b2870d542d4593f882e12bc230482d8f6e51e4263882cb26f205442c8106856b543c1a28167056a25d29dbc1e7276d61f6c3e86f4b197242cc6559358c6e64cec12941729a15f261f897c8800323dc0008828b23710444a158fb834e65c2c7cc6b931f54e6e3e0939a87730fc41dc58bf8b8262fa981c7bf260503b60dc80eca98316d4a6054c98b7e5322c72c37131c962f63b998f8b0b31b0cc5e569b8d5e616226bc2a909ad552e35c954aa733055cb4d497f8b420d5408783390e7a4e644bf572b804e5caac86c28332fd640e0308672b17310442c2844286bb16b41ae98ad8d924ab2c53c6b90c76552cb10948eb0c718ec70b5827854264fc6065817849a18cac03c78731595fde1ab8c20ae2f0d84579561f895e1222acfc33f184153b62e294ecab370f6ca53554986ea635aaa3c6410c76337aa9fd375129d54a6019802f0a1950ae1b08aeca7331a4c3ec5305923a1782970d3cd1819))) (q (ReplayFast.packedGroup 6 0x4de467a43698b020da41ab8bbaa6f325dc4ba876d283a24d449487990f36185c31293e70a8203fccf783a72f16227a1b4c5812fee1d7c2c0830f06d221fa607c293051606721b4c357181e1ad43068c17067a1d3439c8807286a307c4bb89750eda507449487990c2e14e41b445818e9e1d0443f85810d4255446e6868f043a0e8c1af837126f22c2cb688d89305a69eab68d2c9068a25bc76e92e902ce58c46bf5379981e30845dd8ba717aa381e35a980a9bdf3cd47778f5d056607d45dd4dcdae161d043a786110c1e05d499082eb070a37326f4c7410e721c543d84da9836a0314140430f90fe201c1874d999de6187c794465188a60f1a2f4cf810bba3df2227c60d0c1e14841f0430f96f60c3c43f844f0e821d3c2c0c29305164ccc6cc444f861e5c2cc3c863710fe1d0434b874d0e9e1a3c308860f0e721c7424a880b089e14e42f4858329a225e440e863f0c762db42f085b1348a5a542c0463f8c1a2e0a2f4c5390c6e1a3c43f86970e3a1254b8582bd0ca202246d4863b0c7e18f45598ab516da6a44a688f311e3225e440e8de90bd136a624a86b50d3e1d343068e07351a53444bb897911c220742f085b10af237bcc5c84af1b51194629c86370d1e21fc34b871d092a1d74b8582bd0d3e18342738469314a4de431d864f0ca22a9c5548e07351a51c47988e4d1e3225e4060881d331a17a29bcc75d0c1a38945598ab516da18fc31e94710b1625e47988e4d1e32207406093790bd1113e43f86370d1e1a5c405871d2e160af430796d108020f1c227845334ea18ec7019a8d8c1a6a04d465a758c1a38945598ab516da18fc31e9a753523161cd408df6b4eb3cc47268f971e3203fc0609324b14b62946d856d18e9a1ce42799a750d421a3c30881752da21d043a7838526420baad3ac7390e9a13cc34786a134ea04cc10e5a758e721d34279860d352604ccd4a9a74861f61e41ce830f35221a3c350860d0c220c2c1ca817334ea0874d499a95868a5092d49cc1f0c76305a187c87f100e6a4a112c60f080208941875a93873a61e43068e1b0eae1a3c17a86a10c220c2c1ca817334ea554410e8d7f181e0d0414e994525916a46403887eb51f5f1c19c587990fe38743068e270c76201c715495b8e821d3c306861105da256cadd56cbad963ac2c20c127022a021a47fd6f11d7521fe3068b8911fe21fcc1e88012e57610470e487fae561844c3c887f1e6a6a3c95f81751dde0acc1ad8f5cb51f5cac43f8f3530f223fc3a0874f351e0bac9908eef305a0acc1ab8f5cb51f23fc1b58d89070a23fcb95887f30f25c2c308860f1eba0cfc6108dcdae0e0254011487fb0f25cac47f8b890e821a843a7868f0c1a19a4b5d8dcd05d625641b8887f27b60e3c6c4821d350b60b46109a7b867e3b7243fc33d06ae0d6c6108e1d10fe326a6e6d72b0c1a19a4b8587a91b9961e6c3c835b11fe33dacdbceef03ee394ac3cc8ff19ee1a3c9ed572b91fe2e24306830d2d9e19a4c1e8eef2e5633dc95f8bbb072a3d740fa839d1e3d5cae1ca860d061a19a45c4983d2d9e3bbc47f86a10d1e1ce4aa88f5d2e5660b43ec838b073a04847b78f1f1d5e07d418c8bd4b05b38740b38c20ae573d74350868f257e08741118abd1b120e1cb4b8f6f06323aba47fcb890d421a3c30686af11fe0bd418696cf0cd260f4b95875f305a55447ae8341068a2cb46c38bd50da21db410e826f2c7d60b61ca88feae5760f430686692d9e0bd435786a10d1e33946758cf50eba1b44c3b8395073a259c7ae821d305a2eea99ac60d352537a607d80c52649378605882689b8b24f499a4d99871e0baa47fcd992e164d8c47f8ce50f862e246e2983d101a386c79a85cb029616941808de11da53716672875f2e164d8c39c932734f6138c27385511c026a04d128dc51bd2368c2d9946a9b3323fc672970b17121abc3a0874f0c1a19a43d48dcd05d625641af8371352123feb858b890d5e0af43a0874f0d1e18349b18d990c6e19a4d429a8f0f2a20243d499b701e213d46e682eb06e20e141c89a950dea125447f891512ea53442c19a81083a364247fc6370d5e1bdc37a80c9092a1d74c128617035e0fb447f8f2f1e9a3b1c78082b301f65caa6e6da8526c61d3439c81c126664ec42798121026202c40434d99ae164d8c3e18dcd1e6a366440685cb0296169476980fb1bc337840348429012e61e47294de181f6172c308860f1bc20f1c03283e307f210040b98f871f2a3bbc01980c7352f009c0d8940a9bc31a5c34f874d0c1a183c39c84f30a9a15542fd85ed07c212226ccd70b26c61ce49939a7b09c6139cd408fa5344a36466c885871b3136466f0858b1b21689634f868f34496a3670385871bdd3736b8593630eba2e2434f868f0c1a60f4d46863934f6138c27385511c0e6a046e68def0b6651acd128da8b50318443079a80b52b1b543688c90b527339431c8cea86470c8c30b5a87818a67a247fc1610a721bd437b80c9035e23fc75b85df350d6a46644980b1afd6a3e3a0874f05da56ec1b89a88b51b2e2439c8637264e60f21b4c3b506d166de4a4881b129624543a687390eba534430b8583336d5b6eb6d8fa4b517059c7775a8983824ccad43ced91e5e3adc795802701fa0fcc2a588fd275200cc0188f291de6070497e5a858c1a6a0e03180610cd960f6306983cb503) (q (ReplayFast.packedGroup 6 0x59c65042f785ee0e5c1844a9d8c1a18440de819e8c7b18f475b4a0f941e3bc2184cb0b06120bdc308834d06ae35fc0ba8bd502ce2a72184c2f7061221fc308835702ea2a9c1c28f0f1dbe4d74097811f1c863a7c0fb8aa980da591a553c2f706ae2b64c168b7a953b0e1476f4a0f858e39e231fc60d0c2207040cf42f7861218fc50782f71e71289e52280a685ef2c2c43f8f23144e0c3c306861105ee2a7477b819f0346097497a92f70382398c7868edd1eba2a9c74e96971c8207dc0359646954f01ccb6b8a9f8c722dea54ec87f1e460c3c16380ef1cfd29169fe885b0275289e01b80391539283e3478a0f2882289c9ed8abd068a0d046e68a44941f0c2418786970d421a3c30686110c1e248c54f9707141e0a0c10e92f72a3e099a507c6a10e9e326c61a8341141e314254fc6a10e9e27e4a628a0f941e0ce24fccc211b12567c67b458190fe1602491c87f0c1a184495f880302ea20043349a850b033dbc1c785808c9f39dc748861f1d05191ec9a871c8c7b5aac759430986121834308830f044e068c323864f0db205fc77c838f07220e1475989f91afe362431e875d02c2248c6c188071016361c6bb8ccf0bb6526a4fccef71de21a843a78339153e047471c81f913f12a7e3a786a106721a3c49bc11d0441193e184860d15562cb43278936953b39fc1638ef6926f1834709874f0c2255046758c1702ea684240fc6a10e9e0e3c1cb83328c9f0e14c8e46478c1a1844187822703464afc4018801350a19a47838f6f02fe0e3c60b99271c410c26184881f0c8e193a40fc30903ae0a843068611061e089c0d1887f0db205fca1c8ef31df224c449b838f07224b1440f8ef11d660ca412180c52f325812327c2a10c1a384c713864f340227ca323d2bf0c1a191c709464f8c1a6a72323cc17305a33aa31eced50d421a3c77b821d28210c26113860d0c7a1e54400880735220c240bf93351c250c263068611061e068c43f8ef31df206e41c78391070a3bc47598ef7018a03ec1a08309274e04ea31ec60d0c220c3c11381a310fe6a14c1e88032e563bcc77c81b9071e0e441c28ef11d663bdc06280fb0c9e191c5598e1b156a38ac31e9a8c8c8f18ec3238a9d153e6a3470e464fb07a18345538aa91c263894713864f351b0d0ca0c572b8c1a05fc7098e27266b1ad4c058cea90ff0c3cb45838b35365cac43f8361266a3be243fc87f0d2e0e74350830f2d160e2c132860d351e324464488070c763262b95c87f0e9e0e54350838b066618346bf8b2d0c7618e46c388071b054cd6d4d874f072a1a841c583330d2e0e74187968b04ca1834d469a991e726a34d4d817f0c1a1a5c1ce86a1061e5a2c1c582650e9e0e541999a9310fe6a7cd428e2110025cac1a09334b53f0e2c3068697073a1a84187968b04ca1d3c1ca8333351a6a6c0bf9a931006389cd4ec34119d56a6e43f830f0c1a34f46a1863b0c7235244038d44b5330d84d495a8d90fe1a5c1ce86a1061e5a2c1c582650c1a6a3c6488c89100e18ecd465a93965a05fc628487f8d420e2c34b839d061e5a2c132887f1e0e3c7c7b7822f188a0b240778e90b5235cac7145a8f8c1a324464a863919116a367128d4902fe3262d3bda771d816a16c1e860d170a618c710558bab160fdc1fa8f88ab17562c7cf5a7b87d60fa47cf56af8c1e5abad3bceb30c3e3b4abddc6b50eba5eeca68568b8c1a1844b455a7583f207ec76b5a1788724ceab95c60d2e5567be3098ee6b31b5b2c7694dcd8d421d3c3478339023a373243fc7ab10fd6476350874f351d338e6718cb0b14b352c65083411a0121fed0b830f90fe200c187582daa966474b1856f18816072cd1154138c225fb299fcee51c6e10d47704ab99c8a10dc7b943699d6a07d475d430f86d20c3c0e6887f0d421834186866f34ee5b3c2058395267e554455c8c212d9e0e5476e933f10160e7c75d96f11c02336c0b38c0695730da467b96cf10fe1a8499f955115712eee40d9434861f0da41ca8369061e21fc350874f1eba5b3c7778bbb023a0ce499f9411984260b467b4c219842504a99fc6a10d1e4cfa610c345068632c25ddc30f06d25b3c7778f5d0d421a3c729822303f630845dd955128215f1e30681cd2f8d61e67208f3f086a3d1abe3c4050cdd283e50797c6abef394c74895f71d5d37be71a8eb503ee3ac26e6c22313f327e4be34cf583820672607ceb11d6e0acc75d4abb8816688a2c0c68f0d4208746f78f1e871b018c0309a2286d30da41cc887f06d20e342c08dcd0d421a3caa8821d19ee2ae6d428d88871b1d043a78c0f071a0baa2c0c3691b9a5c2c187887f0e821d34350874f0c1a1ce40a3858105d6201c1cc955115720e0c65883431eba070433793b1081666ba55cc68f0d42087456c458187220da21c1c345024e3b7478681f71c810da6187836919ea0e0c9648977283a552c5bd438399ea21fc2c0838306d207c46e6830f0e821d3c3068e1d15722aecc16954b1dde3b6476b8eb1124a4de407d80c525d20d346c4963106be0bac9d581c1100e0f8c3374cf599ea33da1c1c7410e9e0e0c60782ea99eb0da42c0830f19e95fde78c978b9dd207dc72656d19e123b640fb8e3ca6f306c40da8ed6981f18343088c0e99eb21fc67a880b19b533d63a78741070a0bac0bc8ce50eba183467586bd067a21fc15e8807286a) (ReplayFast.packedGroup 6 0x1d043a68037007614ca084cddf0c1a5acc7b8810900723bec6e68f7b0c3e27026e6c10900ba017c30687a90cdd04263d78ddf0a3a3a0474f8f770d1e1ce476f9363344a042475f81270252610472297071e7e1f6423c8dcd157239965f08b9117b104269b180690f5e377c28e8e811dbe3a7c7bb84f501ea3af475080df021203ac42493f51cca391405f808d0b0a4c02732c7af1bbe147474084f51d3e3b7c9b18ebd1d4201d4ad78e649d7b3ddc3478739023e047479f87d91c8a5c1c6e68ad71596161c5664d259bf62db23d7cddf0e821d3c0788e811d7a3c3c3d782f31a4a3b7c3f885c89a4b3c3c75e80f10f5e56ec02f830d0ab51ebe0788e811d3e1ebcd4093bf023e047479f8e451c265c1c4c747af9bbe172469287ae9a5f29e454485871549349602f8f108f5f377c2e496b31ee23af477d80f11d023a7c7bb860d26c6689477087af1ef6187c69282c90fe23d7a692cd251a5e16146834ee19e4e03c47408ebd1df60b1c07b93631bbe1724b598f710d2e1a7c3088f2302e63b84b76814f1e7238942ad8f73091a102c03a8f7b1c8a030cb944f398ab21ea40338f7b016a5ca2791c0651e231fdc2ad4ebd81e23a046ef86970d42183430880391dbe17247878ebd03462a749b187f11bc13c3e0788ef99d023a7c77bc74d0e7213ca74fc1211d3d3b7e308860f35025a5474fc12b1d423a7c75f4ebdad6600e407886970d3e172475e81bf26661eb471296a109193af63a0874f0fe20bb2420c0f501be210274fc0f5026604c479f8e451cff02fc70994072de5390e38d95e89c4b101c2ad4dfb8c1a37ea43cc8791149387638a86689bbf3de470e8f771c4a3a842af869f0e9a15e434786110e72377c95f87d902ea04a47708ebf0ba239fa6efc69f0d1e38746ef84691c8a3de47bb8e251d42157c3a685790c22390c0ba8ee11cfe174475f81291e7e07ec5c88bfc9cff376c665816717e9390e70e874d1eee38947508ddf0d3e3de42af85792e0e04a475f85d116b1377e7bc8e1d1eee3894750855f0d3e1d342bc86a10e9e1a3c39c8127025e3afc79f83390fb217446b28ddf0682332a712ce25023a3912712ce2b1cca38747bb8f79022a3afc2e8977127fa64ba6aec5d11ab938762718e1d1ef23dd42ea8e249c3b138c7ba8121026604ac0988ea11e7e3afc72280fd1c3938ae01a970e9c4f18343079a2c9c4b04ac75f4e1dadaa384e0f88dcd83f607e477094131e21371606480c71e220e8475f4d3d837a09349994d1f83ee308603680c101152fde30681a5037206d47bd8f110e3210243364bbb92c21e62496c6b712592ad621b8092860b13d4306860f09fa14147ba99bf1ee10b3e18282cf02d12ace0e587170cd92aae01b8086954f03ec519c0c514632fdc13c49319e6a3bbc1598f5c90ff02e40628e5c861f18343348b851c463074ce19a8a86130c34b4542f78c7618e45c2423985ee08e45188b7b06be21fc187860d16162e0c59a9717126228cc56c81671db20c2417c8639171a201c5c44a33861e0bdc1af823914622cd4b8b89310d421a3c141933c94630bdc1af86a10e9e4ae2517c6970d4200d401c826c92631a5c350860d25ee373c132492383ee591a312c6f726be687a2c0c2c91cf50c2676c8eef058618fc76a4239861e08e42c092bf178e504c1cb881f0612340419f8ca08b030c3c6a58239072e207c68085811a8a0a445e3941306860c222c0c239103e0c3c3068d430b02311436c8d3d1a961ad413786390dee252440d98a528691606187823905062f1ca098397103e6294184c30f156634f211cc239061e18346a18a2f146234f443f86110612352c3ae85811a8a201c6a4863b0eda3cd478f892302f2068c97b8227154e0cf41cc94351da625dc4ba80fb018a24d449499b10c4a0fa43cc4581861e0c246a582390c1a350c69e887f0e821ce431c89230b021db43bc8d491a3e15443d8492384723c7c17b835f061e1a5c35082651e0e08bc6224581861e18346a186d11a7a18e40bc92f70c462a9c498833d17750c2611c82f706be0c3c34b86a10c1a4afc4018801178e3514d428f1f04e2311413292f706123bba11cc30f0c1a08e46a58803100219a211ccc21061e34f43ae86b50d2e0bdc1af86a10c7e0994622860d1a861b6431b833d073250d44bb8975283a221449a893d1252609430b82391016201c38a8d351a921db43cc8623045e3c542ef8eb484730c3c3068d430db218fc31b8a2f14620bdc43f8d450cd21bdc37a8795035e08bc1f68ef304723aca17bc30f0c1a0bdc6a18a331a7a248c6a58aab1012201c69a8d450c722ad47b783850b020584c9985830b0e6a046954ab5861e183417b8d431556201c6a286d11a7a18e44048d351246352c51987a9156a30841c783a125da33de7b38ebc98435aec5534ab58d6a0cf41c28399286a3af47b38dc512ed2aae18782f71a7a248c6a5875d0c1a350c6a4863b0eda2aacb7d866910161c5469a96bb154e0cf41c28399286a3af47b189750bbe592a553c30f1a7a1a843478aa6956750946504aab861e183417b8d430eda34f431d89231a961d74519887f1ede3cd41c2838f072216047ae8f1f1da605840da80c5304a64cca0e89670f3264742ed8d01068267a2491c60d10062004d4286691ede0e144914aa7843a2f1cd4a8ca086130c3c69e92bf178e))))) (q (q (q (ReplayFast.packedGroup 6 0x18e469c45818e821ce43d886012d8e1d34299860d10960e142c080fb141e193c17c80c51546502a47ec13900ea0e5c09b48fb9f3e5c547c345819de61604792464fab12193c27f82c51ec1239647e88e50f2e3ca427f8e7a91cb3e24b928e88909718046e18dc905f2366222dce2b012204e401a860f0c2204240118075026e01a41878065078a107407780f109ea0e1415e861102e61d0439c87b12b160244b5e86970e9e1a3c30682eb1a7a067438e822708b6239447d884b095312a417b8b3c91f71d0439c87b11c065b6c5c248e59c923c5477281b71245212e06384371c8e392c71e8e37006603fc0dc8797004e4c92254c60d1b4a369c3248d9a88b73e7c78f8e531dde23ec491430f8d1e183c187441d806a0e0e347860f07f20c3e1e3841d26c5024608480910952116c472839f061e0fe423a884a861f00d42738129024e5c1c34787390fb26a043a086970d3e183430887b102ea0e840a58391155624c4559840108ce1c744068383061e387cd019864861f0c3c70c4383829618341c18be9170a304c31c8c0a97d3380c5c88dfa95670e440a5868f0e7204a43ec81270e821a5c30783c7109611e45594aab8742052c3a084e70e721ec434781290fb2049c34b860f1556100423c83c715671fccaeb880c95571d0439c87b10d2e1a3cac5871d0c023e7c7d28f351eba3e1c7ca8f1f1ca603fc0da8033019207e421b933a91fb3a9c75787971d31239609580908c031834b778ced05ee1924673445b8952024422d810902561a3c39c88e50252045455581270c021f64c208e131a5d12a6048810909522394c208715285123de06f88f6895304240488e8101220424202820d0c1e0f1c25486370e821a5c34f874d0d421d3c347860d2d5e1944300871508ea19b433484790382071c3d485790a5a087c0788e2b05de2fdc47e8ab32da22fa46e88d1d141e09c4633839104c92fa6b6887410e9e0bbc5f48db51b7a34542c3978b141d2fa6350874f0eba61bc48a8975286a4b2419e834306723292559cbe717ca2fa45f88587064523f609485a88123116c08480911cad12a63d597c6841b183455940918c1e024420283c7006a1a7c347861109da0834a8f8466841b183c04884e71d8e10141e384290c1a194438a847525f239fc71a866d1d823adc75a8ea1034a00cc1f480ff1dc1024601a84a90802034447e97f309ce3b1c306847511fa34f4d3b820d1d623b4c3a087391d6e1ec43cb80911c1e059c67448fd8ca21a84347820d043e37bc769860d08ea1004b578ecb01a21a7c3a684e71c560244749857f1d6e4bccd3b8bf90abe3b7a254ced3041a3ac40d98027006a1a5c350868f0c1a184476183f509ce3b1c47e8eb52e0a1c7477c80c909525f9c739936300ea37bc10f8c111e1e06fcb7c4f0f8d1e183cd3b83f909da10741e344a98192139c763803511d213b476585d909524d8c21b80751c6923f676180350c22183c47e80c32a3e38d247ec20d1a7a3acc01884e71d8e3b4c76183f51d6206cc0138f0f275223f41ce8eb709da5f6c2ec8eca9e1f139c76380ff073a3ada77cceb71da61d0439c85390f2e1ec4787420d89da5b3c75b8ed31df21d04308873909ce38ac76387b10f2e3c3cac0820d026d3c3e34b868f2e0a1c745c24ef9ad9e184477c8efb83e205d277cceb709ce0242770c0c1267502463078401078e10a43288e352d5e3b2c7638e2b1d2601b4048883327fe5f6c2e68edf88f23b3a75fc83511f93a8630881f1342a37ba740c405109533b63068ced2ddd212e34f868f0c1e0f1c2d5884a9a5f183401a80391cce39c47368e5b0c3e34ba555c59b277d212e0938466907706a40fc82312c8d116e084860f10962aac76083f9078e10a422d86512eea38d222dc60f07f20f1c214803b01461a5c34f8ec3091e5acc76383f31d02116c76596970bb220ec7494e818d3e1a3c2768466955704243078aab080219441e384291d025dd47234e818ca2028c08a8e138076021a555c10901462392425c1091c26212c74048e5824e04ac472484b90961a7c1e486972695212e3078401078e10a4bba8651074238ec08a80bb0ca238cc5558e312b1e20fc4258ea09557028c555484390f6210a75ec22704626a2471c4ea181be5ccc2738e4a9d071a5c34f848c9cff183473f4e818c1e3b0c2008651078e38d421497749cff1c649fc4e4585ae5a2a709c3c901461a5c34f952c9b8b3e5c27f8e8a91cb1a7c347860f08ce0f1c02f9840907702f4251883b11c9194630784010ca10c8e3ae86b506452fdeb4c8bf709f613f47414bf79efe14147444ab9806e5a5a476c7a90cd10c16adf808a8213384c08485ed1c2604242fd83050f5f1a7c34b848e860b042470983050bda3de2182ce7f1ee637143d78e81060a00d4b878ea10212172c9808bf71d7d1ebe73f8f73006a384c3d78f770212172c9b1806900ea391455c80c3011a20e4476975b1ee23a7e1fe844e9cff384c2fd81089c271ebc77b4ddf89fe4c025fbc14b02111ebe084812b1d7e1ebc07e85f51ee91ebe0958ebf026239140908ea1026639fc79f41098c1a377c3d784f502123dd474f85271ee200cc1f48ebd024204cc09581311d423cfc75f8e4501fa009405f8e132de603bc41993ff104e15142ef8f7317ee3c9cb6782d725f2508a75ec1091ded3a7e0848ef89b9b) (q (ReplayFast.packedGroup 6 0x5f92555c0b911ca39ac43f892b1ce21d0439c87b11a4a176c0988e6c941f02e4733809110fe24ac73886130e821d3472a8a0f080e39ac29984ff1699283e05c887f125639c405c8e550122184c43f804f016a18344f28e5b2e8a187c46d8a9310f65fccae08e5e93cb00e454e97f312b523f6026805111f9113e05a80b910fe2394048892b1ce21844ac08e590c260fec098803b01220ed43a6873913ca113c27949e59caa5fcc4ad8e5f153a396c1638b169257102473f48fdaf0e03aa476d88701d121fe43f88fd11cb00d403a93628c7f06dc0dc81b30c7e3c22425c60d1095228e3068e1c90971c544764109818a0512048c10909ce0242328c6112dc65604a11463fad9e3b5a300d7a9104515165f48e452d8d024608484ed012113060db81af036a3bbcb678f34897f07349d844a59c6e5b3c71e441d837206cc79596cf1dc90c3e27f8544844b00dc9b140a98ec224aa048c0910212183430780a9080a0f1c21496bb044a194408e809d2d7a2aac1879a230cda4bf401b8035005600e43ca86ef0b02116c20e8f891dce3dfc78083e7004e129220ed2c11d463df46ef8e84844b02a430781092d7610141e380910d3e1a3c233884b1cfe23f420e84c11e2e3c6476b80fd0bb6089431f8601034e3bc2112d6bb02121014347860f078e1a7c2338e7f1dae1a8410f860d1146524411284bf150a286c0b389e48c03101473f8f170c1a18fc0778ef12d8239e401893d70c023c4a451c109080a1a3c30783c70d3e119c73f809111fa10a4308970b004601a4b6944c1883a02440548109080a1a3c30783c70d3e119c73f88fd2d7610a430884c111ca00dc077802300d20234419883727ea228c448885d044a283c15e96bb17f21c546054225880a1834a4882252f8d302e15e860d0cd21e5409c8145060e5b0a5fcc60d1dce07dc5fc8f2f1b520c1c37787950cd1239608480a9080a183c1e396bb0d1e1a7c23384c1083a024473f88fd109610a430696c10b024f5c4728ee703ee4c7c0494bf98c1a4be2260ce7f0c1a06949bc81af035219b476c84c11da92396b6388e503ee3ba473a8ee30bb61802472d6c72676024c1f493f51f022174327c5db0289107604880a902121014347860f078e1a7c2338e7f11fa5aec425860d1c96393471d8e3701fa176c0d7841d2d8238c49eb802f1c8e18061f48382883b04242028e7f1c765aec71b81af012203f447e884b006e10747179a7d1d7a39040fa81452fa609e220ec09101fa04242028e7f11fa11d47238033275902a604881090e821d340548651083a180447280bf0c9e38ba472c10901521944200841d01de0af4300860f0c2200dc0118069078e10a404888e500a603f45078e6b1c965b3c16b8475011a3b9c78095891066053cc4648e5821202a43288401083a18043078611006e008c03483c7085202444728e2b1ce239ac7368e2f01e20fdc2ed808d09ea3afc2a248e5821200dc3a686510e82021c327c47501e211e42964601821202a420087390c1e184420e8037078e194434780a334fa1f64b8380ef02ea03c425884af30ae019c30097ab05c60e3c0e74601812204e4bb08601037e06f41d146018e9e510c406441d821202a4200860f078e19443508611083a028c3008175288269f4ad94601812202e430681092d824f5c32785812d8e194442586011ca6392c7268e311c8e38dc2ed84ff036620a2300c1090ca2212c04880b90c1e10041e3842900d65e8c419882f104e4ff43008227014d1076306810901525b049eb8651012218444728e2b023e10745f8d70702e9239604881090ca21834b6093d70c9e2fc4472841d2882021a472c091017e0094306810908025b049eb96c70c1e0f1c21486510c2200d4068802300ce01a40d288e497e338bc7258e4d1c62391c71585db09fe23dc71948fd818a02fc71d48e58b02502c41193f5011a392c2ed8e4c8c9f69ec7bf83f71f0d160607e80f51d11107642596c71ce239ac7368e591c5e395473383f701fa176c0d980bf070713fc41440a981220424b5e958b15562a8c2c0845b015210747358e590706239220ec0910212160434b869f083a03f407a8e89006e23f220ec0a9012204245558aa30b02116c20e958b2d7a193c5f881b3036e0e7476b4bf182122aac5518bf1005a0244b5e940a97e3009c425811d1d2902a6048858108b604245558aa32b165af47388f9f1dde00b407e8027027a216c42f93fd104e180411380a891fb23f418748e581fa009c4724be9806600c477e4ab39b8a3e022c0c41d006a024409c8e2b26c60e5403a8136883b04245558aa3083a1602555c06500ba0c3a551c61102e51606048845b141e562cb5e81090b0239c472f8e590372009ca058383806600ac1c18e668b0302442c08a0f81fa248e07d8f2e8b03024422d958b2d7a042434b869f0d1e183c3278581023a119c1e388fd87f21232472c1b32815212e01380251c6d193ebcd80908c03069499994228b0300b47578e991d2a06e4013940a88b7031cb84441d9c56042401a830f00ca107404887410e9e1834308860f0046116c2c0819d033e09741764581827201d409b861100ca05ccb5e942311fa1604afb99b71e3d160634b868f0e3a1d043a782ef0e9a14cc39c87b12b1616043008dc31b9218ec68a46018e821d3c17787390f6218344728b851a7e) (ReplayFast.packedGroup 6 0x3edc018908f217a4c5431e9087219a002454a8a550c26218c18e90b690ff17bc7db82050062423c85e86cb0d8a18f4866887f07f6218c860800914a921fe10286cb005a409c85e831d216e18b485e8031211e0814362863d219a1b2c2f78fb7001210d452a463d83820ffc315866c8bdf00b481396f7000f001c31e8fb6800f001c0f8802d204e00c4847824d0bde426231ec12f0c79001e31e8205005a409c43f8fb7019601d410c8007014121fe01690270062423c1269099044e0014020964690c70fec1fc90c1086a42da31ec031211e00b4813824d2132089c00280412156218c31e96471f6d18f631e812720fd001e018908f000e0664c2e820500661b2c4fb936713d518f6018908f005a409c12690990c7a218e018908f03e207d498a90868c7b00b48138031211e093484c8227007a00fc0208a3084fb218c09d4007805a409c018908f04ba42c41269099044e001c002803d008218f497b827d03e221fc855821b04f22224429811d20ce0c64083487f86ae09f6018908f0c7a4bdc843802d204e093484c827d03ee07d47db812f215509f613e863d005a409c018908f04ba081434690bd13d627b443f89f70fe657943c489ef25fe1904866487f806200cc9b3427d8062423c31e92f7210e00b4813824d2132089c1028693000a00f40208e8f1d1a1bbcc0986c32ba23edc0fb827c8c7b00c4847802d204e093484c82050d2642f47478e8d0c56433431e98130d864c54ae890871f6e07dc4f4861310d742dc32dc3f9063918f685e8031211e18ac866802d204e093484c89c50de618b623a90c0840b00b48138205015e00b4813820501a243040658fb7019e42640308031211e42f431e819b034258ac0ac862d0c56421c10f90cd0e3a07dc00489ec8c7b00b481390bd1d1e3a34b9b802d204e08140678031211e18f406890c100c242f434e8159033a18ac866871d0012281c1b58373147a2abc1ef92ab0eea29aa31ec63d005a409c85e8e8f1d1a5cda31ec02d204e081406790992162034486080cb1f6e0184018908f217a3a3434e86a702b24a8c0ce862b219a1c740048a07155e0d9451e930d13da17be98a81f7210d002600486f32131081685e82051d1e00b48138e8d090a4cb2102c02d204e00c484790bd1d1e3a3412c973680131bbc01690270062423c85e8e8f1d1a033c0de824d052e0024b9b93130062423c0169027019e09347468e8f217a0024316932c80131bbc018908f005a409c12681bd019e0a5c004839d2145002610a8fb7005a409c0f88005007a010443590bd00123a3c74681f10c7a5cdc10282030bdd18f60f88213042217be8559087056605a2252c4d9092313a43a9444f836a6a1a1cdc6490da61ad43b593a1130a5ec4ad4941d2ca5004e1c980130736049c739439b80260e4c093844f1d8602f41cd444f8726004c0938611089e5604758811d1d26037c3a786a1025e0ce475d868f0e7204c43ec8ecb007a02441da860d125666344728e5700e6129476083a716f212447599a77029e2cb41a09802894b0e4c0268e2708e213d4ae48ece89232a741ce895a889f004c1c981271d6a02ec1cdc8e51cad004e1c98091076a1d3439c844f0182124400999af1d69004e25284912d82389c1c98091076a183449585ef00260af454e839b1ce63b1c7699a771d8213fc6e096cf2d95004e2f7844f016e0e4c0098d3d0736395a009c5ef094a24ac24896c11c4e0e4c0268051009e024431e839b1d8e3accd3b8ec1074e13fc1e7978911b6004cb93463d8bde0e4c1cd8e728bdf129449584912d82389c1c9895b153a17bc1d087410e721ec475b860d1d8e3b4cd3b87971a7d17be4ad8a9d074218f2252c4a5089d12462278491094b030c1c98ec301820e8478a44918122124422780c1016e397423a8f131cf211e478d85052e7a10e42718f18892302d404883b50d3e1a3c38d973f0b5611a222dc091076a3bda227c44f1c8e00ec71883931c6a013404883b50e9a18343078739025604547268e3309e65acc1fe93631c9e0f84034855f32e5113e71883931c6a014402780b501220ed434f868f089e13d428284ff1c9e392c2f7845b1c5e02f405d8e491c76101c712892b13ca1e5472984e31c72187c23484c30dde5d14998865a88b70e4c71a845b1c9203241d08e3a889f113c72480c91c760e4c1d08e34889f0e4c71a8091074e38c40268051089e38bc05d8e3b1256394c08a8e3301be03ac424884d1192235c1e7861f1c722a744ad82f5094a184c1dd444f81220e9c7188e2b1c66037c47e439380a2024405f80b910fe0e4cb748e2f125634f47298e3908ea391c1d3861f089e38c47158e3301be116c1e784912d91116e23a8e470a0a11e4727444f872602fc43f80b91c5e34f471c96e91256394c23a8e470c3e00d404887410e9a183407884790a5a69c40e18b730c2638da1c9c39311ca116a1c9c091017223942278e67074e21fc4958e710c22560472c861300a202d450780370726101c03383bb037a231c72d88d32e890e4e472861110fe560405c8e59089e283c01b8e67125639c402880b507262aac72d8ab9837a019a555c091074e184cb9d974487272394308887f2b0202e472c844f141e2ae47338091125639c430986a10e9e183425984b5155639141c98e5b1cc60ce4ba2861f11aa2cb4434971b067e))) (q (ReplayFast.packedGroup 6 0x16d44c3956312f2161c9d353cf995a2f3caa58d78a74f1f8c3ba93a699e7361460e963119e54e9e9ae87e30fca248438f86750db61f349d353b78b6a261caae53ad8b6a261c490465f8db6197c4be99e0a74f388c9afcdd5192e4e446a3535d8dae689a9a5c78b0b620dcca77533981fe229a99ad4492dee575a2b8c411346a16242b8533186e63f3297fc1bb31014be6ba480a08cc70644331941ea5eb102426144238f1e1b94c4597f907be553c0cb81c1203e518c21194c7092610249f1501faa9e5fe40e0819707be1e3c372988b304214b49b99a7109253f3637492a29f6300c4c3a8f6e946f09c4c244a158f6e646a4f0c027004a3ec47e689e1146e0cfc50a500b858e21027edd657299a55427e8d00b1fb6187c80f4fb1804a009c7e88fd509fe3ec2969c0d5052d4b36cbc97dea5830a7405452b9857650cc10052858b165eea740c02700625a74740527781be041a915c0c5108145d6942843520150e0e07c838299cf45d467391fb086a47ca673c43919cd45d67f38fe308663f827e9c1f903ea3f4a67ed33906ce0d9467e50c1b33a3ca44af50bd8d6a1d64a6899f3270142de3a582ab03c2205a84cc6050ec20a6c4aa508fb3b6687a843c40727a5415607b80e8a07b033cd2550278d72664a750c6bd1d413a661648e988fab0a743ea4d5d817e357217ec77505f940863a89a569f3f009c9f44f978b6a66b27bdc5b52ab116be2d799ba856b1d7c15a4f3f8eba3cfa054c6b901513ce63528f389c8f16147234f798f824eda45ac6db11693dde0d395829eeb1d5cb2e4f7386c2609a449c33f11253c8e3ac8f229ee30f94bc1462d849a18b24adc37712b53dbe0d3979e9ecf1324d2744d589aa651a7b1c4d534913d862e29a309ebf0dd49e74007805e001a79fc7b32a0505063db81409e731a54a4e4f2f8eb2590a449c761112525963af89649e531d6cb1b4f278eb25892792c76b30353c8e3b5981c802b03e400a4f1b80525d4a6e1c435001620cc04680050022370a70cc0f101de048408f8e189cbf10d472f4f1390364b1414e96130cf60c82787d9f128dd3b7eada8984937700d401d848b13ae3b7c2e4803b006a108424686e50dbe1b3cbef8ee1137226b44ca89c713821dd4ccf89851302507449e881b1e1e269c23083b51e2627444dd87550e4a167419e95b725a626824ddc421006a00ec770848d0d9e1b7c4e386e51382667c4c2893d1302206c78789a708c20ed4a0e961d13753c4e35789bb0c723c463ae86169e1f126c35886f50c82272c40089d11dfb549c4cc4edf93ae00d401d8ee1091616c49678edf1372269c4d98f0f1e222744a348efc9e2320044e54f0f9366269c3b58efd29aa274277ed35327821f7c4e086cf1df93c063b187d89dfb1e34c454edf899a3b7c20b803b006a12343728ee108c20ed49da89d7091616c44dd89c71382272ca1e96229df364aca1d96229def00d401d8ee134d13bc601d80370f061544777c4cd0a653b86346869309193b7e01d80370aa21e0c2994ebf81fa03ec3ce4ebd9366161c4e84eaf8bb24562753c4ad28fa122cb7a95e29d4307541a19a1d0f9d121e24399689d3308bc0d488768c9f03f43274e9596522c8c2c58b329d1b07e46104601804a1802744c7130d993a1635686af1a753a060d7822f2f3d39fe1d383e5077539e61f68029018e03ec4114e75804a02dc40c4e6b8f0a1ec2733c06300c219c2731c2e92a760bb26f5c76b0ee637aa721c4071c85397e05f977e9cbb0fb41fa92769cb71dbc29d96549cb324a444e877105f26674165863730b5395611982312375392e821903d045e4152323c6c50442086c34e81610c8d391e24d94790b664d9448d997c83fb1acc0e9827103f9391619f829d02ce1d84d2d4d1585360be468a4e3d81ea03ec8104e3987de0eda718c0f901ee48aa717c6cb03c6026410f4e1d96e22c541b18b288233046c08c80ef01e259ec03e8e19af724b3c0894e1381f203aa701c1e704c937ee3648ddf843608840aa81729b930e2caa04dc5806e019a6e1c029086a0fb4a504dbd8d1a1a741114db5a06e08c488647d58ebe0d043ea4da984e260626d2c75f329136661b0980a9a7b524ccce4d2f83ae509a68ec2a705e534563b0953299db1dbc4164ce7886e47c2608c29d2b6d302e1a087e186ca1f825fcc34b04352aae3ba8aaa97d31dd42db966c955f1b74d2e47e183ae1f82555c5b70fbd2a761a69550952b0a6c4354a6ba742221e443994894ab261449e8bb0947b1b4c37b4a318eba51c2507c6d30d5e59b2503c777259927de2088589294527a60bd8b2c93cb552cb10999c93bf059cc99495b854e4e440cc878f25cd24ae39493a091fb126cb2d48d78b6a64aa444c3452f6121fe21c901490d71814a01486383f245d2386c53b0ede1e72385c6af0fa518f6a2691648bdf1e1ca72431d8eae59aa182c06b016e0c14ade42058b62520a004c6af2701001e018802d217a423c8138205000e17bc7db887f063a1b0c98a863d210e4334316909903ee27b44f480090c26430422890b68c5b033cc6f431da17a21ac18e90c10062423c43f82050c5a4c5484385ef1f6e10d44ef8a4f03ee184c84c870d21990c76018908f10fe08143169315210e17bc7db90bd07f61c4c385831d2132433485b81f70c2627a2316c02d204e42f4316887f0bde) (q (ReplayFast.packedGroup 6 0x6e40da91a6adaf06b40dc9102ada744340d59128ad87576405056bd81f66a5ab57c1bd03355aae0d882c52e42227c450884710d25bf407456a1854e628ab4ed94b1b1d5a66587836715c132eeade8cbaad171e34299552ba6b658ca4acc5b52a56256293ac2f902fe51f28bac36d1ef25a149b9400f8462003a802c495200a45d493a5005886e10cc802568187da370ab35d52112966142b2ec4010985413605c904caca70ecc011565181aa68dab25c34303aa1af4d158320a81b1d7ca065641a5d24abc15083632c81590e72292c8aa27042c0f68337072204da4a4c6bd34712506a89938492271edc24d84110df225249ba8913128158de01a9a70ac5705743a95625880257a2b10c15502dd581639e875109e557de34c86a30919579603e808304d1572601d83ff2ef5214607e88509073177cc4c408f87ca0e9c04783cd11ba20e2adfc7b331cd56f658d82f917092f1e00e82ac972b2f1c5ca419f82b6067aaddcaff16522b34c168b66aaaf1f6c5f29556ab6b0a741508ca0ab5f499c8c7861324b5567e03284c2ab17463c80081f723d1555eaab8bf498c331842dc8c6a97cb562c2da85b717c9562e5ff85b317e5345e3bb87730eea345aaaec29d2ab956261b28c569a1f0d841b28d0e972b2e545ea55838fee17227ebd49d1fae2dc2abdc4170dca1232ab9c03700720ba2ab6c15d0559557e31c8d94aabb0a6c67d555b80720704033415782ae05d2a8ccfd32a3155660ea8328aaaf16e45f34cc3aaae16d42db8cc2aaaf332c2dc8cc4aa77336c66985b319913f5ec7b8b5890c75a0443181f503f63fa2431c8631fad0e1e34a868d04ce0e1c136553383f654b63098aceaa4f018c0328296aa3f1e0ccb65519a30a07dc7fb550383ee3fe2a4ed49d16ca16cc5ab549d8b6e16d45a4544396e22e2424d8b46977b2bd41b38ada972b2e541b38bbc978f510c5e34fcf8052009c0128fce988f311c6bb8d3506c231fa623d49d188e0d9c67d549d86ca0d8c61e4b93972645bca4e8c23a2de2c325c9cadf297e308c5c98167187d53566118b93067e30daa5fc36315e552761b38b34a2df0d941b08b20a2d30d7c8b79169210608bc56e549b83f22b12a48d31502ee0a1c132547d8eee0b2aa32c639305944e68a186132271497692e92730c26464232ec61307e21972a26cd01053632c25e3cbc706c22e9aa21c36506c62e4aa1ec4110b0a15ba508c08914211f1633c87230f8a15aaa19c49b2af550a632f890b32e9509e3af834132a550962d093d2a83f0404a09c59b27a71084bbb4e2186ca259252dc54d14b537de08088b89baf16cc9f386f332f9374e0da940a9a8b0404bbb4c018a9a3002499c75309e60ed404846218c72552a27bc76f126624a4a9e862109ee1e62695c6d931911f5e3eb87f5161527966a28d0f093634d2483c2f90ee21e72416c6b109361bf23ebc8010fae1b241a793da8faf16b43eb87f515b11f5e3eb87f516f51f5e1a79413105a4ab43fa8d2b100a2db44018b850f6e25fc34a86c70fae593c6d88d490822161424d829b13ca4af41da93d3348a241c9b2891b0bc214e427984c5099a21ac3be8dd693cb1614208892526ca4f4a416cd2b1bee0d3c40187f5105a27946e9482d869e200c3fa88050ec2181431b82f71c4220b46e9d41f1a8920b614d8771255a382c3638dad105a374a6fbc34f1bee507eb278695255937de324954b283a259c3fa9683164134ae35c880312fe1fd46f98df70c92552c48a941d1296259ca0f96831a55507e4bf87f5069e200c6f997b9146e31daa09c7f5171a200c3fa8b892ada0d3c9ce86b90fea1924aa58915283a252c4b3999d146e31124bfc34f2ca21a544bf5411ac121222a01c07d04d94fe63688cea9b431ac424d8da0a7d30fbc1dd4ca786c21f525d6cbad0686329a443c887333d4f8e14e886a9b7716dc2da8dbaa7af03d409d53d3820269142b753b78dae1b4ca8c53ad845e591a671cce306c60d9c61253a7817e2102789c1c9038a086a74cce992e8d0c3e07c83e9061d10b6358893d085a250a4acc76b0b6a1f7a49cc3392bf61d3c40b48ed86823c4a455c4d30b86407cc9c487788221b4c455981f13091f76340867d323d1d8ebb080f08e4f043cc1941638ed61dcc3b48b7f0e4e27043b1816317011d8e153876328ca593a0b1c77302c61dac5bf97bd15a225641b5834d16064c541a2918302ce2dca393c7750ee62d3a0fec65f0b6a52fa0b1c76b0eea1dcc5bf82a70ed20d7ca1f81630ec62d3c1aa955e82c71f743b5877316fe1c9c3da8163100e2df20b1cb8116065ef45688b7f12b205e41538163322a2baa0b1d2c912ee24f44428881068a1abc0e9980f04e207f44a186f7306e1be411e816300e20fd432c80c3014a4ff449c40a78b6a197c3f187e51216556a007c1a910ee20fc053800d001e23b29afc0df09fa03aa711c3652ae537460f3836d04d1197e2da89870fc616d44c387e526be16d44c3935d33aa388c32f8b7d0eea1ddc58d93911ba216d44c399d51c46197cab1880117094d7e2da898733aa388c32f86db15d9388e4c389790b6a161caab465f930e16d43f2935f1c46200c4c385b50fc624843ba865ea6bf4d7c40185b5130e372c3f1535f9c46200c2da898726ba25f45c04e23900616d44c39563274e4d7471193b7275a1f9436d935ea74f) (ReplayFast.packedGroup 6 0x3f86035931d144e217413896b09ceb4c5c3778e7501ee45f489084e32e7e44940688857205939d601786ef1b8600447f0973f01a239d427190329fc3138c8ab40118052209c41984392eb20044a504e7580d600944138e75106609c40454fb387ea00bc0028fb3212e426ca21909487eb0fd48f44ce781f6339c7f0802900165284419801120da02347f1506d805245227f0cfe10c02436232acfbf222241b48a28655222557ce41995f2ada747d4b0156a982ae05d48cac6110ea542e68ca90b9004e5e528fad32123410fd61f683f523e9580e0d881b922ed57e61f6940aab332cf424d8b66ab2b07d4567520fa6c61d4a8bed10f0de644a27f7d09f241e48a490f917d1fde489c01780f503f60fc40d980bf342d437684f9229243e45f47f7922721ba00bc07a83f1036602fc21c8600aabf2f1c089437d86fa0ba28b4c0270c260fc4b544e75a2d239d2911c65b075a580a844c033006242227f6c49508be488c7f69221086e1774aaf8d92a2ff45fc0d9922e82cb17742198cb51b2619340b29180a9fb015c02980c7036206e48cf91951fb21774bb5514981f653f27e0c0c3094212747e58fc10c26364a0b6c495228a41f4840959502d944e60d881b9220143e66e781c32b9d41d67e38dc322912ae689c90f8877f00e455c416da0d241ac83a814f0c2610cc0b695f9077d5656834906f056641c2ac8cb6d09362d0aac6ca412ded5296a528832aa7701ac522545f880a196c2315443886a5e046e188330c9a5292a1fc1e503ba05ba9f9c6e933553d2620587a91e922032992d7610ab54c46ca88b6ca53b19149d551fbadae5b4a32ac0f71b85191632a864d0c8a383a8fcc03527e547c6bae80a0a3d347fc1f891f0a2d34ff4c025041a97e3112818d031017e031c7f150319f7e030c8894fafa0565dd47df46fd8dfa40ac05b8fbe9f573ebc81880c3017a3eaa818cfc3016e40c27d7c0bf018e02e47d75023a3ae0b148f44fad9f5a481c2eb91fa9f5b17742e891fc9f531414b9e4fa3806a032c0334f99ab2256348204f938cb63b827c7cf8f23f248027c7c5df0bb647ea37ec0bf01723eb20a4c14900cd1bee37e86750df5189635787570c493e2e3698bb11a2e67127b5c3dd07651cce39984c29ed350d43ae95989ecb02bc06e4f4f817640c27a4c67134c6019a79fc6cd25f13cee01d83f900cd2ad67dc8ab521953cce79985dd0bbe4a72799d2970bb64a4a776c0c50192456a609c6490c72304a766c1f701253b260fb8ace9d8b00b48114ea983ee54b2752c0bb01823eaa1c1c02f07053a1e2e3855a948b29140524e6f87ee4eaa661c0d709852e4e163922a94830e8c1ba880c825b1b0cc9f40d381a629042ea85d7025a138c7c54a4181a63e4c2ef85dd1f3a138c7d140d381a63b147688ec90b9e138c7664a09998654ea3a4c3fd0a42156a096c5d70ba23e3a069c0d31d0e1d247ce85d902563e8a069c12d1d0e172c3a483a11482156c3d68f330f523ea435286990d223c7438e86f307220e647b68a0901a62e4c5768265031e2c6c07982c51d1d2e4e7b687bd0e961cfc35286910f82089c1178f0503764c447769891172528263de874b0e7e1a9434c87c11342517c504943f22dd034e7ac8f6d1e3a1a9434c869101a6019c7288221019a07e4737826904662e82520c7bd0d321a443dd855908165ed44064749825a1efc3de949c825b0e443518699091e033424483d3298e1d2439f9a591d0e1d2c7528a410b9e174c7a4812d00ce3cec75498eb1e92173c3df87bd0f76172c7a782a122de52fc5c78b651706510c5c4877b2a0a1b4456c8b7b33ae159479f4f3b819a1ef43a5873f0d4a1a6434887c10f760a4c38e97692ab609941cf8399043a0bac4fc8f3b0d221a9410e87bd0f822e4c8b44f4f8f7a2c827a4c7bd0f822cd2520cea50d461a6424780cd09120f4c74387bd0e961cfc34887c10f76172c7b68f49073e3ccc1d08a41101a1c747a78d012ab60baa520c3a11e3a06d406487bd0f82290c5208795100e360c24f86f31f521ea47ce80ff264a3d3eaad82c31e093d267b687bf0f7a1eec5c78b650b0e3e8c1cc8f590632046c7564ea58d461a64247848907920f4ca6387490e7e69647438ea51eda3d241b28363019a0e7c7a7817926ce2c64575818f00cd3d3e3a5873f0d4a1a641758add074209927a4cf6d0e961cfc3e08b2d26ce0e7c0bc8f3305d60b0c5864ea5819a1d2439f9a590f7e1f042e785d30b6a2c9c09685312f2e3a94754c12b1ed53a963df87c1164e1a9434c836506c62b94589818f341904b62908f691f3204640968ea906323d3a743c7bf0d461a643e085cb1f263d242da95951d0e2c9c244848f0a423e2c2e683911f1e3a947b255959f261efc3de8fd69d0f3a1c3a4873f0d461a6429b8531091e1d2c39f80cd2f2e0c2c1c882ec9e931ef43e08b351e920e447b24f499f261a8c34c848f019a12241af8e870f7e1ef43a5873f0f7652741e98b8f16ca161c7c78ea505da4bcc1794ea59f261efc3de949d0a423e2c08c812d1d4a0c64aca4f2d86c60d9461d4e8781de3a1c79681151d493cb63e08391073e0e647b28f2d1e920c641628b0cadd31ef43df85c8adb701b41d395eaa35f1a3c34f84649d9f3b2c2e78ece9d933b442e98ec8a3435b6c8d081b7035246ba8d0d6db234206b48ed56db8356)))) (q (q (ReplayFast.packedGroup 6 0x3ecc6734eed8dde183433497049daf10e48164e75818a40c26ded031019203047e1407b89c61fdc03d91490fea36f232ad1451dae195437991471f8641e40608e749b7b01ec6918dbd023e0e8a6dec7f700f6348c03c83971b793b3e31c86491a7d36f66de8ecf051e0a3414194952f2e122a767d5d30dde19a472e895716de2b3457f8b6702ce0d148c64dbd89ce117c37795d30cd244e47768ecf1b7a617c147828d05065e5ca4a84929d9f139c22f86ef0d9a3b3c89791471f8654cc87d4ecfaba64c443de86ef1d9e1ba4d1494ef2ec25f443a29111315e044a776d1451f9e450c8ad9137220242048948fc1056600bc16299c89a47138c3fb91492ba61fd403c84e708be5d9c09b86ef0fee19a429c834d072e0d5c77686ef0cd23974691895716de2ca47a4cacd2c862bfa4abc9572532174494b4655a62e40c432a910e85bb056c16e82ac9ddb397476bd145223645347e590811dda39d24abc5d70bba4a8203dc0790fee1bbc1c284d909c604dc03d866912ae52ca03dc4d909d201ec306986125f6056c84a407b8f7a0dcc1b787eb09b213a4271807b1c4a5d0c96784752abe1d4c0488e5d1ca63e9442b8e708fdf66346f78ace82db024410d8e3b1e1a3c7ca998ed680f70dd41b787ef00f6018c1fe9495091501ee2ad92cf0226021403e848e80f31fdc03d87f10fd205b403c81c5062612469cc932105e501e63fb807b02da1fa43de8079012e124401c81bf06260b4427484d9241d397681b8b770c822dca248c16d00f21fdc3fd807b1a72139c2d587f1229243441ce87ed04ca5bdc2484d3987fa519a248c417091901e63fb87fb00f61fc40b69149072a0e743f487bd00f2026c04a8d39007206fc97983132f2e52bc1689313043a1a3c72e96f730524e1c2484e5dabb61fb42464d3982da0e541ce80792bb602543fb87fb00f61fc43f484e71d0e017c03283fd06260bcc3a883b331b501e637787f70ff601ec3f8816d073a1fb43fa87bd1a7206fc36680790b8e09aa03cd5d101424be403c8e0f84d24cca69cc16d00f61fb43f487f10ff61fd43fb87bd0dde1b342e3826b0ab64be4032874f05e60c4a0b6c11d02d934de1f38e5c8c87192c32986431c1d348e7cc8b668abf45fc0d881b9233d05b603d87f102da04bc1d1427784ee2b3a0b6c07b0fe21fec3fb914900f61fd427387f7026213a426c855f2dee1ef43f488e50ea60e5c06a826f0fe21fec29c86ef05064e741248287049a57447a494b730c24ebc24386ab02d9207e8059217215a0b1c8dc45bb9a4634ec69b881f1a7105b617485bb1f3205b4ad7900b16262c6458e881f163d402e805909f0586422a805c2c5059246aa0b6cf9905d212840b685dd201640e48128b19163a672c58f5039a16a432c3099084a04b0b1416491aca017486487291bb201642ba0b6c2e9227205b431e8ab91f5a2c4c2c38b1e9f5b0b1416491029f332de45bb8b5b16e6207e2c399ca8b772db458a85bb16ce2da43ac966a8abf1364274813101aa01ec3f687e90fe21fec27387f70dde157c04f90d1103e171c888481f8f7a0a1c136979700725afc3a9815b26da12322afc07b0fe204c41cb87ed0ff61fd427387f70a721bbc40f8fad3452171c888855b296607c4107828d295e41340d0855f2886409481c8f99244e43a485f82c510813e6674a8ccf1f22438c5704ccf96763e645ac455fab32426c31e855f199e126c5708b2321c70d845874ccf96da2b9c5b78b15199e2da284dd69b1d2a426c24d8ae1168a2be46cc8b0ea1372cec219909a903f03543de881f25ba3cfa81bc64933b13eb606a87bd05060a1cc29807904da5afc79f407b823a01ea7ccc58916dd01ee3fd87f700f60e2c520cfcd06260194992407b8ff61fd43fb87bd0dde04bc09884e909b2438c1d18a412b1a0d7c3f787eb06e60dbc8f4807b01ae5cfc712809734b24d8c011962b2bb101eebb3944700f516ee5b68aff16522c54566994116cd01ee3de807b1f32157c2dd8fad12ca1d4c156815b206e489c87490bf2016470a81bc5d11f22416ca5091c49f2316142c58b6292cb3e342e88f908abf157c2ddcb3b15fe2ca45738b6f0d62602a2afc49b0bba2b845918af912ca2d1203dc7bd23d240dc2af87bd0fb601ec2dd5037aebe1d4cb5d970480f701ecaed848e80f71bcc377848f09161a4c34f807b00760ff497c875300460184add815b0ce6126c8869037294308c457050e38ff61fdc1c790e32292511c01a96f52dee51ec20b9a60a2935d8471250d18d2a67e22afd1572242456486890fb225e157c1598afca24b1bbc3349127225244942e79310a2731bbc33491390c8a44a2871c0d50ff6390c8a4828d05065e5cb7b848aa0a703d407d909ea09b1e2c73150478362466281cd21721c642b480591b8a04b013405c904d208e414c81c902505665aaaa21d15721a244bc89d83191d2950b624f8499167547a63079870a2935744c29807b29d54446a93855a8287031c01780f52f3a050a867d1170de64592815c15b004516ee867902b222e16ec88c50f78052031cafc5089805e42227ccc0c51f314136063904ca1b30b0c835509b96da2d2c3b78b6d1e5e2d9a84ac7bd06de1fac1b9942ca0db06bc0da90f6a0675d7c3a94f4f81923d3a766c3f10c265294766502d801657cc0084fe3836e06bc0da91f52301) (q (ReplayFast.packedGroup 6 0x119a1fec75f19c109a60ea96de828705540ba407f8d5a1d64b2296548007000c1cf807f00060e44bb04085aeba044a040ccc524cd01fe3fb8085000617fc4628fa9194a14e42ad85fd00be01941fe8403295e0e841c887f504d204ac27484d9024e04547d58e0f010268a4375807f08be1bbc0bb86cd0a0a36f449881431d8a16eca8c8bb709422ee2498d3630f7a1fa424084870ea605744ab45bb9d8a546455a8d3905f248a20a1c1430b763b3c94b90ed2baa4a62282c505197e332c2d884a11611141649885051b5e2f1c17c8ff3242a46040fb8c1c978f2db4691849b231a367c0b38bde926338f424d85bb177e33e46868ecf068a4b0203fc01d00fe5a92040c0030bfe3294135855b00be01941fe8403295e0e44134812b09d2136408a8e0f0bfa049c22f8fa91f561fd41d08085118a1ef429c80b3003a02045e386e9345205bcd3085b10fd21d4c048816d126236f47ca8ee52a663922498ccbf0de624c2707c78b05da41341548e0f29c9128637499c129de1a9c3b4826502f21282707c4810162255a250ccdd0eae1e644b38961126a206cc3f84a1343e34861a18bb28a0b14143798e8706820d1469c8bd084d3000c2ff826b0fea0e441d0855b295e100c1fe806500be17f404288c51f52329409c87bd0a7204ac27484d9024e0454c20845f0caa3eac3749a2932ee1234a2e85b10fd2103c35393730ea609a40ad82a902ee348440f8dbd028653542dd85e70daa1814ad7891f127a250c11586f89a4316c465f8d212b220be47078d391ce93eaea899685066e1a9c4ab4d218b6234847d54cbf997e332e5b6849b197902163fb80030bfe049c26c84e91f521ef4135855b0742017c032821b264205cc0428f5f003a1fa40599976998b48a416290c2997f331465f849b19b133166628cb91f32672a662c49b16da332ca368cc49f57343424d97c29a432c3c24d8b6d1a4251b46894fa98732000a7ccccbf1966161c65a4ecd86f255ba762d023212d3a1e8e990929ceb427490682c9235138f66968cfb1782590c6994e11842e5e82707d22f20925e4c7f94dff8d2662226decff7249e4614920924b23be03047664dafa2ee479c15991da99bb1bbcaa3864919b934e6282864106822cb2691cb6d093636bc1a08d54994b000c1c88762983b2b141a08ad6956b30741a08bd094bb2c1c598833f15a929060af895780464e1c1d948c58f5252ca001c8c500060dcc07748c5aec203c400147eb86ae50841d146558d5e1acc52e46458d5e596c2484505b386613c70844a1965a32acc4f8ca489231d7cd0f407b81f65dba001c7f700f6000c0e283130f160dcc248400380f61ef400187f10fd213a426c84a121f20e8a250c3572d5101e600e811280071fec32a8d23023e0e8c32a8d23023e138c26c84e909ce01ec37787f72ba61fac99082e902c201e43de853904de070c87c914902e605dc3b487892d0a07c41ae826b0ab65e5c1f18283211212840019053103e050c4ab8dbd004a02fc94e4143a622327467d8d330682493a001c45f2d36000c029864512ae21945208433086e4022001c0c70006175c24d85dd251649fc86480f51e35000e063813f2622217443093f511b22ad425180f5028640149408505000512868fd84a122b2451c8ab8fc320f2453c21c8fa88943449446284a1093634e407b907d0b9e41fa462d31122ca454c8b38fcb210210dc4624dbda02217448094d39a0ea173c7e4902d2295339e1ab83a298f301940bb4a4196da219452086d50dee252c48a8929330a1e6466a875f1bfd290663c993318f91fae20593a48cab01ec03c84e909b21fac3de96a906e60e141b79707206502160b995cd232901ee3fb807b0bda02142038e86810b138c03c87f7010a0e7403d85ed0fda1fa43f884e708be195409b87f50b8e1bbc3de821b0d9a1364274855b00ca0c4c5208e2b2aaa68a4cd54a4180ca0c4c377821b0d9a1ef467382f30e9e0a9c5204ce785a21d4c3508e0e8cab0e5404243f5837e0b440cf41659cea36f2042c07b0fe217b43fb914907ea01ec3f480790fee13a426c84e709c604dc76280850b8e17b469c86ef2062601c3f8855b00be0f8c0b29a291f31059622f8fcf0caa19140b290471fdd05962af94fd02ca3fb232ac65519ce414c9d546558caa03d407d8e3d1fda428442b8fb48cab5d5c32193aa810b01e403d84d909ce138c1fa81370fee17b469c845f0fda1fc437790310caa68a42e3855b00be3e642468ee11d06617c042917522213e6603e99a909025a14b294ec58f7a53b40098fab0ea600d403e848333520aac240965287eb01ec3f885ed0fee45241fa4dc381ea03ec852432fa29a45947e5908122520cbc07b902c8c8700cc76243f58fee01ec2f683f50b8e52ca1fac4e309ce01e47e7839700f61fc42f687f708be195473a8fc1023e34e4c038fdf07ea190c6e190dd21da499c86182c52455370e7e78d372172370cbca8fb88c871bcc32193ab19cf00cc01790ba87eb3f0473a8fb307ea339c7cc91d6a063102c69c94ac94831ef4d1493f280f71fdc03d90310ff62902766c4391d9940c61c5807b8ff601ea7efc6ef0cd240c27cccfc11cea3e647ef5037834a06848d048c58a0a2312818cfe30c8a402c8ed4fc19f82414a7efd1d51b863f7a805cfe32da53f0607a80fb21221bcc8524f999cea) (ReplayFast.packedGroup 6 0x17542eb928e9d5f45748b185d322ad173e2e78eaea14b44c48fc47038e0642920aac1552fd947ee8fd85db0bba492232ec1b30cb940462ef9010a42f4a542ef929aa41f133c85f857aa41b636cd264bb7b11e1e145db51fd8eca53ca757d1fd1d5e457a8aac7bf273d173e2e685d10b9e45528fec5db0bba4a42852c70f1bb3035c97c4cb38b16161c6594dbb9b7642946ec51318b9a17448984bb9959e4f8c5dc51fba262176489751f9a26a176c92950a58b6642928facd5b1aed34ce6998d74864b2ccc5c7832515e1470e38191c2a3e72cbc0bd8b1aa3d71b149c151e9968e2c8c57c8ae132462d0a8efcb3302f62c7a8cfcb0b166a467c56c4ee3812245a478d8ee29b13326c9fb8d889c1738046b8817b1a5934ce6998e0c9a63382c6b9817b1a6145ae0db81af035245aa687cc5d1a1e35628ebc091087210cc72451d581220ed404f8e0ea3a72254d1e4d65ac624b1cab14d4f9aca353a8e1c70f0d5146e606b96c29fdf35342c58d6c98a73fbc629858718b546967068cdb234a301a8cac6bd232946b63f18981258a206c8d6999111da592c5d751adb29e35d28d5ce0d1ed238028d4cb6f15fe2ca456691a58eae467e35e829d232b07542225185970e161c5af5173a2e636ac2c38d8ca2ff5124667517da20257448b651738b0a162c6f8516d8dbe124a7f4c0c5017e3fa27f3cfe7222e03047e34fe7818a02fc7f3455f8abe4c548d04c158316099a201c4031829453e04883f107ca3e1a8a6c18f05d134ce0bd8d32a2934f44bdf5147806a00ec2454197832e008a8a2c9f30642075455f5143965e0d9457647c58fa61f143e851398f6a1dcca4b93c0a26f4d4c9e051298d866312545ca8b18f9443635a8ace995f16d45af4bd397a632bc5968d7d26ba50ec95e4d819b023854677982d183133c66788e171b0660b460d4c4f8c2663ea5e2c6eb1d9a079c0cf826c8e171abc9b0870a92a31abc9d14253848e094c3544883a0662204441897712a2687c37c8bc50daa313a883c36116593f0e886836715bd38160c882e89a9705ec61e4d3b81a234e267fc8d3079d309e6138b8a81d7216c42e884727ea571c0754c9f81be5b225e2cd3b1886352c64f8bc519fe35041b29464989f323c6278c9b174a1b44b244a8b9c1a35d466c8a8b1c0939d67e18e75222541e688382c720f142de3a790b6a24b1d5cad8512181865a02847c6d3211d446e3a892e6a03f407cb3150858ece42127b4c6b51ed144461539020a21f56d4a26510d86c252fa5e3c0fd26bd28de3598a36834f069cae047af978e1eba766c78b1d99440e0da96029e9f03147a751018dbe587a721c5fb1c85135620f84d485831cc416050fb8daa5422000c0f9000143e6358987c94431d645104601817e18021cdc75b07350b3e0d882cea1eb1b44d3350ed8f1a62ca874c78d3299439659686391af9415e019802d20ad438e0ad82648d471a443518468a0871bf47f390432a76445a86ed1f519f1423616282c32119433e0da807aa14b36ec6fc4dffa14a37fccfd50bfa7a6172285dd6270c3142e6aab8be5180d401e8039295203a10d493f506d8f5255326a4d06d21ea06c48874cfd99fa42e46c383611a9142e667e8c98a16b0ebc32d92ea9fff4facad09a7f1c0112862508ffea15b4d449ad8a3ca14b37fc10f869d0911428e07d80f52145427e932989523d942765a28b471646302c5705013b0d210dc21c921ea00f427480384332025427621b843924f1426e346869504c92f5e5eb827118a5425ec6d98a8a12b425406380c523f9425688c80c922b1416e8be91208173031c05c905aa08b031405c9044a127479492c86f32499424607d80f52141422e37e9061240e4074916916301f63f82842c5a93486574283ac10f0b913ef60fa81f91f79355e1a2833f1aad41665928af716622ca43ad93e6a0a74dc4bbb4d659aca16246ba502b80765d2c1ed902aa09b0364b9f50498da6345c823d6110df140ce35686b3159d40c65858ac116122bdc4a48adaa047345cbdb500b83ee5b52804c0d129293ffeb7f8d9e956b0d1455a4bb3a4122ecc7f34c1398262b3a752d245086a3ffa37ecea50df90216147828d01093056203845e9767478c8b9953323e52e7e5968bb3173e602c60a5005838e57327fbc55f27553fbe2c5858518e9315663e8c6b0b1231527f6d49509193f7e0ac819a9f972c24560834315ed3ee636886d515d53ed671284e708bd3a960628ea49f631b2c1104a7f829e3ec252fca8d14be161453f4fb38b0a2ff2546ca4d151a162453a4fab85ba0ab40ae82669f53432c93882c5245d3b3e02f855a9c971204d284d39880e130a667cccf1f222d142c38b38994b32947258d3923d53b1635384889ceb07dc87d4e5781ee348a72ac077014138f62308131235d1186347869f08c1383e347869f08d136f69b693b912ad366e170826c9a7308dc8d24d23858e003a321c02f0c8534360cd97a48427084ca184cf9a0163f8c8b681b323b50c16808830520b133868679156999701942ad4cc581f63c6a65fc1cb23f1329672a8e4a978f5acc7414bbb963218e458b419f837a067a111c68f0d42088a5dbd32105dd255610382150d5124c634786a10441231634994f88b771a34c8545058eb625545dd44a18c9219046cd408f812269dc72b8ec31d82023c71a44678d96))) (q (ReplayFast.packedGroup 6 0x4f7225fc40107f60eca213c6bd22190ff619292610bba44f218dd691213602bc97842d9837e3f7a168c30b00cd09f62c791fa84c70f1c32d80631fd9037626780dd25aa0474aeb40dd81ba0ff414a82632eee04dc21380a084c70a4c14a83fd00ce0a2c40187bf021a03c425a85cf100e0e741c787110e0a15dc35481ef02b20ba41319131064a27e413f8b95068a2ef2131d1fb13f2163c21d40dd81ba483a11fcacf06860d1465540dd900e04341fe88030f7e108436f948301ba08fc131913113f204747b2827d07160b4213ecf65226216c436f8421100e200c3df83a306be0dc421d82d90d52096c398831b165a0d046904263a90610843df871508f212d425d91c30286019c6e081bf0716098a11fc0dd07fa200c13e913113f208fc1c58325065f09fc1978af7068a2b12197c34106862b02192d26924c6177c89f427fb3ea2cca11fc3fd1006037413e913113f2520c2d8880707460d7c1bf823f05b20434078827e85b31aac16c8ab5160d0b663ab955284ff1b7c21087bf0d521c740f7825700420574b1a82ef0e6a52f211fd483021a0474078823e84fb520c36f8421100e043437787bf0e2a11c423c84b509761c0c8e186fd028607bc078815d02b2019c31981a51b820c2c1c58793194a13745d98c3f04fe40e431e889101ea09f206ed4830dbe1084403810d07fa1efc192832f01ba04741c58f6505a312fc38496912136120c0df92f30626103416c82d109b912fe354871d03ca572425f8956865f0ff419291fb0b1e200c4fc94830b62201c08087c907460bd419799f51d290cbe3e58983065e24a46be8d611b0a1d643ba951c8f971f8cab187751ba90cbe4c1898112524b14647832f0e4a1cac663951d160d1f261c580dc8b1f162c2c78ca3068a2f222c7c34106862ea2197c29d191d03761d18803064a47ec4fc94830dbe1084403810d023a03747b283710876162c3e487cb0b1e0cbc398825b04ba120ccd387090c651cc6210848d07aa0f6c033969503ca3052197c35f0b62345c45f87e3130a230ca0e83b5304a58140b0832f0636096c12e848314810cbe68389e91b4d0c6e36f848d268e0f2431b93670e3a05e434a826681bb03c408e835f13f2520c2d886df084204343df837f047e162c3e487cb0b1e0374a5e83b50cb612340598063078e00840f786a90e12626c18d88c3278103762c7816506be16c436f87350e7a13c41778179262a095c354870901ba120c31788bf1e66352419740dd9dc203741e49367116e0c6e45f8b2d173e60b465c423f86be1ed42d886df084204043df8ab9297a0ed432d848d014602cc03183c7004207bc35486ab0e12626c6e5944f17a61f8c4c289831302507444292c5191e1cc4392829d06362ee45bc861b186607d411f4c8fa7b266241944ab986be16c436f87350e7a0bbc0bc82570d521c2455c84830c5e372c5c08b790fc626144c08935258a64046794ab99dc203741e49367170222de1ea866300cd0c96a4185b10dbe10844038101099e200c3df871508e211e425a84bb2386019c0a18dc105ea0e2c979830b04c618ccab68793126613743aa8ab9116e16c41924ab993f2345c647858b0b1e5a6445f8ab90bb649b2647d44f197a2de43ef8d47130218ec9628b2d1a82249c6474dc18746095c0e74c3f991230fc624817b1909351e3b596150f3532f66c28c972f5e351a45dc7590f3510ee8ef8b8a87fb0a44a4198b707fa07c437787bf0842483cc09843b23c644cc92885df01fa0314925871508e211e492b9057036e0fdca0c8025023a3fea21dc8070b6210ec45bc58b23d110ee080880306490ff6a41843b10061efc2109155241e0ff45c788bb297a0ed408e895d02c25eec5bd43fda2aa077cb4a8421100e16c414887bf116e22eca5e9359076a04744ae8161264205ccb5c97bb32c23c4c2c783a30d760d7c65e875707f932f6a9293810eea370245dc1df03c61cd439e84dd117522de8aa81df2d2a04040e887bf0842604c36f85b105221b140f88803197a4d6408e80f112ba3f9c99081732d726584789871d1b96513c1d18e31092a1f7c1af89812afa4b1475788b72ed932f60ef81e3197922fe45f8341165a18ec6aa443b9006483c21d8b8f0b1635641a08cc0887745540ef96950aee0434403843b197b13c445d48c3930a260ca0e89290c36185c45f834105662cb4a478d54917f32f431d8cb891771b7c1488957023a11c44ae96b92fb910ee8aa81df03a21efc2bb98130dbe04042d882910d8a07c440186ef0aba52f49ac83b5023a25740b096b9264205cc31997c5034a3c4c23c83a30dfa0d7c21d858b0f921f2c2c7861b124a4abc9e095631b4d163e65b83411aa110ee3da8dcb289e514c3f1898513024b1475788bb117e223c46182810b1e10ec7df85db1fc93abe1a394730691344e3ba87771a2515ce36992e30ae5173e2e78eaea483196ccbf522bb15a42949158eaf244e40740fc81fb240e50dc8ce522bb15a42942e792272456176c7e481f903f64464a1b90fea457487c80c5227a55a1b042d486930d1a4214b4f8cc2a43f07e40fd9203286e466a90bc7b927c5455e8fd9130a14b42948ab51f9a28249ac2ed926ea2bb6a0c97a5091966a2dec585889315b141f63b294bc9c634244718907ca2af494489985d524a944c692891330bbe492a757ceaf242e) (q (ReplayFast.packedGroup 6 0x200408e83a306be003ca5a837f083609f23e4c78503de2eda20dd69b0b9e16c48ab9a4d20fa623c80283b50c6e086c4fc99d5130a507449e9633147a106c441879288372b3c7888be084fb003c1d194b506fe0efc400811d06be03748ab9a4d20fa623c80283b50c6e086c6c0827d06462b3c1a28cde877f04741d1800f296a037420d8371077d1e4e31a81f90f9118d68078fc50bba405a1dfc5cf0aee2034a9b86ed06be15d42d891570f7e4ab43b386ab297a0ed432d848d04ba0efc31a97f10ed218dcb9687930f9622dc4418f8f2226176487e48839fa6177c7de47cb959e1f2c5f98c1f0a763cba3e5c7e3130a507449e96232c662f7a3c9cb85163633c4ab1817b130a50749e743bf8b9e16c48ab86690f260efcb5480590f961284609849b1cea54647c747cb9e66456c2ec9164883703c408e83a306be52d420d837e8f933e3c88a4059916e304c02c441b857a20342e785770b62455cc5692ad0ece1a3435594bd076a196c131848d00420f04a4a817500c22784339989b033a0efc20d8c1308ef3ccc8ad91650bb2458220dd1a12112059445b87cb21fa3e3c2ef8fd2877f2e145be83bf124a4abcab1986319e10efe5c283bf0f921d6417b986e877f2b3cc58949e83df1e940e395ce80b33ccc8b0400f801e106cbbb800f03de036c02c81c902bf12ac0334059801e106ca3a81ef001e03744b584ab330e52d4406847108ee16c406d826f020212543b292ed28420efca3d9327311e50dc0af863303a201645ca858f114a27e46c4910f171254c43af8883088a516c6bf40598b6209bc0808059212125ae0078471021a36f202cd3b700b2261449e896b20921bec3578e8512e643924b5d3b7163625cc59748c3a3e62e12452d143206641220f7c00f083651d4007811d083603740f784690d8e0bbe83e880c84af385495e8cee83df11c423b800f096212ac452841b01ba1efc22886a903de0c4445f41ef81e20434a5a83a304ae22fc0f7837f03ca36f20f7c3710f0a07bc0ae82ee917f661c40648b7916e3f940fd9170916f07e40fa8fd48f931f2470b48a5a7261f4e0ef99b92d29003e007920e884b108421296950aea67fa381c7030baa173489f4703a4d2174489e42c9a1920b248e64629a0822b7a2c7cbbd19c632822afc0251fa226f216ec0d71ca901669db87e4801f043406e94b5290611e423b84710e06003c16e88a529061f0c23884770b6204043218059074620343d187ab0c5e157c4fc858f2061157ea8a87c3276e345c3ef8981103640c43af947121390b7606e80f1290611e4381800f023a11dc2d8849505ba18a483e962506e252d47d5896b0ed21f0c080838b0f3e157c4fc8b0b0b1f1d7c8cf455f844e0d7ca8a81010fc626044c392c5103620743e9858f1c62157c2f295250ebe410c5198ea115ed1f4e40d92c50fa64aec3e7858b0ebe328a16ed48308ee52d41bf862920fa1d94d2693272cba0b74030945e8c531f0c406400f8e060374a41847108ee11e408694b5001e18a4452c8a5116e41f4b12965d074601843d187ab0c5e522a45bc7312c4a20343b394bc914b1084452962507460c3439848a5a97a58144ab873503264b9a398d691255a2032314d48308e211dc2d881010c860e8c02c873110021e8c3d58b8f04fe18bc68b93b70c521f7a398d9652b3e0c4a02cc6430746040418680592121190ea9395e880b3520c23885b1092a0e8c406830b27b61d9c35594bd080219ccc4d8059228639745d8894b128e24a49579059333e0d945714059a76e1f944c2893d0c86016489592390bb648ea02cca5d0a760162321cb5115c62b2472e8a3680b31cc4936400f8e060374a41847708f216c4a5a835f001e0dc402c907d100258947d5896b0ed22e3c08087e30c53260496285e796122ccc56b8b1f0536556202cc371044e0d7c08e80f1290611e423884770b62133c0808495296a1efc40693db0ece0e2c1c786950d5652f47d58267080224cc98a86290ed21e4c30e90910fc626144c3941d127a207402c8bb1170a2c6c0bd93ce80b3278437e8643114a179c1fb88b7262e41c402c902e916f176c07e8ff680b344b407c80588bcf190c2f3904f248e48448f08ff907d6440c07d8fe1290922964528a5d23e614ecb058b4c914b29748f999e3165605ec58b400f8e060374a41847108ee52d41bf800f20fa1d94d268785264e597416e86353505003e1bf82bd06be0474078948308f211c432185b1092a20343b3838b071e52f437e84012cba5ab4030802102ee19cc4f0989b033a003c71888bf114a22da45fd1a10dfa4edc3f2957d130e20742f08e6f116f482491791cf20c6348c865400fa3421bf432187cb001e229437e8cf120364584902905f1b863f82452ce5d1711003e9db87e5130e20742f3800f209e48448f090a9236603ec69147cb8bb61f2c8a9801521011f2e3e5906b20ee41bc834814f01fe5ca23e5c3f701f200549d4911f114a03b2007d3b70fca261c40e85e70e62431c8e5920520be370c00747319cba1cc456987c99af22e146b28cde8e630bdc5be8b2d33c6304c19f8ce88e07037408e948308ee11e4a5a98ad0e06203483e96250746086c18687a32ebe25aa381c7030e0b0a0c0ee98dd04351c0e1bf870320fa1d94d2693272c4a0aa4b5c821a8e0762b440640dda96a037231ec1e706da) (ReplayFast.packedGroup 6 0x1bf690185db223112c6a4e85cf09620e3c3d3831506da525438186fd0852230c0fc921f0bb63eba461c093106e22f41a3858715951e9e381842933525dd439bd0350bb64172387cf9d0bb63b4213ec4af074609f440642dd83fa003c31a90a50b9e0b7439b87cb0f4e042ca4e888301a211bc059836d290e45d4b4287510e1e008c25f84c29107458c94d80fd017e173c830888300d607e451388a5044e1c6c32147a7801e66a43d348a5a40e48042ea91168f4f18d40fe85cf05ba1cdc00787a691072f948b1929b20c202fc07e806b109f5b8409d47cba03a405c2ea8fc68f4f52740899163253640748308069017e1e9607e8a448e6f003c66747039f92176c80c4635801e17222cecb911f66399220dd31f2a6907f6007859d023a07f418dc1e3095650820fec41b023a07f400786350eca0c342e4839d07161e8c3d5821b0636163e9cc8dc8863708fc10d85bb214a03cc080831b2ebe1a4434a89332642131413286310b1e62946878d8919c61d7c1a085711add163e852858f1a2e4edc3ef898126ea1c0c39b92072192458c8e6929b1fce03e474c47038e060d94cf6479f8e8613ca39bc58719663fbc79688ec8e0731d4cba8c5a8d8f0d949ec4635883620320fec41b023a20343b281fd03c64bb4a109617331d078e36588c503c64e4a0fec41b001e20343b2811d092a040430d88c50b76086c1d1816106be172431a930d293a1aac92084f3098a585c31b92f501a21b1c038917303fa2d7a31ac5c9214a0d7c10d81610b7623143b28795092a66a437e849307f64d64baa84c307c21ec4030862b0c6e05cc0ef80f104421aac31a86c71b763ffc6c899328d8f1b1c6c899332116385a363cdf91c5236cc2c2908a8c6b163c0389173245a481c8649163239a0b1c867461b8eca58942f3d2ed2c3116762e485ce8b2f0a44362895d04423c4c0ef817283c7078c0ef93b908d1106e00782910d8a106c0f0893688370a4420d458f9ab636ec1a08a088a8f10041d744778cb645b220dc6c50637047411081e302250c46427977684fb12c42558310847f1c0c8fc41ef880211a20c5c305171103763d2879f0ea501c652a99d480b3018cc81400fa41e003c8ab85cf296a03743df857500e20e2c192805929c2661c1c5839d101a27e43d187a7061a0cbc3a986ed055a0574871405981ba003c2e79157021a15d4038838b064a062c400839d00b207bc18992ad00ca0c6a0f7c5cf0aee54dc4009157296a60bc33484771cba2e145be98b105ee551c0b2c33f1af10166400838b064a03c408694b5077e0164cb280b304f90166400838b073a173c2bb9157061607bcb3792ad0ece52f4346811d0cb6098c1e0867308ee626c60984a100b2059424d85db1ce907bed2186c91bf61cd439e96f701360bcc03393212faa087424683d52625062e1c5839d296a1efc40687a30f4e0c343a982ad02ba056c0c5909b334d062e2c7818b1b120d0459a418b84fe3f0c1a081ee80e301c4cc3818b01ba52d40078071047e20341fec7650b2e51ea182cb1b06c62cba12bcbcf068a32b211fc38f064a53848ab83bf2a4e03c418288010b3a1b1c2a387350e7a11dc1768cfd172a163c39b8641067e2cb20c5c3a306be003c03894e10b9e16c48ab94b501ba0ff41b89987101a095ca7090330b9e15d408085b123fa1d9483e89f92d2a04742cb83b533aa3d9403389851302062ca0e92c50bce08fc3ae861b0c2e058431b81ce84af2c6c4fc8921130a50744c0907d076a095c20d8345068632b220dcbb511da2f3a12bc25718310ff61d1800f00e2173c2ba810d296a03741bf88bf034347f49064071801e01c42e7857701ba1efc1fe880103420a0c3669735083506861fe8801001e01c41c7832522ae52d40d08305865e27e20f7cc23186d068606e94b5001e01c41c797d907fa20042e78577051a0c140d086e503de12320d0d4b5071e0c941df915701e20a3440094b50eca41f4a108405264e068468798a50936207a26bc7851cc50c160f88325077e5f642e785770f7e09fc31a86e532c612341ed969503be135c35496991f86085424d858b18460c1231ac325077e5a6c13785cf0b6218d43c280f11cc518d6824855f89365a621fec00f00e20e3c2e785770b62455ca5a80dd101a0ff414180f10abe18d43768767297a09f4a3d865b080a605a3c9c19905d118d63348e5d08ed157e2af8c1b34f2360a2afc8c305d205e431681992fbe69cc5be43fdafb209f21dfd14317110c961fe83250bb2176c89d427da55a1d9c7c994bc82cb561c3c981f920223f1a038c3a304fa0efc40080f1023a003c2e785750aee0434a5a80dd0f7e01c40b286cd334e096c20dd7df03df196c83e416587460dc437682271002455c2e781f104361c14990975f0906550c0b2879f03dd059623b91a1211205943e598a508360fdc2af905b19c2176483c441ba34242240b28635004a106c8849123058e41ea3e5d1a1211205943e583f70abe416c67085d920f22eea2afcf8f01fa176c2af94888f9705942e785b10c6a009420d90230de6445220dcf8f1f821bcca4483eb250501c61d1827d06e20efc400811d001e173c2ba8577296a0374376835f0f7e41f41da865b2fbe096c35486cd04360584baf954316fa01c47148dad250a385a038cb41160a50345c3406f80e201bc4a1427d877e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f5a042c07b03de494c03c8085001e438489a80fd1eaa03c485580df16de2dc45a58b29159a2bfc09f875f09f2075442d8a072bdd07be042800f068d021603c813700f6027cbb38085001e09e203cc07904fa0404007834703de47d450490b9053a075419393d112f60a1c9648e0c850f4b246df41ef801e01e41a3807b03de10a413e811d33523ff4bba905083df003c03c827d00f63f5c1a3808480f309f47eb807b001e01e413c8085999e495203cc079013e1b2c9b681e3306a07bc042427da9e201ee03d90752552172203dc07b217d08fe6038cdb1c0208d619f829d0c9202a203dc00f0b6201ecc568803100204042e481fd96da1d9ca5e83b503fa0ec4c958985283a588c5b341fd9ae6335c60188931bf9077e3ac86490da664acad4898505ea24f4b1683a28343192476f407ba17e01ec2e4415d87460c34406415b88a2158203dc11d021a15d483a81df020216c4007834702ba01ec1c7823f03420ff416e407babae003c1a380f1021a1efc03d827d0746117caf695e32cde2034b3f87a30f560684156815b2e9a09944f08c47070501eeaeb800f068e0434080835f03fa47f40d0969506fe158c355807b16de55743af8425296255948478d7683fb0d1c11a415d801e077c83a8347023a03c42ba85770f7e04040ae838f05de07f416e82890dda0a1c1a4831320fa589418d4349850e1bb414487bf101a41f430d831b9e761b34725848c85bb41d4623843083fb0d1c0fe830d069107f6174880d0c5a06f43b2861b264e07f414482dc85df41d42bb81010dbe0a2c9f097d9096a12341fc907d047f0d1c1a4415d801e077c83a8347023a03c42ba87bf06360bbc11f83a3101a59fc3d1830d0f560ab4baf815d02b65d344f08383307e311a1c1d1dd214e48e47fa9235247e03048b583f7070508fe00785b1020241d40ef831b05de13c41da823e876335dc6038cdb1126380211fc35f047e0dc45b88d13235908fe1af834700f620345b7837f2a2a1d7c993823f0c6e423c8d5431ba0ea077c007831a869346a45b6431b900e2db41a38101235108d65b682350691077e2e4811d03be0c6ca7041df823a15d42bb87bf20ea04042d8800f03be0ec414186ed03ba086c382848702c24c84355909b06be09e45b7842580f655743af82bb11321f3a1d8c5b1023a41d42bb857503be003c1bf8c47084a0ec413c8431afb244ac91c904b1fea02fc07e953a884b0a4440383a31e260c4a0efc00f03be109414186ed03ba0dc4b51821a884b09e41d8828d051e5f645b782ef04de13c4b128f3b27621234993989b0d9e2db45b593110c490ec610d85bb05de098e32d8425091a098c1d89494884b5ab4b2e83b1804201840b941df81e21efc080800f0dbe0a443629155302625740ef81610b2e05cc1d181c70cc60d7c3e4871d16da10941da827900f61d6c54583b11aee38047038c7e8763558c45689851ae25074cd24349a34a35da1a3c349068e0d14a0a434999b232a41a18bae868f301419f8d7484f32ca45b7834115fd08fe6b98cd7301631ea11ac76b235908b63af829d088901ee66c8ca9115a336a007c00f0c6a01ec09b92270b9d003e31a807b001e135c11687cb0a56173c85288030b5262b495696050d261a5411a88a503f242e4567888301a24bd42618c7928a108b629585cf214a200c2d498ad255a58143498695046a08b42e885cd17ca3f140fc9114845b200c2e785a9315a581495686930d2a08d4355868d0ece20043e187bb0e0648ac1164235871e57a4321833307f666a4975422d81e22b3c2e784f30e865814852822d071659bc11a80d108ea4bd411f85db229610e4387423fa4fa4a7c309919a846b08fc37e87370e6208cc55f422d82020e8c1af822d01a252541b699a8845b1bf40608acf0c0a1cdc249806b07f60ec404584c3340e20dc02c8891117a3f8c13c8347069212c411682350f7251cc21893428a57173c40184010b524ab4261865b075e1a34b0344d78c6a173c913807a895722dc8c3950323c101ee078807b026e18d42e784ab0e360e74b53880d0eca179a255c07b026e18d42e780d7001e12ac03a847508f6135c1d1827d293a02cccd195d103ba099497984b5080220343ca87a3061a52e497b8ccf25364324945927f28a214aa26bc635071601ec09b84ab001e135a387d15f20fe45448a584ff2e79135e2e7846f08f611d403a80d7293a02cc12e825b09ae43c48b188a5219248b45c991cc89af173c38795d92372470c70892412c0a2902255c07b0c6a173c007949d095609f466790f122c64a6c8308073208a1e92255c35f071612aa258c007096241fc8939167229643fc07b91688963001c85185db24fa4a7c8b4919a8957173c24a90a5026e12ac8bf8ccf230a5a9c406809f0eca13cc81994cb2c2e27e431b8070895743c48b190611c6201cc8228a44865f031c42042dda76213ca162c713052237620fec4d705d24c9c372862b091901ee00781fd05ba18d419780f10b9e4294214811d0f9612ac11f84b10e360e74406949d0f2a38c48b190c9245a02fc162841b00f607ec0d5919d262a4732258c27d0b9d12ae3e5838b071e38c445281f917ca106c8b1432f8c6a0b740fe84b10b9e12ac13e84af101a4294197810b2d0a008c9c391fc865f08fc4fc947b065d12c608e8635214a0b740fe800f0961) (q (ReplayFast.packedGroup 6 0x32043a383fd19725b3c04887ab150e327409988ff0446316cb72953319792a1e40096cf19721eac404813318b60e4c11186a10e9e0ce463c8309100e0e741a38a87187e307262dc22318b6024265ecee70bbe3b9265cc74702620ff2659c0911c823b747548f5c99530e4c75a80c11c69328604895df2e063a8a64ed7131c69323e1c98ec301923ad255acab5012132063a3812107f931ee04880291046502c9fa8ec31d265e3c71a4c4181220ed475d98791c8261ec74e4c1d812200a40a2940b10ba30749fa8e3b1e2a397c74b4c3f9d7603f47a64c37987e4de40d78ed88b03160461b49239882248c7634c7981220fb41f78f888baf3e847c685d71d95316e7588ebb1c6a54cc7694707a7de1c1ca02416382c62c62620c0ff01fa3ada61fd3791e1130de76380f91ce5308e018802f1ced30760d781a91da9306e37692cc9833017c02d84c2982b1b5c4ac4c058c3e29a2389cbc90e262f8a542cb6d150a18ec5444c0380be0174d1141a79d6639cc009809100525b1c412887b34ee069a5f2cbe51d6e03dc7394be581ea03ec73d4bb7add22eda02cc66900b219cc97e84092af52f4e5c2853b16a12efe58d942b165d2ee607d8bb882e705cc10d4bbd963a14ec5884bbb988230e429d8c3c977303dc07f907a976f4dbc2e44bb397661dc43bb8b8c97672c743b58b208aef2ef458542ed8aee0bb25d7d27124d21e5c90c4b9fa23a0b1c8824b9380ca0c4a5c8d5bd16092ae63f883a2956b0f941f78f7e94bb128424d845494ab332c1894a4595da2df47b98b2e94832b1456c8ac302f62b52513c3b1262928462dd88c5091928261ef968a940f2d1c5a18b2302f62c3a483ce5d116f2e1458d8b8902f62cba2afce1d0abe241a119c233116d24ce3b8893293e700ec1e9942093d3153c1e9840c93c314cc32d84f2836706e40d9917892e7409484690a0924b1dac3bb892492d71d442994937a4b2462c92188632a5924ce3b68d42846708bc1194883a3624774118904a8ba71e447314219ab46174c441420b8416086435449258ee634fa000c02f0001145628f851492430acc7cf49079a1e311c4f2849b1b060d8464a45538aa6019a477cb6d19b632740bd8ca8918743648374233846640ea364d2bf0d9122f63208649190120a61f988288ba717542e9912e8d93078436485bb118a1aa245bd1a3207d22b6b6c8b84914b1b2c6ef46b983523a02100c1670d72080244cc5b72866667a448c53b120d220e92685df22690c769f3831d12c219e4a9f4877b3ee4f9a436c365229227ca42fc90b130e4e320a0c4c70b66050241dc53b339520de29d88318eb6241a3f3c7b50db6074c95947cb8ed61d5c53547c9853633b23d3c6ad217515ce26385728c4b190431247038eea1c0a3d2c77d1529065e3c7989b2e960f6c0cb47378eca4e1cb2b47038eee1c0a398c19b0c6107fe359827103a607fa389cbdf02f62efa03fc64900fd1c3e30391388e0f4fc46c447058eae1e62381c76b1a351bf63b587751abd19ae3b598c28a0b0a7428242b192521d6c3568649056221aa330c8ef30a118d614d8e588c4b64c44778a368c3761dc15f84f68bcf23bc37a45cd8ece1664a5e4597811261622bbd84305e515d6324954a87fb1d041fe45638dba1e3c33097dd07f65eb22b0d4350f9e1af456744fb8d5e1d5c3699a1f2cda25dc4ba8935125219044b184fb0f3114ae3af95be86a70d4cd2144f99c464b1c36344d78176395a258cea5249d11fe2cc866a86370c6c8ee4477a6e6255a188c599062111565b693112d9901ae035883a850f00940da81f9050d10c65b18b2706822bf219dc7652cae0a9c19d442581220ed48d7433ba99a0cea1fec7390e9e1d3449942dd80ca0b720b7c1c502dd0fe6b3b950a87630774b51428781920a1c24d9418870706d4b2343498e721d043d8431b90da460c7648ff4861f03040da82ef83f220c474642dda5e65e92162c0791f950ab603a98312ded0a1e06481b5267509f6933918f246e4004a99925a84c71154069844c83fb036c38c92f4827f16ecbee40d58d2a1a7438e40858e0e0b1203dc0d512aa4be203ccc1d067e0d14599400f88b601e4007880116da021403d866b255a1aacc5690b91ffe1d6409f91f51412075419f829d02ce224c50892b8810b003c03c880116da200c04294b503f9021603c800f010a20045b6880303fb16a45b88b4b16b22d9c5b588771675021603c8311001e01e4c568801100604040fe407980f2021409fd4b51fad024e9c393ba810b01e403d800f296a515c042939d2ad204dc5b78b7116962d645738b150eea131c36d83670fce260c4c0937528c22cec04f8b6f15fe04fc3af829b1eaa5002042c07900f6003c042925522c64a6c07e82630852047480e80bf028a21749fa809303e204fa131d29b22c603f492a811d01e2407486480bf028a217442f93f527fe0c3c945827d04c609e409f4263a2c6407405f9255027e40740f8808b012601ac83097d908ea121423f821b04c6401a13ed255027e0784cda408580f2042ca5a8ccf010a4ef4a624085801e02145b78b7116962b3457f8ae7027e1dd435e875f0db659b20f7c3af08ed02160f7808500f109e61b68283298a0e8c9cc821a83df047403c81e1272a56cc1c79684827f2dbc566834515fd0216a5a8cce80f301ec03c80852ece) (ReplayFast.packedGroup 6 0x17404880290d421a3c30896e3026208840b893ab18b504d6043805d026a2a8c1cb8039034e300ca1180370b0200ec8a780130056024401483b50d421a3c10f93ab0fdd023e04385a5034e300c02e8091076a1a5c350874f0d1e1844099808f0e3a04c40908e3d06720a441ce81710365023e04385a5050e069c601803b229e016c01c802b006a00dc02e880d02da1fc4517838d073a0a5c3d781f10262023a1c6c0370b02069c601803b229e004c01c802b012200a4b7193ab1dd90a1e0d38c03007600e401b87410e9a1834d2c8ecf17ee29bc5328a6714d218ecb889a7682db37340d38c03007600dc3068a6d152e2a8417b88fa810f16b4043874102da16940d38697050e04ac09981312e0e1092143c71b050d05b62d6812b0262021c2d286a10d1e18440998221323a138c2f481750d421a3c110845b02da278c6598465159e0e341a345e982621a843478133044210940d388a2884b021c0908133323a16942718f9b068e30fc620438d81225c442ea99ee850f53a44064223834e0e32043c087025616b41438dcf01220ed42d28287026664742ff8e3d024204c42f484e30367088c62d86011eba06cc212460192460d1c4278c9c8bff0e7414345e9834e1834b7d454581b6101cbf942878b5a04ac27185830b4a04cc098991d024215141438087824204c423c8086850f069c34b868f0e3a17a434786970e3a1a8411081a72d9e05b414384c108ca20343f886010bfe1d8c2c04601834e183401889ed13ea27ac7ba89ee8a8b069c30686690e2a1a84347813104421844d0a81a70c1a19a431b81210b0615144918c370bfe00c41d187f906be08e4d178931165a27acc168a908a8b069c306868f0d4204c41108611342a0484ba883ff0a8a18042ff82c5187d18063089a150c023ad40d78eb08c0318040d78f0d1e2e3c542ef83468c033b7465e83468bff31e465480910052208c63d93f511fe3274d3a8ca088b71a84347821d01220ed422d45e995722032212cc5b01220ed4c3c8c3f0aae293c3004287884a069c04883b50c1a61e42ab8f5d094236720d3c091076a1a3c0d3828700be016c4ed8a190bfe17a450e865c943f2a3452f94090b16292250ec127034d17a64ed85e9050d19764038732850f069c1d0865d14326a04143868f13b6069c35086110f521fdc50e8127044205d250ec1a70d1e1a8410e85512b063f5c09389e393c63d5a50cc12b034d278e0488fa71c9e54cc77549db8e72069c04883b50e9a66ba32ec14b034d0a1e09481a6844b1a84347821f2fee2b3a106cf191e0608c4736408f811e0244014801317ca4eaa0d3c22513c608343d4828700721ebc01d803717ca373c32e914f0f5e2f9475b81a71d61197601d914f012200a4015803700264eaa2abc0911dba184c7ae42878aae08341128091076a0a1c7218349b44a4d8a143c20d0cba0d241438557026d0d26112855701220ed4230820d0ab250841a447af8f5e06e40d68ef28f5f3cd40d58f068c0302447ae8e411d3a0fc430045e9806a1eba112c5e913b6184450c89db01220ed42f4820d13c61ea486e8429344a08945f280130122183430785511e3666fc7c396c71dc528668ea817493c71eb410649db8b5617a2498c60d14462874abf8a1e8bd317a410685590aa2155c40488070c1a183c10699bf0d2e1a7c60c96093502560a3fec6a10d1e087404883b51ea63c647d28ee9118256522f4c2870c2217a40ba9441126202549b145e9841a1ea43d6860d0c1e1544cdf82870d1e155c78088090f2a1a8410e85e9069205b48eb8cb30ffa119473247fd841a155c9df865d9c561eba1a4c349041917a6647809100523b2c7d28f312dba3e0477480fb006619722abc4e3041911960fa81f91c6d0d26ae887ae850f0e5c143430981220f941f68f7c850f04cc04883b508ca04cc143834906121ff408f93bf199d0c260998091076a11941068287061234ec60c9a7c88cb04bc707434982661834307820d0aa266fc04880291d963e041c9803307ca1eb43d48f31332e3e92184c801069204cc1438091076a11841068309025e475c3d68c8f0c1a183c2a899bf0c2211942ab835721ba05d473287ef2da233142f44557823e4efa232c33d1b2e364c5269a81069a0d5ca1a8f991a9e39147324349861202441da96eb191e04cc306860f041a1544cdf8795005218447658f811e325b747d28033036e1eb479880fb0cba5b1477d8ee886131ea410642878aae08363a383fd02421d1c1fe830906922024306820d1bd216ac8ae420d8d421d3c099833906120d244918091076a1a7c3478611050e08341ff89db11fe04c42328c9d13c668541c78cf7109e3b0c7498c0f086a0c64651484f8726213a4f1cc9d012231e44f18ec31d265b6c76049e383e232744918393280e32824edc6a10e9e04cc19c83091246202409889db10020d1c62049db826604c4b83428798f21a84099830912460d243478611191e278c47f813104423274d0a884f1d863adc6078eb106d23ad44ed8286909f5c3465e806d03f6213a4f1c3090266323c63c89230692202404883b50d421a3c3088e3d02620884d0a8c3718f6278c5258a192da24cfc159987888b73ac4cc68369159d0c2622d8a8702625b3c09987ab073a05b42608c5b06120c3407785811952024401496c11846389c55a93aa950f))) (q (ReplayFast.packedGroup 6 0xab63b5877516a50a1e3b5879a84f316e42b9422d868208b2133c6db10d908e60e682dc844b00d415641efa89207ba0b6c29b02d9088e1a58278843f1b1485b420d8e86446a0ddc76b126506ce2c4935327421c7c2088729319615aa0d3c72b058105c63588912811f023cc63416d86ce49d209ac143292102463e08938811f19fc3ee408d836a2a9a043d573212d00b66298c54804f1d148154013804e29fa008c7390d1e1a7c04883b5010e00440168135002604a408a81270fb24efc2348a1e805b0044043868f0e7200b409487d8805b021cd408011002604d404883b50d3e1a3c0938469199d004e0088087011e00b47d2808d0dde04a408a812700263aaa046c087005a3e940088091076a1a7c347812708d23934826816d086a3e32016c011010e069c30686692de2102c3778f192ea23cc40948115024e3d4c755830f1c99004e1d080871c9a3d4c78c863f01820bba008c087034e02441da860d0c2204d4008805d007200ec60180131d9669dc7698a8915265b2c0b892bf154a162c8ea8a52802700440d38135010e02441da869f0c1a004c542802d011a383c2d7811d277e3af2046c02d0022069c306813500262a1404380910e8e06cc2c2843907fa3b3ca20808d1c6e4b3c3098b5a811b021c008802d026a016c02e805f23e2047495f93bf143d00b60088135034e0a1c01684f51d9d004e00881a7180600dc74880351ce203d401c80871f4a00ec8a780130056024401488571ca619449d5402d834e300c01d914f006e004c01c802b010e02440148e8b1e063e047d280f5035a0e9c30f8cff103100460438091076a0d2430880110c6e0834046802d17e2316a016c091037608340468e350872069c0478135005a389427a9a7d08ea5cf4760408d811a08340168087350206ec00880910d1e1ce42e882230872087c72787d908f269f2111c1bb011a17440168135010e6a04047868f0e72088c3ec8cce8447069c71284f5012269f423c84752e7a3e0a046c20d005a04d40dd8011010e6a0431b809108b610e4111991d2e0e0232111c087350269f408f84791c665df4727420d834e023c0438135037600440168e2509ea18443078023350218dc3478739025e02543ec991d011a167410f8f99041a355c2e88eba843f069c306858b0b0a37d41c68dec841b1ce4043868f0fb20244b9e8f991aae3d0cb598f56805b04d40dd80110c6e1a5c347802d23ae05b422d871d073a373c106839718b508368eb809107e20e4c2ee841d1c923cac07d902c805b18443078087026a06ec0088023350218dc048868f0e7204bc47280950fb26474046859d005a3b0c75d84331aae3e62016c61102ea02441f880290726177420e8f471cd23b9401681f51e2a4eac1ce80fb1e55023630881750e72021c34787d9068e155cba740118376023c09a81a701221844307820d1c4a087c7698393004601a41118e530872023441993f51196217411282390ba23e9c72196b30a3a3c7c8a796c70982004211cc39302890896048805501ea0edc74883a71d3e3e1a111c6110c1e008c043868f0e7204bc04a87d91eba6474162421f811e212c106c08f010e06ec09a81a701221a84347860d0c22183c1068ed31d865bc4111840b084a556c1f68433191e5d440d281c71d663adc75880313502008c03482251c6a37bc10f8011122e0c045ef4225826a021c3478739025e02543ec83691cc9083604883b50c22183c1c9820d2dd63e5421985dd00460894729976311ce128a112c0870d1e1ce409780950fb212a47ae420d8726021c0d380910c1a5bc4334822308161094aad9751034a071c11291d7047217744b28eff1e563924b59803101f6083211cc6a10d1e087c0d3809116da292c6c98bd9196a5b44180816721ee3b92112c6110c1e008c0439a810d2e1a3c3508739025e239404a87d9323a099c3fc82250bba167478a8ee503ea3d1a112c2390e72021c34787d9012218341a3974f1a9e31545458edd0c2a1f82106c309002106ee0478135010e069c0488029076a3b2c1c9820d1f4a0fc40dd842908c2383c2038e2501ae5a5c27a80671d5606941128e8b005e03d4a3f8c9e844b13d404380911d3e5cf47c041bb810e023c10686110c1e119472181bb025e008c3fe809502e906ee04384650122023c1068fa507e23b2c1c981350052184478c863f044a5b3c79880fb154601840dd8d391e061bbc0188efb283108960438091076a230411244a9b23a0d1a232c091010e023c1068fa507e23b2c09a86110c1e3e34011806908ca175cb598f81074e57ac72688e51d05119604880871f4a0fc41c981a7076a1a5c3478d250e3a373c1ce88c11dd23cc454196bc88b7069c5b6860d1b2618ec6ca420d810e3b2c1c981a701220ed430696f10cd2088c20584251e321bbcba8955b034a071c7988f0301f6116c096820c88b7021c04883e507da3e047c684751d3e39b426b8e8a841b021c78180311e3202440149419290a07c4bfb95d1041910960d38aba871b18ec6f342879b9a069c601803b007200dc043860d1f4a3c0c7c08ab3180906ce0d3860d14b2294c31d8a50826b023c2fd808f0c1a183c09a854d337d05b60d384a8826b5b9c2f6808f8e8e0ff4043c12b0b5a138c04385a5011e04d438d85ab183104d609a8087006e16040d38c030076453c00980390056) (q (ReplayFast.packedGroup 6 0xa6c5b38167150a333c2cb88970575165e0e9941d11024af46d48201076a165c5b54a8582ce0a6c1a2875f34b6543a541c9b9149129fe5b78a5f06be26e457f836d06de0dac5248ae716e22c5453789eb02be0d145664a6f96de2cec6678f0e93d75fecbff89eb0eea2c545b686a11695297e3af8afe8f3f1cd43cf48a180b6017c26189ba860721a44508302904b0fcc07f882494b713bc09b4845908a563a528c2c7149f03d4ac9492f843616ec1d8469b8812556a274c0f105b60b4c27485170b01057e0af868e816f02fc05b9034878b0f1422f415f8d36057c2d594c282bf4e5406d835103c224bc0e1815e9497074c13890fa8bcf1b5432085e7326129262cd94b4945f16aca1081e294472c740bf8aee943b1544cde4a19863249da4fac75d16e915562aa93e093af1abc56e980b15e919863309930931f190431c8d7a91d70d044cc48e991d22eb41a28341179523a66b68bfd067e3342286c9d7132a263c4a489a0876f00dca2a43a981920c04414407fb4862b3a005c00b100a2cea005cb371002002c03f83a90a7616dc3ba93a1130624a4cf1835b06ba4f6c5678cb70d2a1d6cb2787991aa218dc2508d652bba56221d4c7750ece0d742d6835b100a1f644018bdf160e2db434a8b851b3e16dcb2793a1347e3552005c801166e1dd43da89f500162964402835d16da200c5ef8d9f0b6e2e149d08b07130668fc3d28d55098e5a72005c00b00ff200c5a0400b801614ec03f880506ba2f64c048cb480ff20146c9400b8eea002c4028d930b6e4e844c18929106232da005c6d30eea3cbc356864900fe678cb2a85b712ce257c49e88eb17621bdc1f680c9035e128c47488cb00160edc07383a9074e14324facd0b100a340c4018d050b6e14eccf18d08832f626c01d819693d71d5c3b597fa8c07169430149e786ce1ddcc674821afea590441048f58f061d94345c4cd0b01142e30286490d150cbe485881d11ea5adc2f185e1065e142a4aac6492c6522263af92c9068a6512421c75f06825ecc14e9a5a8fdf210cc0247d38d7a1f3a34cc9551711119e3c7974a88bb2d0ccf18b3c813b1f4c2c985a3095a105c405809d2bda615c233845f0d560ed44f387b30ff620240d086990b621fbc22e8a9d2d1222244fa870315da3be43698ba3346630c23f7cc6d18e231dc77c8c728d33052c4f541a18b46300204ec5a30296296c2d388050ff620244058593013a321c63a8c9319362e946338c9732520684619409d8b4e20244058593013a31b45cd8c7118e630a4160d2c9282e15d204ec09d012e1fec404880b0fa6168c25696f70d3216c43f782c121a23ce41e1803b08ba07ac01147ef8f8211763f78c4885835bdc34c811d0bda16c42d387fb1012202c3e985a305821174b02812f067222243f7cc4b18a231341cd8c248583169c2c988050ff6515c404880b0fa6168c9d9930b076a22f416046998b4612b420b8ea7091e5f8498786990d3a1fbcc2542c18582320c5d08f69068a30ba160c4272d1222244fa861728760b0245ec8bd05ee322c3248c8c93eb18146288c95193231a454e8649098e31148608c349113109c6448c83159e321461686d3111127b63b684fa917b321445e8c8293d7139c30147d38fa6279e4028af08fa71f4c1a18ae9286a391456d47d38b4e2afa228c7d3275d0b961728d9a888f1144223859c93c71d5cb3449db9ffa438485593a7226925962dc8afa92ab2d442dc8b5e8c5318a48b78b3492731aec35a8d9c92671cf4175493182025362491d37333d6008a48bc6bb0d6a362a489c63f08de4f7a037c06f2c8d23fe1a6836d27865314b42810b25be444247dc3d92221239631b89e71cb92306aa78b029147200456a488db182251a436c1b5111a0c1a42bc36d0dda380a008c011176d1456008851484170044105473780221cda03dc01100f50cee008833a84c7004413142e580220b920adc01102b502160088084909f004498140dd80220372425c01112a920ce00891c2904700448aa4819802247aa40bc0112cfd094e00882528ffb00448dc42138022084a3f7c01124451f760088e108f5f004479f4753802245d23a7c01125f11d360088fda8897004422544878022121a3a3c0111ef11d060089962894b0044252473980226932395c0112f9d1c0600897c48d530044d3546a18022694a34fc01133551a5e00888168d1f00449ab467f80224e6a32ec0112fa1194600895e08c7f0044c09461f80224e3a26ec01109b9186e00897488c2b0044b9a461180225d02307c0112e45183600896788a4b004429246018022572a2ffc0112aa917ee00895e68bd30044380444d802211322ebc01125ad174600895d88b5f004499645138022144a2cec0110d51160600887528ae71abc5d8455783ae51ca260c0c9308910ce2198b8489530a9c19993411d8911a6210986a88cb1b5c31d966481231b140f0809088c32d542dc8b6288b72c4c1b38ae4886b05ec6a944339be6349c0bd8d6886d31d5cca48975125225dc49e86af33963dd487a985130ee00c40d4849d06d1109620886af0f6665242b8950112ed10763b686410cc267f21fec757329225d449487b30da2190430d8f7487271db41a4438d95d60d94596436981fe20a21a4c6d132590c26aee8b2c85df2c2c5c682f916410b76598836316390b06c95993718c9) (ReplayFast.packedGroup 6 0x2014558460f9396269c47592b08c034df42e441df8d5a077a2cbc75f34650ede2a683b68ae300ec01c86dd0a45159e08788b88acb1dec695455f8ed65934b494529b38e2e1a28ecb5f0a272d843248b5a8997133480f44aba8f21edc20881d32689117606b80a088a30cbc4bc4437a5c21f4221ac637143910ce01a803b228e699460c43e38efa05062c381408797584ca498830877f045400743838b3635120adc42129061efcc1194e108a2056a1aac5ab316d0c6e2da8909130a24ac2b5427d8b364f220fdc6ad0ec2185a0d2c5ad295105960da81b90ded020640280158b5a0d6c3fa83550b621d9c3dd87d90b521b0400a851d0a2614642a78165026e413404041658ece1f6436086950d1a1eec842856481b34df4a55954e81031d9cd2185a90fb21a34349848d2ba215442a785390d82228427a83a107220e7c066806709ce02049be8e052d1902060ab81a50cd2073cb4682bd229a020472e8669170a2df41df98b10c76551c0b2831a810302041df80d904d2126c22e8b4681b349ec80a9287252e10e4b9e40819f9e09f418d90b323de48748c98d37005e03dc06482b3114d00563b394a909961f6436085a9026e005406c965c802b1fd43b394a9099604dc26685a90cb61f6436086930d1a690c1aa87bb091a03341cf880107420e4400a852901de18041e596a9057a4df40598669003e01a41e383e303f62e141df8baf01021154c5884ab0bb2562a040c08124cd07ee33491a10866397421a81fb0956472c90293ad203507ee8d083831fd6469c8f391db22ee36bc06180ff03f63e7a1c1c0c9070646dc8e78fdd03f2176421b8bd8870708bc1c18ff3230248540fa9646870708bc07f86b9231a3f640fc8382886b471c80a922923fe466494980c101fe1ae2219c6690866499cac58c12886719a452e8081a4da46fc8f7921d232648fc06480ff03ea248200ad4250fea1d9ca5484cb026e1f6434685a90cb61a4c24680cd07220e84400839f099a1b04d2183550a6628243c88669086a02cc81b801d02ea068c21989070102157c2b8926d2166497c8f780c9002910ce2198b8503162c6c6988baf103e16142ec84ab17b9132e2d4865b0ece1f6436090852d4e3b8221ad4250fea1d9ca5484cb0fb21b0433484cd0b52196c34a868d34860d542d887bb026a0f2c29987690f225a4413295d108f205e409b839f0ace10cc5c2818b163634c45d78585086a36b22b3c66919f2241c040857113ca1b4c2b345719f5215c42ec849b09561c4a2b8cb6d1c3a23bc17c921c8acf27943ef8985126a188c58c4081a1864a1c8ff8081252640540608014899716a432d87670fb21b0434983a12c4a04dc84297de87971a5434680ef0c1e1804172909b2ba20e8409b4355879616b41aa87f125b50f2e2d6876707960d54be043cbaaee1aa43b387bb0e8a0aac265801903da0f2c1aa92db0fb216a434680ef09ca14642a78391026e57442b2c5fb1dc1139626689e08997650c15587450d521334265802309aa0f6407784e70a65132e3b388a10d824d521e5c7bb0d821a5a134c26909ca2ca44008b6d10060d745b58acd16ce08d457f426995fe139459484cb16e209a45738b6f06820f2c3f0426996ce2dbc2b28b3b0d76132c5b8826909ca2ca44038b6d02f62c541b88aff3366584c7228acc8acb2d9c2728b2916de54147a444cb8ff209a21e5c6b516cd09a6134859b16de2dacc508b7107964b3c5a543cb89ca2ca457f86af2c2625bc9578205326d09a65b58aff16de297c27289b915fe09a41b98b5909ca2ca414e8a5f0d5e584c1e58b692ba61fdc5b698bf09ca2ca457f86af2c2625d45ac829d0f72131c3b7886b16cd0f2e4ba87b9347615c2134cb5909ca2ca41a0829d0d5e1ee44db89b516e21b4cb098c0b12ee25bc57388e1126a24f4957837132522d2c4f58b690c0e1dcc9e0852b099613242b285670dda250c13481d103b6076456688112a0a0a0c46a8b3b04ca165c0bc83cb317927ae3c893cb03321b9cb1781e921d126e65b78b2906822dac58a89b91c3a5ffc5b849b996de2dac35787f716da584c4ba89292d062d9a2cbd42d2f9219122b8d761169513962cb810b137213941a8835d13d62dac53f9685004655040878b5902be2cec2088aff16de1d7c66781010ae268d4263896f16964d942b785b111f527ae57f84e506ba2dbc3af8597021e26e40af83510d8a5ef43fc875314de2c5244bc5ab0125139657f8acd09ca2c5414d8597021e0d3444b880116de1d7c1a286bd100e2dac54187f715fe1d7c4dc8b7113d61ddc36983672cda2b9c2d888fe95072d643db8b4b0fee3f5c2e484c70efa2dc4c9b8f55292d225e56684e5162a2bfc5b6889710062a0a44bc4e5162a2bfc5b58a85112e2d9a542c4e5162a2bfc5b68a8385f20a6c4448b6e89cb2bfc2cb810b021e26e4153834d298a2a74573869503d653349ed80230e6e2dbc3af83450d7a13943fc8b6b301e2d9a272cb6d16de2dc43b586db2cda16c47eb85d70f2213541ec84e50a5909e6208827894df2dc45378ae68b2f2bfc2cb8b6f06aa4f6c1ae8b670d2a1b04566833916d60a9c58a8897900260245b6459795fe2a0c4dc87c30ebe165c1a8815f25ba523459d8ccf14fe0a9c5b58b15273a1fe45738f0f16e1165e57f8acd068a1d7c3e18a83069a55a49ce8b1515ce)))) (q (q (ReplayFast.packedGroup 6 0x1d7ca3589790f661fdc9b2894f0d0a131c5a1853b1e521dbc197403b82f208f201cc0390fea2c7a01cc99b133a1ba43d987f7163a017458885c7007600e42658b1880bb017401dc03b00bf1fec134405d8fee2c743d9899b133a1ba402f803900ba2c64ae9835f06de275c586405f8fee2c743ab86af0f9a25e440e896f26ca25d449488f10ede16c42e085c504d22c4c9f3853b0282253cb5b86410ca6178c3ce80e308263afc0d3405d8fee2c743d9899b133a1ba401c85ef163100ee2c3803b0b8a2c4a01dc58b0b0e2c3ca3b8b1280731d5c35787cd12ea24a44bb893d126a181c36886411eea672c3b6985130ee00e40b286f501fe103cbf4894310e608a40a8818080731b4432083492cbe1bd201bc6b3149500aeb2d973880331b4c8234011807200ec01b8011095a12dc00c802b138e06cc4d3403b93a2201401b4019803200ac01c85b9135900e64d98593006f00644d6802b04d200dc01c880113662744a60875f133100de134802b006e108401d85b700720afc4e093c11302206cbbc810f134201743778efd0d2d01764e397b31331016e35699d2807700644d64039803226b413489cb005616dc3ba801900221f6c02d805f0a7600e4a41859b217e043c01d805d117e130a02ec02b0fb60064a41859b217e004440184af023601744b7860f13a1017601592af09f61f8a01dc02b002212542f0832b12361b4c95787e3138e13ec4d040398a7600ac2db87750022125401c85e10656247448d86810db61b4c9ba92af129e1f8c5018a7b06be06ea01cc011086600e429d802b0b6e016c02e805f143e4ed453d99e314ed00e601580190022161c2c28035143e12bc29d802b0b6e2ab4cf18a9a806b0d6c2d4800a803300d400c8037889e274201ac019100a274200cc019076e0064a4182690f8600ec01b80190a5e14e40158011092a016c01c803500be143425184c3082e4df424986cf13821dcc75e832a894700ac28687c3007600dc00c852f0a72004424a803926fa4ed450f85e125a2128a286c5b51365128e0158011092a4f0453c930514a5113e008843380b6017c25140198032113c219990f02260d342d485bf0a1a00ac3ed8ef11019143600884af086513ee015835f06ca06ec4ca44338b7e004460c880308662742227c01100b6017c2df844f09471d9c1ad8803299e130a227c2690b6200ac4e884330852583475e86970f963bc44e544338b6200ac01c89a70b864df44d991371381005600a90be86574b943ef42bf8dca00ec01c951a8237287c0878a3f146a162c51d402b8c4600ec01a9a630fea1fec3fc87f708663d842e382691382271c4d689d113963af441d401bae36570c7b740118022006c3fb89ca8037188c01584a30f86006c4069147138e046c2d589ba82370afc2d886d31de2046c4c099370fbe299459b946914c5046e3e18a1f26ea206cca48da50e46286c5099445142d006e00884a30056451c2d887f9100e2adc5b6803b006a4ed415b8a59084229f49a994691ef61f7c1af86db0376282a008c4a30056451c00887c30f2a20343f687570b6200ec01a85c50b8e123420b8a1f003665244bc881d0236293453a946d14c9046ed31811b14a620ec59b411b893643d4cbe8a688037295c53d946d14d90046251802b002206ec3fc87950656046c00d850c8237016c01d834d07ce0d344dd805b0076017408d83a31e722a74189432b8ff226ec0dd8291072e1434090805b00760f9a0ddc039006a646200dc7f9052226ec1ab803b006a04c45084011894600ac8a3838f070a1fe43ca803b006a017402f8011003615c477086df0cde1c7200dc035007600e460d837e802300ec00d80350c7a0dac0088769294e06ea008c4fb1376160c1af87570b62188ca928c090d561aec291832b0022113c29c85ab0f3a28a417c8a128a47016c01d8f39067113ee09089ba89473bdc4e8444f807600dc3a2896a87cf3ce419b42bf8b3626ea015c02b057e20144058aac857f20240158617228e16fc2de805d0a461874319880900be1bbc338802b0b624f044c2893d126a1b5c2f685cb32ae61fc32082bf30a21bec33c86b10d5a299c1f3844f017a128c473890f0b22528c4d942bf807600e401a826f18360afc2278231100a2832227c035006e40a427f905e857f2014538402ba28e148c31988090b624f044c18929130a24f449a87730c3a17cc2f685cb007600e40158035006e017402f86b90dde1abc33885bd0b7e1b043ab995730fe61dc320985117721e641378f4f18360afc1f489fd1316374c6da42bf8eae24a43b986410f3261dc36b87b509f613dc15f82af09fe113c84046c1a7822614a0e8a7d036629642d389f11532188458346b9a28e148c31985b127821ae42d885bd0b7e29b453193b526a6291a35cd1470a4618cc36b869713ee16f44058a7a8d2f271c9da89a68c671fec311c05b00ba017cbb24523901620248a385b1007600d44e09a630a462adc2de85bf2af62a045398a6128da201455e4523a28e1a5c30b86230b6200ec01c86e50a4618cc31b992b130624a44028a2d333a289234bd1470d721dac34b46b98b6200ec01a8b850b7a55ec53e81b314b11a5e8a385b1007600e401a85bd2af61b9429186330c6e1ae44c189290d2e266235cd92b138d1a5e3ab879b333a56f451581b31451188e4028aac8c2f) (q (ReplayFast.packedGroup 6 0x6ac0c2887b0062014c7a5806727da02d44128f448213011c2ed8109028a3c2c05a81cb06910ef615e860b0c0e06c477a818510ea232402981b99e96182430293e883634c840298f4b05ae3c84302860905c20b9c71684dd1e7a0fbc1dd88cf123203e47ad88c910ba011c76d81b103723ae41de80b502750ef60e092fd0d363d047a280331cf106e6023812b024e3d4471f8ed7224202d434d8f4481f3181c302879703720fdc32c4055818e03147a28f0b037a1752029c2bd1c5a182c30486070c0a014c02a8eb902563d442fa812709ce3bd471f8f3d030a10e443a88c90779014e0298f211c5a06ac2fa8ef480ab0af40238e2d0c161824303860509ce3cf42fa8ef5030a21d443988c910b60eec028813a80a738b427440479c5a011c75c80fd01f603d47a58f211cfa13a40238eb901ea39f407e8f4b00aa1824303860501e6233427a84e71e825e1479e4047808e0e7c79080f701de39f2023c04d00a6182c30382bd008e3d2c07c80ff1cfa3c8408a82d305ae0b6c74d8ef5030a21d49fa8e2d0256049c7a88e3f00da5d6426e8f3c808f15bc73e804d008e00fc3058609025604540938f511d3638fc06f806d101e20bcbac84e71e791f260368747824e38fa398c0730d53045474d45f585c20b9c252456f80aa014c71686090c0e03c4235931b09ea3d041e788db10f615bc77a82e1094915be3058607030a0af4077456dae3e560a28dc5f7116a15b2250d96f0bc91236b0081e90be91156585816715b110ae08098ec869f60bc3c9939101e109ae2da849b0031069620b874680cb259457e4035834a1fd4402880310020194334834f06ba4f6c2d6868d0d261a54b2780352bf64e7496d817503460e3c1c58391039e003c09b826b1c4a4214bcb848c834b019440087d70d5224941a785a9100a1fd439886d3034a2db4d2287df130a24d449e8b771cba1ab45b689252c6628f46858da704de25049b48c5902f2215a0d2c8010fae201435487310da60194492834f0b52200c0d2842b0fbe26144c1893d1252146c2508d2d08aa667466a44a190021f5c40289250da61f7c4c3881d13024dd44c18929130a24f4470834f0b52200c25096331a0a667465b44a18b52128452e86b1082216142f298b90ade04e4044810132d5146e6c58ddb1bc61904b19442b86a62d6a0d2c6a90e6220143eb81a50b620d4c338842a834b1aa439887d70a361d9c77c83b5034910ae3eb845b08551cc603288010fae200c39888050ce62df45c287590c761b5c5c88d468e63200c5ba467386a632bc6ee451b8ce6146c1a7851f0a9e200c2d4880509c64ab43468693282119ce35487bb0ece13342c082ab0ce6408404081bb09ce042c31946738f761d9c26685810a9e0d3c2d48803100a1464339832d09c64ab43468693072204dc8428cc3091d19ce1ec87bb0ece13342c082ab069e008c2ffc1ed02160cda1a9c5b504d101961a980650f761d9c266878d0b020aac1a785ff0b524f6c2d6838f0d264b6c077810b09ca008c1ee84e7076501963dd876706a613343c6858105560d3c2ff85a9100620049ed85ad0d1a0194339854f01de1392032c3531006200403280d88ce71e3433995110c5e066c1ee836d2bca4e721a9c34f0ece17fc401880510021fd42d692ad0d1a00d4be095fb25b64e743a28391001e332c8368730806b1fd44028fd70ece0d4c40087d71006040401a870304d21f2458b8b1b163a2ef4cf147c98f924e84483898108221614cc147c9970a2dd45a88b5f160a18143ac87c8920f2d845658afd30122d6a2ffd5510f1e0edc2ff442bad262614a0e876b069e181435687590c92586cb0596230c3209bc0b0936b100a16a45eb849b085631ac95a8bf491ff1d7c3ab8b0691d716241b448e78f1667423e2c5870f8912b625695d09187171c26548bf8b4a4dea453c4c70b721c3a450caf702f62bd244bc5b108463f5a435c6e52b3520ee66e8b068aff086caed81170afd09ce36a849b02e217842f2827504e6150c2a093aa8fe31ca42b547eba59e002a3ecc2bf097d1d863cb915e856f172429382b68ea70f64219474d8b06113a39bc5b727ce56149e047278eb61dacc9d47239fd244640608fc88bf31a7434a80d10b5d17de36d95968beb4a94c1583db0a1917ae2f585f70bf217d430147138b0e5ada18ec5870eae0c721dfc1d70459004600883be82b700440ad45558022155237dc01114911b3e008889682bf00440af46c1802228ba35cc01127a91a5e00889228ce3004447f4091802202422a2c0110a89154e00885528cdf004439b4477802211da19dc0110675024e0088092801f004400742d180220b420f1c01103c5194e00890528c6700444ab4623802236f230bc0110fd5183e0088752829300440a445ef80221c9a2f6c0110e99087e008821e8bab004484345c18022668a2dec0112ef515c60089a0c8a4700444b8450d8022636a27dc0112d4112de00894e2815b004405644a380225fca227c011296910ce00896948827004497643b7802253321a4c01127610afe008946284c70044a3d423d80225082114c01127c106ee0089372834f00449c3418180224a9a011c0110045019e008806682a3098c2e885ce8237046c7d68b9e8237230c83940e381c649ac2ef926481c71754d02405d8ebe51ac02e87f9168101762c38da512de) (ReplayFast.packedGroup 6 0xe24bde80ef0041037610d968501ba536a1c4c21b03c257ec19c80dd82e6071cc4740638572078403180dd0712623c1c883328713086c0f080dd27320cb61c4833281bb018c15c87c101ba623c47a82b90b76018c10d80dd2642611c0f0988f067263fc7d888c50292088c804849307f60f842c684c28293202415c40dd8b1e086a031c21b038e10240f098ff0cda0ae42458fb10f82573403181492f95018e40480dd09b6132c007402187460cb415c880909160784c7f88c504361f0401081c701ba136c007852f07fe531c33640218572088c10d9321118a16ecc239617091e0ae446285bb292a018c030848902e60084baa853107c115be090800e89af01f480499eb00450ae60f082b90e8a0ccc1af848b043663fc7d883ed118a5ef4a6287432a4615e43b4816109ae15bc65d82ef15f22d1459e980d168515be3b487430e6a2e441779351130a260c4c0941d1252206c2de99950add135e26b85db170a2c6c5768b5f16ea2e245c385890eb23c3a2edc5d5171a3c9c5bd45d5a6a2260440d85bd1e4615be5c5856f16c116f65bc8b5b0adf23fc2c4994889af2d045a38b3d1e462d0a25bd0c9203a49fc8b1929501ea448215cc1e131fe122c1f682b9066e0e44a918136857312dcbde80ef03c263fc10d85bb2642673c33482b90b7a122c11086ab02c20fb43e08115021e0e8c111835f065a203425285810c0614c43aa84952012135c34c8f8b1f721e9c5bd44d7a462482c86691d109ae419225bd7bd01de086c99081e131fe16ecce7866909160fb446287c10ea20ce425294c5022a20343019009272e13442b7849285730784c7f85bb04360ae499099ce85730784c7f85af09160fb40f098ff04363ec461397bd101a1d7c0b084b71cba2c6cade829b057222545af8b4112ea68d22decf132f7a0c4a245c5bb06de122a2d7c83b11591636030802102e515bebd299bf07f6180a2a2c7650b0213643d8448bb19a536a205c11b101608a420582930baa0a54bcb828b0ff21c4424587010b91046e2a7822880a7046c40f85dd00a508f611e97ec81c7038c89e9a55228111862308b8e8a0b31dc2d98c6889ff2cdc2dc8b3889fb413c05e9248845b0754116432f92ea24a44bc85b30ede14ec418832e89d30d8c1508777104112ee36f85ae88731d7458044198e0e36220f1c09f03c50fde3ac93c687e7008443543ed8f821b2211cc06104710f9620c9628879f1a942fc43bd8d5e24e21ddc21b126d0ac648a82b087631ee4282434986f62f12181c7410761078e2d581e285b71d942f642d58ab2019a0dcc6a7091d06c64bf8034835b2c7c5868343158506ae3148b0d06ca2b720c4cb1f15ea0d04586414596162cd41a08b8e827b2c2c57b836515b504265838d87067e307a07ccc3519360d145d340eb857a3f0c31440d795ee0d8c585405392e6014a063c735126503161b992a280e7027c360402f81ea00ba02ac4e70a5d014e8dd8973215e0b1c90c404b8356053c1598303129900be06f802f018e57f2024d7e52b86539a023c207042a1842022c2c32e0221e47b7400180aa3cf42738f4b008a015479e80531cfa011c2768f51009638fc0008eb90bb602fc0248851027a3d041fb80eb075a3d6c21496348003012c71f86a9008a00040298e7d005e182c30480df00da61b2025c0551e7a13b47a8804500a639f408e8e9b0096049c75c404b8bb64c0402888f680930fa4b4780c4808b01cc02980d71cf9000603980551e7a014c73e80250092012c0228e3f024e3ae42738f4b09da3d442ed800101af13f427f8f5508e23d02039c0551e7a04240398eb900a639f406b80df0d51035e0398eb901f2398406b8145022a1f2474d40d780a639f427e80d71ea905160298e7d005e182c3048e131092051440840f99e8a01cc75c873101f20516012874681f302f40298e7d005e182c304948081af014c73e84ff09063d02039cf45027214e403986030bbe031c1f980551e7a014c73e84ed1ea2214427f8f410906398406b93fd10b6193a06bd58f2ee2062474d40c58c12181c27f83ce80e7177c134405580aa06e402a86090c0a01cc7ad83f1077501ce02a86090c0a0eec02b83ed07ca3d147a080f908263c2c20580531cfa01cc2de955b1e42135c77a40738c16181c06b8e3f00e63bd411887ef030501ce31584bb0f52399a02ac1451d72231c42380531cfa01cc7a581b1018a031c02a81ad1e163d1477a8e9b0a8a294479041b1828a3ae4464885d00a64f5c73e41ad817e062608e8e3e80e700a446381451d7201cc74d81451d72232c48888c911f221740298e7d008e1a1433b872d024204747a88e3f0bb610e46ae85910b1a503c997973880e7211c0298e7d005e182c3048c9f01be2f1c27f880f1eaa3d0403984831cc10516463802900a639f4017860b0c12049c08a8e3f1d3601b406f880e80a7014c077410989ce3d2a07cc4751cc1014e0298f3d01f20b6c1698e2d09b9014e07c82d51e6e06c477a80531e960af430586090c0e18141f783bd035a06a47ad8f0b0776233c463887b11a6062411b8e61197e0ffc7a083cf09ea03c207cc0531e963c8415e860b0c0e06c477a81ab030a21f449d80f91eb621cc42d887527ea0ef479e840509da3d440848eb9022a049c74d8e3f004a05140e581c71e16347c76d4145857a182c30381b11dea))) (q (ReplayFast.packedGroup 6 0x9bc118903500e25f9443888691276195cd2f8475111642548858071035e0a02038c1f5226a08bc1c09140806b02e48ac80bd206900a61ce90948033047c2b7401583620d6c401801504d20064005807f005232b446b8985127a16a46518955195500a6cc385ad00161d6c03f835d100609a400c80150b6a1574054876b0fb6200406c8585082201c401a8d79179e1adc0b387e715be4f6c1b8868d026a4674014834f0202305459640d9806a354a03fc35d100609a400c801500161d9c2d485ad01b207cc19f807f158e16142088ad30da656e418c895883e72be43da858508222c145808ac10da60c6c0ea98e281b3200c0f98b0503e6006400a800b04d24f6c34685ad0b520d7440185b50ed630445698d6506be2d045ba8aed0b0a059c06c41f3800216b42d4876706ba0054005801904d21dac3da86d311ae26144c18981283a24a496281f30eb60a74a0084c50102665403f41f391ae2614369800115822be4208999881030754ccd8326802b200c134801900160d7400a85a915fa1d6c0f98d69179635340408d6683e72d7c565823516b500561ae80190fb607cc100822b002a0404569889316e908ae2d0835d053a002c00c876b0fb61d9c267847f002a16c408093a1130a260c4c0941d12524b14cca94df159d08061ae826901522cbc01a85b108fd00d600580190ed6200436993a1130a507449e8201159e16a46a889dd2c6609c401a8ade8403006400586490aea58cc2d48bc883e709a400580190ed62c1458085a908fe1b4c0f986490b6254ac3ef41f386ba2be45918ac7046a2cf2084c89716b9036609a9188815306c400c87db1002002c45080a902f60d7452088031656602445b40a983622c34005801911421f6c400835d1482200c58b82351635020632481670da6126c3d340718e5a1cbc04740298102172200cc0710fea00a43eb800b06ba2014054823f0fea2dec014807100161fd41ae85ad0ece200400c81090c921d6424d86ef259e2ffc2088585125a0ed4a5485390a9e036460b8da12c7a0fda084c7f506ba0064038800b0c9200a424d835b100a1bbc4008bf30ede14ec7238e5b1e5e2ffc4b483b508fe0c442e6881d0b623894665997d023a41b443f401980e2002c324802909361f5c3fa835d06b6201405487b90b5a1d9c40081d5046a0424b119985076a05840f982011992391c72d8cd312ce173449e8e25003220b2100c6b10dde4b3ca548cd30a9e104406c93f90a1507ce3fa800b005201c424d87d706ba0d6c40280a90f72075411a93db0d261ac4bbc8cd30822391c2858cc90da202042658cea821319243b387bb122a50744a58967146e368472d8c3519d6332426692cf0f1a4e442c084cb2abe0202054cbd5196235fc6bb875b0c92059c2ba849b0f4e507436a86d112ce2b7c5968e5b2d06358c9c88d0080e3200c3fa8b8880531fd4cc38da30fae00a43fa99871ab100a61ad85a90fea00a44018dac80531fd4005864906ba2f8c660829d067e02a2005c8010fea002c1ad80290b5236c2014c7f51002002c0148e1b06ba307c3eb8d8710062e144028071160e2204a0e860503aa0cfc95e954b28b60804378842f333101c66c3835d183e07544588015160e042408094dc80170d7445188010362002c16e807110062e14381935113024b145839631166101c6c6c802880330474a8c400b80521684967835b036201c44008803170a20145b685a9001600642db8b5280331acc00c827115dd006624d86d313ba00644a387750dfa4abc2fb8c6480e3661c4008803170a00a44028b6d00e218dcaee8e5c80e307cc0388b7683e71684b1987ea80e3252c48a954b160d00d631b898f061100a64008b6100e220044028b6d10062e1401487f52b3a00d41ae835b0b5a4f6c3b399870d562c1c5a186d3093610442c2831b11c224f422189dd04560d640f998e31af50d6619f8001333108ae49e86d300fe638c369867b0df208ac5d881d106be2f446098ba306c64f2c5e1407190021fd45c640298fea20045c68035100200a403899871b1d01c61ae880110062e144028b6d0b6a6754038880106b616a46cf8d55347e2c1a038c801330e2f7a014c80110062e14369880516da1ac424d85050b6a197c0b984111f2e1614038890b11c600a41f894a30636110c2b585e12afa24f4044872d017e03f44ee8a1504de06dc0e881f32ac20d644f745059002200c5c288050a0a0d745fd85230a626752291cb6d0b6216dc6dc857926a268842918dea8af32fec298c981258a58c45834523884634a2282c801006a35aa26dcc0716da2f040bd8bcc89772b7c6a58c7e88a3161c22887cc896f1bfc384859c89171afc95a443d8f8211bc068867f09750ffe56c8ac306ce2afa1f6c5050b6e569a1c4c6a703da07ac319432d8e7e23d43bf800e86072c6c3248b16857313342eb80ee82e710442c2849b087a0c6a00ac599002a5d9a0a4c2a9320d0376b42817280d7066c9948dd080430084271806304364c84bde80210572122c0f08fb107da052406e8223026e03bc2a884e71fae333c8e69207203a495403581a920c2402425b40dd83c23ec401098ff209a23142dd821b0f820e4418195792cf6123a031c10f0a4500860f0821b00424e6419681e1043600849cc83390666018c15c848b2f56180ca8f856e8043018c15c80dd0722) (q (ReplayFast.packedGroup 6 0x124257845c80931b1438d9119017640d476880490c221c6c88c80bb206a011403a80b5003e442c0ac84b508ea00a48b392f308ee201c89384e70ec22c1a024c71b223202ec81a80451da2012c022801f221602d405484b525e5011e30985472295007e02390350176446438d804d1da200a40228047206a02ec88c801f00f643fc0a79167016a02148a0823700e20fec200952722a2452c0f88048810b011c81a80bb071e4462026c047206a02ec88c804d046e0e3c8a0407b841e070cb9892d302aa1832026c01f008e40d405d9119008a02d4026807b041e22ca03dc04d003e011c81a80bb22320114014916721fe3dbc43a886900f6452c30997e52e3607c4b2880a880f743fc7b7887d11ba011c81a80bb2232011405a8453080201ec10a97ee80f701142008453008e40d405d911900520144768807b08e64544d2f83cd074a0f1a03dc3af00f50136023903501761c6c88c401f8dda013400f8227008e40d405d9119008a02141fd84012296025c107973109250216023903501764464026801f044e02d4042914b012e070c0334097808a00a48b390ff0152313a042c047008a114c85a404d808e40d405d9119016a01348a584010945013602390350176446400f82270052459c02780b5009a060c43e88dd2e8a45441fd84a2809b011c81a80bb223201140a6814f2b0243fa00fc02934be11cc30e802934be11b41fd8227008e40d405d911902f201148b3804d00a202d4768884b010a007c00e81e90c36025c1f0860d0bf613d42e58387224e0284bf690ff0152006cb8d82bd058e21c483f8901119a457c3cb8548803743fc054801a81430bdc3ff87ae810b011c81a80bb223200a4d2f846d008a3b4442583fb044e459c05a97a70ffa452c0f282472282560487f861300e2006c25180a880e30b0c2519126808f011c014847534bd011e02296f7008e449c23d804500ea3b440389119049209443fe914103e2083c16190ff01523dda038c227008e11ec0228075009e3b4403887fd03e2184410b90ff0152053c433816880e3089c0239127008a01340ee825b22820b0c0c38873113e4c1c0a180a8808f3b4405a8045008e446423d8179010a114c2e896f703ba01c40e2943e80e3452c014916721fe01c43098276810b3b4405a8045008e11ec03a8179014202140ee838b04c90216b7b8044808f01d40e48085016e011cc2940b788ae112404f8615052d02162578084809701d498484750c2211bc104917c808b012c02288090e463f2405b80bd0c5a442c0619159008a172c0149167009a0144027839d0be20e3c89391410f2e0b0c18388a91202152a05ec0451f92030c8ac80b70e4600a48b385f1072e0e748938797224e44d47688b0705660362022c04b017a011403fc0151019011605e80291f9202dc0619159008a012c03f872330c2459c768846f08f61d04109839d226a43fc89382b30b5d02f63ca80450e463f2405b80c322b201fc88581f1009a3b441cb9135017a036687f82030422184205ec14f073a0e3c893914105660b0c167407f9f9202dc0619159009611d43918029016a005405e880d0f2a01fa05ec24d037a601cb8e407f8e463f2405b824d008a06f4061915908ea07c4014804d1da20e741c783970fee449c8a0913508de11ec3a0878121fe4bbc0ce98f10566338c0a682ce808b3f2405b8045018611bc8ac40459f92030c8ac80b70e4600a405a804500fe12bc14b95270c5a11d40e481c32216454489390ff34be053c05e802922ce0134028804f030a21f443988dd113e0f4418380ed09ea1e542ad915e80ff01147e480c322b21c8c321804b8e463f24061871b22b101167e480c322b202dc3918ed1044e093412a82490c2a442c02280151d1101167e480b70186456423a91510e4600a48b38ed10852111c8a583a7008a101c8af8e39119e21eca73814d029e5fb487f40459f9202dc061915908ea45441d380290e46459cba288d511b6232443d83b929ce43fc0a6823c805300a4204804b008a3f2439180b72f9a1c640e5824d04aa11d4231404580fe012c0148ed1008a450409a9119017640d406c96f6826b5cc4be681fd08ae094a022c029082600a40258ed1223202ec81a95ad0c220f3c0148409223202ec81a804d06be089c0228fa2825f01d412f82590ff901fe025802900fe446439180bb095a40d2022d141038207340e3910b224e43fc054804481b301d4130825b0ff902a687f9127056602a2025c029009640d405d84132231012e03f87232dee01fc391911903e200a405a8ed103ba1704893865108f611bc30887dd041617a487f913500962024bc6404b809a0704885804b017b0af416380ef20fd01fe209802980fe00a405cc283212900a60149127006a425403f825522b2030c7e48ed104925744226844b04a20a2c05c80bd0c060054406879f0fe502f60e5906c817300d484a807f049a442c1289141058609548ac80c31f923b44124844b2296013402787950f520c1c8af815111522404a07407fa2b2030c7e496f7006901c6885814f017640d41378723212a459c038914b017201fc11396f6817309bc391909508a6014443e88dd2d5a196c1d2915134be0f3203fd4e708ea4542038d10b04de1c8c038807f03ea02a6097913480ff459c02797e510d2222c13d4071a2ce184c1f8910b035e) (ReplayFast.packedGroup 6 0x3a03ad6f7031e032c03381932dea01d4078822503761f6434b40bd94b602f407840578192236444784a700ae0a020c1cb0b068a2b620bdc015309905ce00a8b6316ca2c9c2748b1282d70b8c0774169881e24c20acc53b0ede23cc4b388770a0d055624f864b0de90546aa58b16829f05fc59640f78b8656aa070c6d903ae089c18a87b316362efc4e189c5160a0a840bf877b0ebe0d04aa2889b148a34bc45888af01ee06d444289352a1a090ca1c856501c202ec28183eb3169053635d858b0fa904d62cd87390552194a098c1d3110210b40ff412f85721392076c6070dae285206cc6b102e5030e3da92af29ee20aa05ec7910d150056402801481733b841ed8348816f1014a5640ab8da6223437a40a9a0263fc491040a1b2ce58ec0ca83dc812f1d643ad8cde810b3c8cb0d960b30220bfc1d44051866e0fe434e81b8809301245b2800b0eae1abc02887cd12ea24a45908b7b2d062c2a028c051012e2d1a028c58316420144585844f166a03acbd99505148201c67228b7a80a32c2c0288af30b062c84005844f2a0a2cd4520994116f501462c18b210d5e2c2c6cc844f16690126038804900162c4c0bd8b270da61f0c0288085199d0146038804900162c4c0bd8b2717661d5c0508b3900a20d340a59a1f15fa0d1456580a906be116cb3b811d044502a65898afd00160be43e185d48143002c589817b164e1b4c042c08508b62bf4393809582be2b2a042c00b0eae1bbc57e8085343e25d4494851d333902161a29505159501263698bb300161d5c35787c30dde02141af874d012e281ca3b85b1012a1f7c0248d47130a0cf417a893d147a20342f99388812f162c04040858b06113c0058757012a02142af40958dde1924181817b165502165d986d3269e261449e86af17621764040c59304d101ee2d8835f0bdd01c600587570d5e1f344b792af325616c40289483164e6884589405192de4abcb49835f325616c44ba89290eae0d342f7845b162659dca62952115fa042c3a28b5d333a1b9c31b8027804e18ba015d39115dd002e028800b00561bbc406405180162e2c0158b6d00a2161c038405180f613d40058b8b11fe1abc3e6896f25d225dc49a888500a22cc43d98ccd0dd2171cbb08aef11863ee4062835f03ae2dfc58e937714461594a1c89270476090c1f583ab04ea211203dc02b16da002c5c588ff16a61abc3e6896f26ca1ef4d148b6128f22d0c03d865115aa01445988b071c8a2dda03dcb5300562db40058b8b11fe1abc3e6896f26ca01ecd148b6128f22d0c0808aef0b562c1c0258b77301e2b5203dcb5300562db40058b8b11fe1abc3e6896f26ca5adc038da2916c101460058b8b11fe1abc0158b6d069a0dbc03d87cd12de01c49b287450f120cd40288b5280f7160c2c3844f16c101c61b780712ec22d4a038c96f26ca0dbc1a6800b171623fc0158b6d00a263b419a8b1d05321df4c6b814116c10146080810f0e262d82015c02b100a2e2a015c59311fe1fec5c68b6100a2687c4b792af32522d4c0158b1d1766654cb3893a100e22cc2015cb070ff62e34357807b166200ac605837115dd01ee583834d2f7a5ee456a8b77301e2bba015cb610ff62e3402888ff343e25bc957992916a61e4458392e912ee24f43e1814b0d5e1b4c598802b053a302c0008aef13d62dfc3b993c10a5616c404088bf272e1bb456a84b309720774178857080ef0d34338955131da4d04b4286a703da135c01183d9092501460288ad5068a2c1a028c8ff0ff61abc5c686d3160e0d04598815f2f7a01445a18b1d03661624a6980718b6219c4d23402b97162cc4377807116c216541ab9873005501c63fd8b8d06ae2e2c59897b312de4abcc948b5325d225dc49e86af18162bbca138b1d053a0d043698ad501020dc44f58b7f0c0e1dcc29540518ebe62745b08b53055a27dc2dc8b432cda057c1a28ad4809f002c5c5404d89aa008a025c09f06ae04dc1d081e2809359b421d404780460afc7b54045853a1d6ca0040358466220a015cb85160e2b54357822c80531abc015401f8dd64d3200dc045003e425400d820f286d006e00f8035008a01d405a80b30036007c05c401b803e00d484a825122820934885824904aa089c87f80450052459c76895d10896452c309839d224e0b0c00d401f8096011405a8049003e025488c80bb016640d200fced10096011404f8207042a1cac8a8820f21fe007c88581bd009207c40149167009a212c023854722960e9c73f8051009e233c463886f11a605ac1e6814d0c3a0672026c01f221606f40258045013e0124026914b08021b94afa819c809b3b440258045040e085439591510092007c88581bd041e43fc0f8802922ce013c30986e5033a05340b5887111a239fa024c04b06ae011408e90d3226a0114025835d013e0774024801f221600a48b38ed1009a446405d903504ba184403891412af2085cb53831921fe452c3098d711afa3544098858b22c501c62d2916321a644d4025835d008a027c00f910b04ba15f48a0957906322c8c593858916650136141804b809640d405d9119003e442c0228049037a4b4c1258ed1049e09143fe807700d25cc42ce9141044e02d4bb980ab07f620f442a839721a644d450c82f120fd012e00f910b008a02d47688075025e02ca024c0450e36446405d903500ea))))) (q (q (q (ReplayFast.packedGroup 6 0xa7426387b912121fe40e486d52cea19e434287f70df2013c4a5875b2ff9078e18787f904de09d41ab81e28623171c4b387f90392070c3fb804f046e4cc41054171b452081c187820f03ae172c48f89090ff2072436a81b1047e1ac446f941b02e217842f280bf04e2308407e940682b305640f9430f999a0c3c0d887f90392084c3fd82690fee013c7239a29040d0c3e3fd830f199a084a187c30f040e0c443a1954886230c3c2cf8206861f13d413487f903921edc26381c3061e059c0d7820b0efa42644b082618fee0982187c1f503860a7426387b709ea09a43fc81c90fee013c101876f1442059a185c09f11490c2635797b1067a24f4a0e8b010c923be481398250ae628f41da8ac102c2125413799e4860f1abc580961325922cac0af8ace86071abc134858b168e1bec5f48af9068208f217dc21b0b765a1a17bc59b241d0bce486897b0f890bc625a9970859f53d456741318daa04c212ccb6d0976096426d8cfb129234d2126ca8f140a0d9451c41bd819e09340de84232e390b26197956a855f1d6431d8736819323f4a3840ab8d5e1ecc3b686410da21d6cb499a2f001242b40558f250abe260c0d485d901920c0415784f710510b1e49a893d30fe61440bc826f1c050b164768981068248cc9e692c285871cb439492b285731ba40bb8534855b16fc03b427d8b8a09f214bc1772a5d09ee9ba881b0f8909860e288312d06080c5a64251966e2c3c41b8af8846f5a0c0b342358b56012a116cb5f0b122d0206ec3511e2603720d7d917032f06bc3fb8a9d069a3b341858196839f07b41ee8622835f0de43b1419782ee0a9c1bc968505da0bcc0f680232e5e065c05b838882ef1fec134822d0f1608dc561823502ee1e1c3bf87890e8a1cd4128853b1a7e0dbc1a686fb298a0cccb428d29177607b40d781ce84a31e2c56181770f161dfc3b4874506de0d3419a810f04162c7458986bd0eae16cc22842378e8a06e211ac003045a1e2c3fc8b1a845b1fa43a2836f069a0cd419981ed0d4e1e2cb428787298a068c3c480f303721dfc3a187350ff204841a69685004608b452a839f0b9e12fc3679965098508b61a69685022a0e8c02986431c4a1b3a104c2c924dd080e29d800b17a5073e3678d0a835f1afc25541778f121d140bb81af0ff62f9c0dcc36f2a8106be3a281af0ff206e43c3877f0f122b8c5a78b530c4a2d420dcc78b0f122c420bbc1770f161e1c3bf87890ed21d141b795410ff206e45618bef17d62fb43ab86af0c8205fc5cc98af067a2eac69e87ce82ff190435799310bce05fc49a8f7512ce176438241b98efe1fe40dc81c580162e120dcc1770ff20dbc3c387890e8a1cd43ab81b91b8e000c1a694c506665a1419a8c6303a207b4080810f0daa07146db41b982ee1d5c3fc836f0f161e243a281b9039e30e468c834d0daa09c432083352b62043c2c38d10839f05dc3fc81b906de1e243a2834d06665a1419a81d103da04040878b510eae1e2439a80030da2189462f81c58b0e10943678b3683731d140d7c34d315d05de3c4821282af1564267830d05d2185c990827a827f25bc9578977127a24d4a0e84f50da61abc9d093510b62108c59686392c3a258c4b698250dee3dc411795f11edd04aea68832312ee5cf4ce640ff8eae1ddca69855f1e4a02ac85682fb01fe1764260407386ae027c03984bd0789049ed099677066e0cd434e81ed054e43b204bc1470296025a06ac2a7066902a61c48336812f025c3fb8097024e0454095812907420e44273839f100e1e843d480a90096117c20186a30e66019c2a290bf2ece1a540ab8fd7066e073c43183bb2d1a2b3c11b826104a2063ca28925d0b0e0952054c0970f52201c1cf8127022a04ac09483a11a7213642b6857b1fae08fc91692a1252a4954878901d240e1bcc1874097824e0454095812907420e44273855b199617f4a598fb509b2025c85f97671fae401c03f80d5027e0cdc0bb886307762f240d783411751025e2fe8539000652bc3fc8b510ff20e7ca768b85012e0a5c11a822d0412080c0dc81c5096202a41578cec852f09a45be83bd170a0a5c6ce8d8d05ee0c7214bcb850ede53ec2c5896f13c64d9417b94791bc90a063a287a1065909fe10c826884f70e842bf4015802a118207cc01501f1062600a8188835b00540d64277802a1a1a13ac0150a51098600a88e884bf0054218425d802a0b1212dc0150831096600a8d3284ab005413f4253802a10ea0aec01502b9094600a8346849f0054613402d802a00b2125c0152061091e00a865480f3005403c4245802a3e4211fc015199d08f600a8e94846f00544fc4235802a387a119c0152d3508c600a9458845b0054a29422b802a515a112c015139d088e00a89cc842f005463a4215802a30ca109c01516a9084600a8c66841f0054578420b802a2c7a104c0151c11081e00a8b62840700546774201802a2e3a0fec015188507d600a8b3283e700545c041cd802a325a0e5c01518f9072600a8b86838f005464d41c5802a37c20e1c015161106e600a8daa836300545a241af802a2f820cec0151749065600a8ad6830f00543664167802a2de207bc015190d032e1ca80ca806b00d48418adb15d2059c55f40cb873e1eb440487f7061a03bc07b80ca828b00540a24185802a2b7c5798add15b6509c57840cb8b36) (q (ReplayFast.packedGroup 6 0x166c2d285c8801b0e843fc880b001d001e377807e800b5bdc00287c10d221a943de87bf1ca23db47688f590036001ccd48ead01e20c640068f1d0442526a006c74b0e7e06f41ce82ea800f1f047b687bd1eb25bdc72880bf01d61a943488e8f1082097475697d90441001600380052a16033cb7b83a3004203440309685001a00741ff816f10c500760bb94ee801b0e8c17a80212c7259cc9a0830d0d2a58844318abf032a2b645608ad50db61d7c3b58d470fbe18dc4c1871d125201fc3ce85390c050016a8580cf2dee0e8c01080d1016a0184b429003228248f48f6926503f206542f78acb001a01f401180052c7212a418680770d2a0eb456a8ac9317651b45634005804a0014077819b216246f407a93d70352106c43093ab092e126402b400d819e47b491e81f901a2499406a90e7207a20e43d6926a800f0034003801d2fb252541d1806104ea0c4a00ed6f7003a42c480190e7228248f405f806d01be4f5c42d885d10a64fd408396f3067e0d0c0e1401d80361fec3fc95d30fee00dc1348bbf038a00e43b8827d2ec200740bf864115ca0c74571401da20e2baa00dc0eb03550036003801d057a5bdc4ed800d003645047e490d320fe01b418c927710b220d401895de801b5bdc15e89db001a419c7db80bf026e00cc42e813b01fa138c8624033a7ea00c4b79400d857a5bdc0068fbb2006293c18c80df1092210442a80b5020e01a4059400d81ea0af405f931d10b6217442393f501d20034045803183e2097200ed4833351001e00399a901e210842cd93fa800f03bcb7b80f1026e02f427185a505a64c6423a8269074608644f9825c800b00c40199483068e0d6c00291c121ae11d48e2801d007a46f4003837101dd00f64cf803f008600c418c91b5044a26c4094910b007a21942c48133239900f601980312382001c2ef846b239100760198031000a4704242835b003a46f44cf899306c20d944ce92a313a900760188005006647041a38f05000e5bdc1ac82df070a0e440788a5b0a490016003816b000e03c41ac8423037a00742428005144e4bfa002c34701c6001c1ac82d721be06f486d801d0a4243bc03a8fbb08ea43ac1e982bd007a00fc86a81f7000a0334aad90f30f2e1bcc4364005868e0d640de80e321b6001c17380751f7643540fb90e7003a11d4a7782e106b6001402080d3044e591a071c007003a148423a848506b20b5c1738075037a108ca7782e1057a0d6c071869701624bfc67a835d049a0c640a9839901a5054e01e803f2426218c92991e52126054c92c424d807a00fc8f6921b24d6400c8c89273213e07dc0a9c79710d9038e003801d0a4211d41ac82d705ce01d40de94ef05c20d6c01f95ff02a6052406991ed01c645048c8900b2005034e00385210c06093406985cf09de149200ec00706b20b5c1738075037a00cc8fb900d057e00740a981490166465c06881f71bfe263215fc033000e0d6416b922508460de439d82bf0a2e02c49448cf5264e4a343cb89c886f300cc0038f8505ce0b84252852c86bb00c40198b2d26ce290a1adc34d068e55a41acc0ef000d0d1ea41800733520d1c1b580ee868f0d64003948333520d6c242834700fa5a1434b80f086b7520ccd4835b03760d1cb42435b800e520c1ac99a909121a7454e80ee86b3001c03e8e1920110d4659a8b0b15b21d7c0f1434f958a2cc4c8281f4869350d42488ce4860b0c14ccf8b1084b323bc26d8b6d0516311c12c94371c160be48bd4347869a66a219dc67317110cb69e183e680c716c40318fd686232dec4ef8ad8861f02c402642cd89f658e213ac0cb33510986b42833b021619ba100c0370401078e1a191948373164c10340e795ee2cac4ef8ac4811b02342a88212811b1ddc2db97b7011a28cc07382cc82e316c44ec801482b30d34b42411f840e131c062ca9502cd00462cd971f023e004200cc1150031017e3338665028e019a01bc1670fee013c01b83730f161fec134805f127a1fe40e4830f041e1b5430286ad0c921bdc13a976131ae5ef4109820703ea070c263876f04060ec201bc05f126a1fe40e4830f041e082c06281590ff609a402f893d0ff20724187820f0daa574c3fb838506de0e3c02781f5006e081ca3b81b10d62126c37a864902cd00de187820f03ae1e1c02f87f903921b8cae9835f006e0654027816700be24f4a0e87f903920c3c10786d50c0a1ab43248759142a1bd430c81b1092a0584a2396f70435056610587fb04d2017c49e87f903920c3c10786d50fee17142e3804f040e084c3b8853b0f6e131c0b386ad0c92288437b8299054209d40dc81f4818b07ccc9887f7009d017e02f817103ea1fe40e48159093606c420b849511620c3c10780c5041630340cbc5ab29860972062c7f903921ba42e589670f1603141b998d70b8e560c109804f1cb6059a0acc967061e1fe40ac85b103c6065c130820a82f705e49be817a84c31fe41b787f72ba6098402741e382b2259c45887f903c6081c2d982132696082c3fb804f11860986127999d0385078e2d8933103ea16c4187820f041637dc493415982b207d40b8c967061e1fe40e481970416070c1b7976104c10566d1482070622084c26387f9039205c43dc830f041e1b542d581c3053a078c19681010096065435986f912961fdc027875b2a7a0562196c30f041e) (ReplayFast.packedGroup 6 0x19a42ff817700d60fcc04a8334803b01041b7976102ee53bcc6b801f0fee1fec00e87db035e0d342ff9685012601ac0168201001600e457583fd15c500b60118583005a188c1e18471023a117a049c36f069a17fc3748335004e0d341b785ff066a1cf496e96850082000c0bb98d7003e1fdc3fd801d0fb61b3c45e802d04022b6c55f89df15d1007e1b7834d2cee04541a698af06de17fc04a875103ce0a5c37587f70f82010400f84810906121c1d98003016e009c054818708b217fc39e9685012502a67af828307ea339a00fc34d2f7203bc1a6836f0bfe5ee4c5786eb03ce0dbc136801f033e0e7404a87f70c1e009cbf580b8812b0aac011405385321cf415a989313bd00760d7801d072e0dbcb4287f704de010436a822702ee1f6c0298583024216ac27692dd066e091c05481ed0402002c1e48023083a44941f9864916e5014e020800306de00741cb96850742014c96e8335066e04dc39e81ed0126614a029c2b9008200741cb839d035e03bc1b79685044e5abc1d087fb0216008c0d381bb012a09a40298038812b036c23884bf016900761b7817729de0dbc00e8399044e06bcb428177022a0cdc0f68023012a0fcc0d14095808200740d7836f0732089c0a3950b2d0a1fdc04a800a80d75a14085802302ee0fca00ec36f003a06bc077401d82b205dc00e94ef044e010406887f700161f6c10087572dee09c40d7834d074600e424182f501ba6004c1c8ad0803b05dc02087f7001601ac68e801d012b010406882710ff605dc3ed826904025d843ab85c500721dc40bf8095194a65244ba8979125220740698dd715922d3c1a592dd02460bea069c7db04021d5c5a4889115f902562e287db040209a411f8587012901ae0d7834d00d606fc1d140b5816a130a068c1af0ff600dc13480410d5e1b54113817706de1fdc1a6800b2d0a1d5c15c87ed2ec203ccc6b80390cc203442c391250f9a18dc4bb8975127a23c449489dd04a21a3c0698b4f065e2c0a069d8010c620f240cd95a5037e2bec56483451d0d0346020800b00721dc40018afd16ba2d2417c83f33002080c8ec963f04720f5431b8d0c804f1d1401340cf8d6209aa066c80b038902fe1298200803f0dec00f40b589a20f9203ac4110db61f944c093750ad61cb4394848a80e71cf41724057820208d2020c0b50ff601045978b8900ae072403a97bd15a62c14964896f00e62d44215997a80e707240208b2f00ea2c14bde8ad3259225d44948977126a02d44048b850eae2e2426685bf29921e440394075816a01045978b89163602fc5a885bf29922df458280750ce22bb205fc1c9016a20245c287571712015c2ae84c729ae08b42d38ad316ea181458287b32592599c4b7407380e62df2020c315171202d402b855d039220245c288b70eae1dac0208b41045a1aeca37998b12ee25bc5a88935255e13342a685bf29921e44c7a852d16fa2bb41e483d301da62f4376837104c60744a174041839202d44048b850eae0c545ba85a700822c147228ad2817b16d4a83827b12de26049b287f10fbd02d605a80570aba02f419d976106e602d402b855d017a0cecbb085b109962df43c481c929ca0dbc57680e1165d02f60e4805704d202fc13d89810b0e02d405e87d112de4d940668b89014e4f04482835f16fa0404067818b2722450a067c0b5069a049a066c0cd2b8a2cba066c1c900ae0bcc9e8976106e60dd458d8c0d15d902fe13480b5019a25bc05f8b890392571459783411609033602b81c933022dd205fc33d0392015c2c39365255e241405393c102020c641af8b7d024e2cba05ec9f5039102d602b81c916a209a40668b5104d202f459781c900ae1fdc5c280b5160902f61348b51017a072402b80bf019b2e244fa94c0817b072435d80bd02be2d0205fc1c900ae161c3fb8b8511fe2c1419787cc817b109c0e440b58b0e0d04164408b8eae161c263876f063a14ecad2870d2a52178c2f083eb01f6644a02bc05734522d7a02bc0570df62d7a03ec10f05ed015e5978b890392015ca138b0480eb4e144c1889d02da20245c2405780ae69045af407388ca2dd202bc05716bd01b61a682da80d3040409a40579636164c02b40418bd6072403980410ac1015e47381c916a22c145c4875f0eea63bc17b8b2f02020a741a08c1103c6015c576406183d215c202bc03315a5014608081e2808725d4a83404184ae0d041a18bb4807f0dac156403386e20d5c1418033125d00f65ed82f68067045c0ae403182020bda012c6af04d265243e7858704bd00361cb838f007a1c5c006822907ae0a2c14980330ba60e84b3e811b101600c43fc8291100e0a541e989e9065a09642768024807b00cc006811b0452201c5c9879107a63bba019c39d071e202c38b83a12cfa08a4018800d0ff2046c148828b052a00cc09b96f7007a149c20693232ef20ada01ec5cf04d100ce27689e8804b455c19281ad04b600945ca40318452003408d838f052a0a4c145803100661b7c25a83d305e23b84afb8f391dde170c32e87450666044a019cdc507a60bc42e186df096a03bc77095f71e72554434f403185165f62006c00d051600c4bec840a80630e84006838f0ff2155414582f71fae1724002840a801b1fe40064025868a338a006c71b05220a5400685a5071e0e84012827f0242014412e4025801a))) (q (ReplayFast.packedGroup 6 0x15203ad2cb042501563b28a1d05ed012e100820b0eee007405f80b503ea0d8c9a88981258a070cb1881950b565414025995f041d00760e1820b00ea06c40478099130624a444e80b5009e00d4006820105361d6c17c999d0c6e007c0b382690c7622440f9821300aa038c00e8179026e51f408e8367041d026601a8201270a0694107408f841600dc100808f0132202402780a1270a64ac10785b10ce20052050c1c3130624a411b4099841601d40d8808f038602841008231271a260c4948985283a1f047b181672d06013c47a82ab012a02640ca86212a9662ac0f9409983da0d2c04c95b28143084c100820b011e08c49c6898303861ed43bb811e811f01d4b0781b080eb1bec03a86b104021b4c214820b0eee089411182070822023c134823f0462126c18d80d9019e4e3419588e1127a261c1f798b92c66207406084a0811f081c100807504161ddc3da808f042664a42638983018a070a047c08f27860804105820f06ce1ddcc618985110a023c03a85bf02f625140ca834b03c257ec19c98d305321d143a880e503e5023e03a820104161ddc080810f040e09e4109807d011e083c1b398c3130a24d4404804f326253240f9408f841601d4080810f00fa0d34100820704f2084c21494c50e7a1d142a685a5025d01f6103820104d208c442f943c80eb0804105801f00fa083c1b3808f032a1bec2148201040e08fc1188074811f0804105807d041e0d9c3bb801f08521f041a581e101b602440898207047e08c40b4407d816a013c0e1875b04160be414d836d03ce024c006826502f2007c21487c104021ddc1a693c5298a17fc103823f04620254047841f02ce01f409d9499014207ca03ec0370426131c103801f00f900ce377803280831bbc182400d801a010209dc4b7008104de21e8040826764f4020412d86aa0102094d3350081049e48980408123024402040598dde0162091d7ad008104862b18040823b18f4020411b909e010208bc83300810456411804082272064020410b8dde0572083d129008103f6377824e81f71bbcb2e40f9825a010207bd101008103d6331804081e7087c02040ef8c8e0102074caaf0081038ec2a804081c30a1402040dfabae010206ec63f0081036e30f804081ab605402040d3afba0102068c97d008102e64ae8040816f4f7c02040b5900e0102059c71500810276384804081271b8402040638dbe010202ac6dd008101363628040806b1b0c020402d8ff2010200fc80b0081007638e80408033008c1ed8622801f1fe400e400581520d342ff9685016a001496e9569066e05d4577800f001a010456e8adb157e6024574400f8746659407782d90166083c56e8adb157e0d1401a40058152001400e801f0126010408080b50df60d3404e800f0032077c07b8c6d0366315a00cc1cd18e63214a7a8c58801f071c63b8c5d29ea3222002c34d2d0a17fc01180b5034e02a43fc800d0746202c0028a9d066603bc3a2800f016e0062007ca5509ce5a142ff804c800b0d3405a800d10160e8c3fc96850bfe008c0d386fb01521f043538331000a512c2ad800f09be138428a8632801f0d34006880b07465a142ff81a70046512c2ad87f90df6139c31985192d0a17fc0d380232896156c3198063008e1d2428f984305da09a456e820915ca161c1074005ad0a07840b785ff06621a9c01181010f820014007811d005a0154b8c806301a1015626e83ad26360152016d6850bfe008c3e0802d09aa0f6426e84f101710016b4281e102de17fc0118101024616ac002806301a213542e4406389aa018a068c863033a2e6c1678b96800b160cb4281e10bfe0cc401181a70f8213ac1d683c10b0202e42e48063000a07ba05cc76905ea0404166878d01de14bc2d880b901a232645d38c89314e3242068c20f0ebe109ca8b845b2a4902e610a8c3518525a2495b40b5822a4b741a683370152052c00f85ff2d0a0cd40a1869d0d2a1cf43fc814707421bec3e080b50b92018c04b86cf0e9e218c55f40b5869a17fcb428335012a1d14ab480ef034e02dc27384d481530d342ff96850fee201c0208809016a02e437d8261034e03bc08a92dd066a0a643a280a9012902e637d834d101202e4b4285ff066a1f043b281a70b02048414040b9869a202440380410fee17fc14c87450ea20a9c04a80b901de02a60548551016d02e61a685ff012a0a9c3a88745074620243fb92dd051e0a3405c855301de02da05cc2d5003102d640488070fee0d342ff830d0f461eb4065839d073e03bc05a82990ea2025405b800f01724b7409180dc817302a402040b787b214ca05ac7c106660edc40b40ab8b0e029a054c0a918fe072c61e8c2b173a1b4c63086af0eee165a054c22b07da40cc0548c77042e30a45cd8c5f0da65a241a28be8815302ac05481fd042a084407b938d098e1e944c140a9ad12161c5358887015102ae0e38c4501f231a41a4968907c502a63bb8c388127010404980a9015602d405b85b10acd02de0358c6a8157010404980a9016a16c42b38a0113fe085ca648c6f18521d7c01f88091876116c63980ab2ffd02d62da83531322083c27a809d29922b844048aeb0b120da400540a9803a2bca049c01d15e600740498af30b722b8a049cae515c601fe2db989d04d101ae2da8ae4803f01fc00ec01d003e1fdc1b781af069a) (q (ReplayFast.packedGroup 6 0x1143cc84c907d263ca00cc101130624a44c2893d110a005c00a82010022013c3b5801d006e00d41b294c925964df4aa78269112e05e40c89349255602ec051958f107e0064b1980590361006600a94c904d20f7c1008011009e1dac11282230032059c2a08543117606d44134035802a00749c8820e802f005400e82010db61b5c107939103e500561008011009e1dac00e87b50426005408080170cfa1b6c36b820f03e6559caee81f502ce18dc3ac8035130624a49f382690b26081c2638045038500d601b80150202080400b8075003a1b6c107956703ea1a0c03e808d00c1006600e878f04020044027876b024618dc13b8798802f005c0d880150202084c01b80752826081c263816708220804008804f0ed61f7c4c18985020200743da86050eb21adca008a1505320c7c0fa9567291a083c3f38194802f0054080821304020044027876b006e0894111842902ce1d6403a87df130a260c49e88f11252005cb2a86491cb61ab429f853d0f362ec451e81652f21005e00a8101275e081c1098011009e00dc00f82690b9256941e480f6802b084c008804f006e01a44c28983130222149ba8019006a081c00a96b52cea3d9c34486810d0a104420a827704021ed4008804f0ed607d410384c7125223c400e82bd044a088ca0082a50546204c40a8017107e244442688dd009618743c780810c6e5774ba5820f04aa05e411d824301760292040c79b0f324154288404b83620804008804f03e6012c39b85908097004431b80fd007b00340834035838600741098069003200d43c781f513024b144c1892904020044027876b006e1d6c14e86c7041e57740cc92a50dce18dc267859b007a1e6c3cc82f50a720dc40639359010500d60f9855d006a012a03fc1c300ab0a7403c8326806b00440278201055e059a00cc01d31de084c034801900aa020410081f30dae26049ba8037040e254cb3a8583082200d40d84055930a01fc0478194806b015401a812901be018c2e4847d2dee0902047d7bd003901fe0f9893d0022013c00e80fd0d6628dc10783770dda0b1a00cc213040200dc03f801d06d60074034898126ea084cc77834d040e17fcb429675082200640d8406984020044027876b003a01a40fa808f27821f7c0f986db12b6083a047c201042600dc03fc07f002901a603e8069010202361008011009e1dacc7a820f062a00749e081f331ca097203ec29d038501a61008011009e1dac034890d27a20c9c34180810fbd01a610982010022013c3b5801d2b6e083c376806900fa0d7c04093c103e61e3c0cc92a507b6020a040c213006e0804040801480fb080417e807d040e02062db808081074b9c2868083280501a610082130022013c3b5803700ea1f8c9e087df06be07cc34080692cea081a030c0370202018419093d1131201d403ec2010022558c02740758b6222e400a406182020c5410982010022013c3b5801d006e0d7c12a80612bba066431b820d038605c43ad8069040e131c061895f0f360bd4078879280d300740cc820d006e00f2030c10104260804008804f0ed61ed401b81f30dae01a403084c502e21f7c4c184f700db18ec0b34069802209dc0274061842600dc10088a70e1e081c2678170809706e41344011803a0804025806100220cf405a880906ae09a40e18195053a075403a8213333e26049628069064d00460e1820100c201f40368809062a09541af804b006e0234109808f0746025c2678010811f080405a86d3101209a4555806105060654d1f8166811b0804030807d00da202400e80b50f0a0d7c18a82550292012c01b92cb0b86643cc8886ed021a10cc085869709aa0a2407d407d861a0072036c06d00eb6904025406d80da1d4440482690402007405a86d300ea0184025803704262aac4c092c52c6206542cd801101e2055a03ac01d00da0b7c154873d00960dc4107807504261e142cd81350aa252a421983ad1ddd01d64048269003a018414e804b04021dd42db806909f101b6025873900390186025801d31de07d202ac0350349012e1038201101208c4025805503ea06c4100801d016a1b4c18687850eca01b42a887b10c6e01bc2fb87e52782083c1af81f303320524373866500c243a2037c985283a13342d581c309e6059c1da81fa80db080410987753252131c4c181c3242e059a02ac06d0039012e1008809046209a400e80b5040e0914208831b3342084c02586a103e9012e100893d2c661b4c4ee81b70d62126c47098b9082200743da804b041e0dc44f581f30c0e6664037404b88221ed41b281d700e9007610087b5041600740fa80bf06c602d440486d304d2012c0d886b100fa075c02a82070462104403ac2c32851015601b801d017e2024025820104161ddc05a81f506c64d444c2893d04d206c4b19863700fa5ebc0808055044e0dfc4c092c5038658c40ca83570da6277413780cb074604e444c807480ab015411f407d8402082c3bb801d017e02d40fa836326a2261449e880904d2012c0d896330da627740db849b0d62260496281c32c62260c44e88e10542023c194807d0d12076cb2384430882160c1da907d0a720232047c20104161ddc00e80bf016a07d41b19351130a24f44048269009606c4b1986d313ba06dc31b849b0d62260496281c32c62238401b8101155262e410380558196) (ReplayFast.packedGroup 6 0x9c0028b1315960dacbdc86bd068a4b24572896f0db64abc5558b4900ee16c4c84801d015a2d82002c0090df60064013834d04d200443ed858706a600149e197b90202545c4a880b517650016008875f2982161c0028b1115c61b6c01a40058022161c1a680050db600d456186bd068a240c99b81010ee663440b14035802263b4080951712a2240c3b580b50d7a2b52002cadd06d60012013c34d00221d7c13482bd0eee009c2c3835329824adc08093c32bf600dc01a8ae2806f00442c3875f0eee0d9c2139524806b004455f995d068a1b5c995402780221d7c3ed8acb0d7a0d1496489e712de2b9495780270b6219c4a4e4027869a4f049c6802716b900769e08aeb02c6677200cc26900325ef437d8b1306a600440af801d28d22c3a00cc777003200761a586fb002200243af815f047e29ac04880f302025504a8b835f122e549200cc6fb002200243af82690fb616c41a9949d0ce201ac9c28981103651c40af8b388013002400c86fb15f90066004801d15b61b6c00c833d04d200443ed858706a600d42bb97bd2ad22b0408097e2806b00442c380a71302206ccc08b008013007456d801904d200443ed8af7049604f4004825f0b0e0d4c7bd851b00ae2be2004c011003200743ed813d04d2092c57b8adb006a00242c5815b15f100d60eb86db00221ecc38f87210e4a1f1cc6189851302250c962840f07064f62004c011001202d4583866b1302206ca688b0080130044443800915f622ac581401d80321f6c1348011003a2c0c01a825d03ba6394a82818915f2035c2c58f7b15fa00dca698114806f10e4008403580320cf413480112f724e7457a8101278a1ddc57e858706a6254495b80b511fd007636b801904d2004400e8981103600d412e950515f228c4580403580320cf41348011273a183c08086ab0df62bf42c383531205007636b8019067a09a43ed93c126fe2aac2d8835315f62bf4965801d298a044447d8094803b097406b81dd022a00cc0c4401984d2004400c8b07003a2c0435a875d286a25dc4b78935127a4abc01b8afd006a2bdcca98af506e202d4369999f15f627ac581863900b64f044b184950b620f24234403584d20064583801d006a00de0088269160250d44b792af0eba0064583801d06a653049e08afb160603449c8938d15e900d69e28afc803b2b6c05a8b0100221abc3f08af70db61d74a1a89e717d225dc57a8afb127a5ef45608a370c6e18e446040198022006456d86db003a1ad45804019803200343b580110eae00d43e7801d12ea1b5c4948b03006e22841a68026806f0dc4246402781260db430794c50bfe0274013403580221aec35e8af92a0a2b0200ec76b00221d5cb3685b106a6520c57e40198f2a1f6c003401780222be402e8b36802b00445a3814d15e5004e7228ae8802300740088019007e0052008c01904020044027876b002e004c9a7835f003a005412a854d099a1bb43c899e707a60f641318035004607a46f0403584c660ec0c680af00cd00661008011009e1dac00b8013269e1f7c00a82310f7e070c96588ab084204040f9801903ea095401a80dd032a075402a88b1283a63e40b34035802200dc00340198402005c008804f0ed6004c3ef823100f64d3a009c1c3002607d400e8011009e080400c8195006a26049ba8985283a0054c7798ed153a007c1038231020207ac134943d0362073c0b398f903e500d600e801303ea0a9c4c18929130a24d400a87910022013c01a837712b607ccc3f817905d60bd413b9876806b004c0fa8985127a0054008801d041e5ef40ca8a370c6e553c07e40198026023c0fa401393024b1410083150026006410782550aae070a00cc059002626049628985127a0184134803503860064a394035840200d4030823113024dd4103801304d250f40d88059130624a44c2893d126a007400a8011009e1dac1af806903e603f4c3f817903861d6cc3b879905ea14e4063806e80d3005c00a801d31ca27ac359819480c32604009803500b201841af8207258a260c4948985127a005c00a8011009e00740a581c30eb60a7403483270cf607544f58195271607ca034c1c304020c5400e831700f25414c7281b103e608cc0764061802a08042e584f50022013c1128223038602140b3405980260c544c092c50402018402c825528e6070a02cc06100260c544c092c500fe00741b88985126a08040088059009d01864c2893504020044027801d03ae0754107819506e20166c7280e103e605e4c808166806b004c18a8981258a08040e1829d0d8e083c01a804b032a075402a404b83ba045201ac981258a0804009801d002a070c14e86c7041e004418a8985127a6554134801900aa5414c7281b103e603f46d04019803a0dc400b80150022080433d81d513d6065407e95052c6606c2009c011009e004c31b80152a9e01b40f94013802618140b34013838604044c28935040200640f9896d02f2012c1078059040e040c082831512c6260c4948895002e007400a879109ea0044027876b057a1ed411282230eb60a74022879b099215a417a801306e20bac0a4874b0dda06ec01a81d912861aac2ce82bb03ba097202cd2cb0029012e1008985126a00640f9896312da260c0be8015020213d41008011009e1dac3da822504464b2c10381050206070c01ac9290eb6)))) (q (q (ReplayFast.packedGroup 6 0xac14e875f006a1f444b792e9255e2aac341842107060c9a015c01100121d7c1348019000a012c0158b228097001400880090ebe008c13480350fa225bc9578019127e011e56f86db155622ac59240358032001400880090ebe09a403c8341006a00ae3df801128e225bc957842111562c94ccf8aab01ba1b6c56f4023800a00240088023005601e41a080408057008c00882690b160064002800900560104a138047161e6394570992318162d0c35780b4808f008c0ad802a8083056c11e402b804600442c18005001200ac562823d259251dc4bb896f0b622caca0e92af257a552c1da863700822b7c36d980f016a0d3a020c5b100320014aee8b0d271a03e2015c02304d200442c5801900121d7c14e802b158e507c0f1402b853a0044a13875f28ee4ebc2d88561084e0404162826712ee11140f1835f127a07443418ac3157e4f2c08d40238022006430e801d000a00243ed825f164e509c14e8b130212099c57280470055006600e801100120064025802300572b2c9648e4516b5008e1348011001200ac00c800504ba008c2c5804b053a160c36b875f0082504c08081e3158e02d4a3b8ad50b62109cbd8404b8022008c002801904ba00ac3b986d7003a00243af8ac5164e08f435e9a0f28ed008e002801904ba00ac3b986d7002200243af82690fb61f444bb896f110224d495793c126fe2aac2d880230842012c00d80eb00a24b2c0808059158a01743b9801100c604fc595405d95be074c02e83c90c4e08bca2d8b2a80bb124c804848880b300443af829d2b6e078c55f4051964a3044571404b84d200ac00880090ebe001400c825d0fa225bc95793c1004610843df85b10dae2aac3b986070dda01442ce86ab00962c94564829d0a56078c26289fa809709a40088009000a00ac00c825d0dae1d7c3e8896f255e2aac9e0802300a210843df937f06be16c44bb89350ee600743ed84d30096017423480590f06012408b405d8dda1dcc36b83c907a6189c0bc826304c9014621080110ebe1f444b792af278216c497481d103ca07a40c0810100aa2c943a980110ebe1f444b792af278216c421081e503d20604376937f06be5f5c12480af00a22c3402c8783166242f4595405989a65982028c4d308421e44b2c853734c2046416881250745008e134802b002200243af8005003209743e8896f255e4f042d88977126a50744ba87730dae181c00e87db0f662c9c5658173293a0a74adb86bd03aa50045728943098a103c02581e503d201441ec802280a31b5c3b9804b03ca007400497d7061e0ed495e8b5a80971bb43c8804b0a5a124c2449a612c6e063c2b8404b8dda0f241e9862702f215c200cc02b0ee61b5c303801d000a0044004875f04d21f6c3d9801904be2c9ca13829d2b6e52ec5898ae506be0a0c0ee80470fa225dc4ba896f126a500495784c5278216c4a4e86ed2a721e4413280b102f2063c0c98627079214b4b1b8696808f541411f401980561dcc0028011001209a400c85830b1600d41a0829d2b6e01043df842102660374570404180220d043b986070ebe1abc507852b0b62648201ac15b1645006601580050022002410293c11302206ca8394d1003100ae00e8005002200243af82690fb62d7459687bf284e0a7458c802b0b6e2d3c21092cb259e04042c181e31c422b44575803301b900ae0048005165a0a7400e8b5d00221d7c13482c50056162c59f84cf008e4f940288ad0805700140048011165a0b141c69427163200745ae875f0fb600ac56881dd006a1dd40258b4f00664b2a01ac01114d60452015c01100121d7c0028b2d068209a43e88979103a25d4494829d137a26fc00e8b5d03c604040158a6b016a4b2c5bf8b4f0e1a14ec9f3830105fe1784a7f85e2805700443af829d03c604043ba92cb169d0076002801100121d7c134858706a6530400e825d0fa209ec4c093c1006a00ac5968ad11c8a2dca015c0110ebe09743e88977283a00aca1380372bba682201bc637006e4e44564954b169900de0a88ac2806b00443af825d0fa225dca0e802b1c422afccef86372a962ba2015c011164a6564013c63701cd00761348009000a00443af94c106a6161c00e87cd12de4abc05593c1006e009c59882dd16a62dfc710802a804f010431b82690022161c1a98009000a00dc013800d006a1d7c00e87cd12de4abc055835f278225d449487db32120a1c17a835719ce051c06a8185071a048407a8066808309a400480050022161c1a98037004e018c00680350ebe00743e6896f255e02ac1af93c12982034c020990933be02dc093847906ae3d62020c01116620b745a98b7f1c426394cad4027804e004201bc0350022161c3af801d0f9a25bc95780ab06be4f04a6080371c42509c1ab80b50da606cc023804f33be553caee8040809f02d431b87ab0e1609bc02f83a2808f0e34a828b3e806f00d400885870ebe00743e6896f255e4f04a608b25165a65641ef937d01a218dc36981b3271a1c2c5959321017a2c8c586826f1ed2103c7179575076a011a01ac0110b0e1d7c00e87cd12de4abc9e08975125225dc49e94c1067a0d045928b2d32b20f7c9be863703822cacc9982b3050e2cc407486d303661bdc591826f0615009e3e5800a803b00442c386750cf21ad405e801986822caa002c0190df600241348011069a) (q (ReplayFast.packedGroup 6 0x131c3bc8141129e5adc295829e801f00140018a9f000600145ab826900222c2c5b285871b4a25dc49e800b171a25d444a86d10d5e1d7c06486f5168e125420b801100060014585875f00021a840cb85ab166a2deca61829d08aa0aea005c2690022000c0028b0b0da21abc3af876d3396190429d80c902562dea001c00311ce0002001c0030022000401683730fee002c3ab8269001e00944ba897911e224a440e8fcd2ec216c44cb8afd01162bea00bc3410051000e00e8011000200b41b987f700161d5c13486af001e3f34bb085c50b6200944bb897512f2507449a893d11e224a440e801b0032639400189a915c62c944d58b4903ae0efc2c3827300ae005a001c001003a09a4008802d06e61fdc0058757001e3f342e2802512ea23c44948979103a5d842d88977283a24d449e801b003263941ab80030d5e0af43b7853b0e1a4f9c180863731360f2424184712b4a143c5728b2704be0efc82784fd25b100760088001005a0dcc3fb800b0eae09a4357800f04ba1f3c4bb897512f250744408885126a24f44788929103a3f34bb085c50b62006c00c801d00424f9c31b989b08ce0f240bc95a515ca2b2c0e986d504e207fc4ee9a6e804300041348011005a0dcc3fb800b0eae1abc3e78977127a25d4478892912f22074bb08fcd0b8a16c4a0e89350036006400e8885110226a45648ae313562d2451b81d30daa09c40ff858704e618dcbba803b08cd006e00887570c820e4c6d0801b27ce5cf4b11401d86e65d847e686e90f161ef49529a0b0332120c1ed839d06fa0834175807303d2021a00dc0110eae19049f38b4c803300445a789bd01162d72000c00100321fdc005802c80330004007801904ba09a4008875700362bd457b8ac105421f4c0ea81e312de04049748321181a0d7c56d8ccd04fa2bec1f18afc803700443ab826900320004007801b003a2c34561829d2592078c080976116221dbc0a0827d16250076000801904d2006c007825d00460074bb08020803b00740088361157e1af41e5853b2ec22b8a011c0110eae0004007801904ba15841348001001e0064666802100221d5c4ba892911222b247228b4c804300443ab8022803b00443ab800f003a33340108023958a2c94964949311210086008875711da25844489a1b1591007617c829b00221d5c00e82f905361dc4007801115be2b149648975113a18d40a782ca8037003c12e801106be0dd400d829b05f200844448ac480430be414d80110eae00768a29571115d006e0088b0d1586638456e4019800200b4008801911fe0004134800b003a25d400d853b004200e4494800b2d062394cce402184d20064005801b0a76000400888ff003a25dc49a8af515f62c043248ccd11862b6ca1c8b0280370004008801911fe00744ba89290016006c57a87712caa2c0200ec011001e68a4012401b8032002c00888ff0002003c00d8b0d1062258440d8da50082009200dc0110d5e00041e5803880331fdc000400980221d7c8e98b7a800300440028b0b00360024590829b00020d341a8810125960014590800900222c2c00d8001069a0a6c018835080030014004801b15b200440c18b0b259225dc0008975112a006400e8b210536507c1a8401d80221ecc9e2960f15e62d1c13881308037002437d800516162c840048357003a004459a814500422d1ca82809f15e6006cd0c80b8804300443af800504d21aec2c59471194e25dc57988e1127a0a0cc86821b009a022424d8b7b21f210fc309859b231100760028b210012007458582690df6056c59a801b002900760b0800516160a6c008875f04d24f14a828145168e696ca38400980120d5c002801104d22c84585875f05362d942c38ad92a1e0f8c5ab8009067a001456c801104d22d942c38b0b2a1e25d444a8019000e0e544bb941d16f6552c3b28434803300145908b0b016a2e3468a8b7a801309a4008800516ca161c5858b210536002405a8b8d17660bbc00c8ad9056a2dea00cc269002200145b2858716161d7c00c8b4700c61a3c59a8145086e5414579401984d200440028b6505361d7ca7d8975028224a45ab999d0c6e553c5c1863b16f500261348011000a2d942c38b2116163694003897712de23849748009166a05146068af300320a0ca828b4709366214044821b02c2210a00cc0051616004413485871b4a004e56c8071161500260028b6500122b640028b0b002209a42c38da512de4d940098af3273a531408087452d6e2dec5ab855100a5004e008980f16f500260028b0b002209a45b285870d5e36944bb893d02be2d1c24d800904de0e3c14186f90daa02a2004c00516ca09a40088b0b0b0e36944bb88e10d5e057c5a3849b3172022449e8bf900424c843008b7b00b62e0a002c0110fb600243af8005003a0064011801304be2c9c0b987d11c4225dc572941d31ca577456586372a962d6a009c0230032001400880090ebe09a401a87d112de4abc0158027008e38840098abe804f00240028019004600d401580110ebe1f444ba8037158a009c586829b23a62caa013c011004e577201bc009002209a4a1380050032008c01a802b0ebe1f444b792e9255e25dca0e8421115600dc55586830706015201bcb11006e5772015c019115600640088023001200ac710942700962b8cc728b10809709a400880230012) (ReplayFast.packedGroup 5 0x1b4c357998b036668d42d8897712ea24f44948003312e19244724009803e0002003c14b0c05001659397bd1595000e0a58001800a000c000800d16f5000613480110002001c05a8003000a002c5b2858700122e0c266800f0d4215449c8954f26fa05145048af305c61b541ab804e801b09a40088001000e02d400180051616002c5b285871b4a25e440e896f26ca25d44788977127a00245c186e50d5e1d9418688970ebe274c5ab85c9098e51ac4a796b7168e103c3408155001a1bd44ef8323092a2b641da848f31ca1b2cb7b98ba801b0af431b864d313639ac1e485390a12178401785e2800f0014001800917060004005889716ca0044585875f04d22e340038b57063a51ac31b8b4716f6192401e4007800609a4008800500162d942c38009170600049c8954f07be4df40078357000e027400680b316f64c84077821d01363ce2007c005000600245c1800b04d22d94008954f0c6e004c1348011000a000c0058b650b0e2c2c00097bd0621002e002800300122e0c4558003000a000400598ef1669002e001800516160a7418a800917060004008800b02020d44c728af3077e1ad45bd400b80060bda004c011000600145858269003205140048b8d002a541c4ba892900162d5c29d83f716f5002e0018005161600640a28011002a541c4b792e9166a0a74007800b259604041a8832703a2045200ac003000a2c2c00c8b35053a003c13480110b162d1c9d7810102b60d42005c005000600245c6800f31fa002a004c003000a00640a28b35001e0044585875f000202d4d0f896f25d2002400a92cb020263a40198af2802b000c0028b0b001e00640a2800900222cd414e98d506a1002600880b50ebe687c4bc881d12ee24f449a89750006001459a829d0f662d5cc3380150012056c56c40158eca000c0028b570ef2000405a86d104d20044186875f168e00541818da1093618dc735853901e2178417485013105006600798ef0001003e001800516160004134801116ca161c00780b5171a0064bde8ad934da2dea00cc003000a004400d8b470d76006200dc01b001e04b200cc00f003601341348011000a000c5b28587161602d40a2950712ee507400c84c716ae2e340068b7b0c76527cc1283b502c2135435c933c802b000c000800504d20d7c1b88014803709a4008800500062d94009c58716160514a838013166900660028003001e02d45c6876d04d200445b285870c0e2c2c3d98019166a051402280428033000c0028001001e02d45c68b0b00225ef456c92c912ee5074c7c8b7a801f09a4008800500062d942c3860716161d7c4e989d50d5e36944b79365001e))) (q (ReplayFast.packedGroup 4 0x172c008859329922d944758b8280070004001800b0342001a005c0010006164c004801116b6169c4048afd15960b0406640078012001c2dc9929130a260440d80010006168c00486d300220c1c40480cd07360c22003c00100062d3400480110b4e2bec564800585820012001c0010b4a0004001800590120332001c0110006001400480010b2613fc57c839b1679001600189a51346000400880090d5e16fca648809167e03343208005161e281c07f86712d31001600094c9167e19042df86d300222be40a588bf007e125400b8b22800700042c980090da6004440480cd0006012400285bf29922d7457e8641029622fc01f849504be1912002c009002200044048003009203343ab85930da61abc5a480070016687c4f6802912ee25bc5ae8637127a4abcaee86f915ca09c4c92800480170034004801100921b4c357800f001625da007c009001e0042006c0090022000406686d30d5e64ac4c2800b927a144c37a40078002164c0088809019a1d5c3b580030012012400982bd135e26c436986af092a127424c800b0e0a0a1c003992b2f6226144c0893d103605940069338800f14e400085b1000d004e004801112c2257c40d92af343e4e84007c065001b0d14bd980048017002400085930a25000e0008809019a1dac00887570012) (q (ReplayFast.packedGroup 1 0x2dea003c0010006001c4048b8c800f000c5a380091616004400087b30eae001c2c98b5716ca1dbc2639a3512ea0ac45bd400789ea000c5a389d30002) (ReplayFast.packedGroup 0 0x61fec00040038012000c00080070b4e2b640088b0b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40193 : (runProg 6 (evenMask 217) (s40193,get4 s40193 0) p40193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s40193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u96 Z3303 96) 128),Z6850,(R u1 Z5 1)⟩,⟨Z1101,Z4223,Z7678,Z1101⟩,⟨(R u68 Z1857 68),(R Z5172 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2500 128),(R Z5842 u114 114),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3531,Z7200,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),Z4648,Z7815,(R Z1208 u32 32)⟩,⟨(R u103 Z2018 103),(R Z5298 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2728 53),Z6202,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z599,Z3732,Z7409,Z599⟩,⟨Z1410,(R (R (R (R Z4946 u15 15) u79 79) u90 90) u114 114),Z1410,Z1410⟩,⟨Z2200,Z5430,Z2200,Z2200⟩,⟨Z2891,Z6430,Z2891,Z2891⟩⟩,⟨⟨Z938,Z3882,Z7520,Z938⟩,⟨(R u96 Z1633 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2347,Z5582,Z2347,Z2347⟩,⟨(R u121 Z3027 121),Z6638,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,Z6906,(R u65 Z33 65)⟩,⟨Z1126,(R Z4305 u90 90),Z7708,Z1126⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5192,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2634,Z5865,Z2634,Z2634⟩⟩,⟨⟨(R Z277 u66 66),Z3582,Z7244,(R Z277 u66 66)⟩,⟨(R u57 Z1248 57),Z4696,Z7849,(R u57 Z1248 57)⟩,⟨Z2050,(R Z5326 u90 90),Z2050,Z2050⟩,⟨(R u117 Z2748 117),Z6262,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3762,Z7438,(R u78 (R u74 Z685 74) 78)⟩,⟨Z1469,(R (R Z4965 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2224,Z5481,Z2224,Z2224⟩,⟨(R u57 Z2916 57),Z6493,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z968,(R (R Z4068 u15 15) u79 79),Z7567,Z968⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5069,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u78 Z2384 78),(R Z5696 u114 114),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 Z3084 128),Z6690,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3386,Z6976,(R u4 Z146 4)⟩,⟨Z1154,Z4417,Z7742,Z1154⟩,⟨Z1947,Z5219,Z1947,Z1947⟩,⟨Z2671,Z5990,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z346 4),Z3606,Z7280,(R u4 Z346 4)⟩,⟨Z1344,(R (R (R Z4905 u15 15) u79 79) u90 90),Z1344,Z1344⟩,⟨Z2072,(R Z5362 u90 90),Z2072,Z2072⟩,⟨(R u117 Z2781 117),Z6322,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3803,Z7458,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1507,(R (R Z4998 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2259,Z5501,Z2259,Z2259⟩,⟨(R u121 Z2936 121),Z6541,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4104 u15 15) u79 79),Z7615,(R u68 Z1006 68)⟩,⟨(R u106 Z1740 106),Z5095,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u103 Z2435 103),(R Z5802 u114 114),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6785,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3472,Z7031,(R u68 Z169 68)⟩,⟨Z1175,Z4512,Z7782,Z1175⟩,⟨Z1971,Z5278,Z1971,Z1971⟩,⟨Z2698,Z6061,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z402 1),Z3675,Z7359,(R u1 Z402 1)⟩,⟨Z1381,(R (R Z4925 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u106 Z2174 106),(R (R Z5405 u90 90) u114 114),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2836 117),Z6370,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z864,Z3859,Z7481,Z864⟩,⟨Z1564,(R (R Z5033 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2302,Z5557,Z2302,Z2302⟩,⟨(R u57 Z2955 57),Z6574,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u117 Z1058 117),Z4153,Z7647,(R u117 Z1058 117)⟩,⟨Z1815,Z5136,Z1815,Z1815⟩,⟨(R Z2475 u64 64),Z5822,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3233 u64 64),Z6821,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3309 96) 128),Z6861,(R u1 Z10 1)⟩,⟨Z1108,Z4240,Z7683,Z1108⟩,⟨(R u68 Z1863 68),(R Z5179 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5848,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3545,Z7220,Z228⟩,⟨(R u96 Z1216 96),Z4656,Z7824,(R u96 Z1216 96)⟩,⟨(R u103 Z2024 103),(R Z5302 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2735 53),Z6214,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3738,Z7418,(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1420 u32 32),(R (R (R Z4950 u15 15) u79 79) u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2211,Z5450,Z2211,Z2211⟩,⟨(R u128 Z2896 128),Z6450,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z943,Z3886,Z7527,Z943⟩,⟨(R u96 Z1638 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2356,Z5586,Z2356,Z2356⟩,⟨(R u121 Z3037 121),Z6654,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,Z6915,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,Z4324,Z7721,Z1130⟩,⟨Z1924,(R Z5200 u90 90),Z1924,Z1924⟩,⟨Z2648,Z5871,Z2648,Z2648⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3587,Z7252,(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1276 121),Z4707,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,(R Z5333 u90 90),Z2056,Z2056⟩,⟨(R u117 Z2752 117),Z6276,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z3778,Z7442,(R u78 (R u74 Z690 74) 78)⟩,⟨Z1473,(R (R Z4972 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2234,Z5485,Z2234,Z2234⟩,⟨(R u57 Z2921 57),Z6506,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4085 u15 15) u79 79),Z7578,(R u4 Z976 4)⟩,⟨(R u1 Z1668 1),(R Z5076 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u106 Z2391 106),Z5701,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3095 128),Z6704,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3424,Z6990,(R u4 Z150 4)⟩,⟨Z1158,Z4484,Z7754,Z1158⟩,⟨Z1954,(R Z5229 u114 114),Z1954,Z1954⟩,⟨Z2677,Z6006,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z353 4),Z3633,Z7287,(R u4 Z353 4)⟩,⟨Z1358,(R (R Z4912 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u57 Z2100 57),(R Z5389 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2788 117),Z6332,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z799 78),Z3827,Z7464,(R u78 Z799 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5021 u15 15) u79 79),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2267,Z5507,Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z6548,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4111 u15 15) u79 79),Z7624,(R u68 Z1013 68)⟩,⟨Z1765,Z5103,Z1765,Z1765⟩,⟨(R Z2450 u79 79),Z5808,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3177,Z6790,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z175,Z3489,Z7188,Z175⟩,⟨Z1179,Z4604,Z7787,Z1179⟩,⟨Z1975,Z5284,Z1975,Z1975⟩,⟨(R Z2713 u114 114),Z6078,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z514 u15 15),Z3691,Z7384,(R Z514 u15 15)⟩,⟨Z1388,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1388,Z1388⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z5409 u90 90),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6386,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z885,Z3863,Z7491,Z885⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5037 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2313,Z5562,Z2313,Z2313⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4167 u114 114),Z7654,(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),(R Z5159 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2480 u64 64),(R Z5827 u114 114),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u128 Z3243 128),Z6826,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6870,(R u1 Z14 1)⟩,⟨Z1115,(R Z4265 u90 90),Z7692,Z1115⟩,⟨(R u53 Z1879 53),Z5183,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5855 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3550,Z7227,(R Z253 u14 14)⟩,⟨(R u96 Z1223 96),(R Z4675 u114 114),Z7834,(R u96 Z1223 96)⟩,⟨(R u103 Z2028 103),Z5306,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2739 117),Z6226,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z645,Z3745,Z7426,Z645⟩,⟨(R u96 Z1438 96),(R (R Z4957 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2215,Z5473,Z2215,Z2215⟩,⟨(R u128 Z2900 128),Z6462,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z952,(R (R Z4053 u15 15) u79 79),Z7536,Z952⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5057 u90 90),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2374 u14 14) u42 42),Z5686,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u121 Z3041 121),Z6662,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3373,Z6940,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4367,Z7730,Z1135⟩,⟨Z1933,(R Z5205 u90 90),Z1933,Z1933⟩,⟨Z2661,Z5962,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z323 103),Z3594,Z7262,(R u103 Z323 103)⟩,⟨Z1290,Z4724,Z1290,Z1290⟩,⟨(R u103 Z2060 103),(R Z5339 u90 90),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2756 53),Z6294,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z3786,Z7448,(R u78 (R u74 Z696 74) 78)⟩,⟨Z1490,(R (R Z4976 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2238,Z5490,Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z6518,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4091 u15 15) u79 79),Z7588,(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),(R (R Z5082 u90 90) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z5706,Z2401,Z2401⟩,⟨Z3102,Z6750,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,Z6998,(R u4 Z154 4)⟩,⟨Z1163,(R Z4492 u114 114),Z7759,Z1163⟩,⟨Z1962,Z5234,Z1962,Z1962⟩,⟨Z2681,Z6020,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3641,Z7301,(R u68 Z367 68)⟩,⟨Z1369,(R (R Z4916 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5395 u90 90),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2807 53),Z6340,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z823 1),Z3832,Z7471,(R u1 Z823 1)⟩,⟨(R u78 Z1534 78),(R (R Z5025 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2271 106),(R Z5526 u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2944 121),Z6553,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z1023,(R (R Z4116 u15 15) u79 79),Z7630,Z1023⟩,⟨(R Z1790 u39 39),Z5112,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2458,Z5812,Z2458,Z2458⟩,⟨(R Z3181 u64 64),Z6799,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3496,Z7192,(R u1 Z182 1)⟩,⟨Z1186,Z4616,Z7792,Z1186⟩,⟨(R u103 Z2008 103),Z5288,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2717,Z6094,Z2717,Z2717⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z3719,Z7392,(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1392,(R (R Z4935 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5414 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2866,Z6402,Z2866,Z2866⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z3874,Z7507,(R (R Z913 u66 66) u114 114)⟩,⟨(R u96 Z1584 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2320,(R Z5566 u114 114),Z2320,Z2320⟩,⟨(R u57 Z3003 57),Z6602,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z1076,Z4180,Z7661,Z1076⟩,⟨(R u4 Z1834 4),Z5163,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 Z2488 128),Z5833,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 Z3247 128),Z6835,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6875,(R u65 Z24 65)⟩,⟨Z1122,(R Z4287 u90 90),Z7701,Z1122⟩,⟨(R u117 Z1903 117),Z5188,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,(R Z5860 u114 114),Z2582,Z2582⟩⟩,⟨⟨Z264,Z3570,Z7235,Z264⟩,⟨Z1235,(R Z4684 u114 114),Z7840,Z1235⟩,⟨Z2042,Z5311,Z2042,Z2042⟩,⟨(R u117 Z2743 117),Z6250,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3756,Z7431,(R u78 Z681 78)⟩,⟨Z1450,(R (R Z4961 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2220,Z5477,Z2220,Z2220⟩,⟨Z2904,Z6478,Z2904,Z2904⟩⟩,⟨⟨Z961,(R (R (R Z4060 u15 15) u79 79) u90 90),Z7555,Z961⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5064,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u106 Z2380 106),Z5692,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3073 u64 64),Z6676,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3380,Z6953,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1150,Z4395,Z7736,Z1150⟩,⟨Z1942,Z5213,Z1942,Z1942⟩,⟨Z2667,Z5978,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z339 4),Z3601,Z7270,(R u4 Z339 4)⟩,⟨(R Z1312 u10 10),Z4729,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u103 Z2065 103),(R Z5358 u90 90),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2760 53),Z6309,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z758,Z3793,Z7453,Z758⟩,⟨Z1498,(R (R Z4994 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2242,(R Z5496 u114 114),Z2242,Z2242⟩,⟨(R u121 Z2932 121),Z6534,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4096 u15 15) u79 79),Z7599,(R u4 Z990 4)⟩,⟨Z1735,(R Z5086 u90 90),Z1735,Z1735⟩,⟨Z2413,Z5793,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6762,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,Z7023,(R u4 Z158 4)⟩,⟨Z1167,Z4504,Z7766,Z1167⟩,⟨Z1967,Z5255,Z1967,Z1967⟩,⟨Z2690,Z6046,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z378 68),Z3647,Z7335,(R u68 Z378 68)⟩,⟨Z1376,(R (R Z4920 u15 15) u79 79),Z1376,Z1376⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5401 u90 90),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u53 Z2819 53),Z6358,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z849 65),Z3840,Z7476,(R u65 Z849 65)⟩,⟨(R u96 Z1541 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2282 106),Z5531,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2948 57),Z6560,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4125 u90 90),Z7638,(R u53 Z1041 53)⟩,⟨(R u103 Z1802 103),Z5131,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2465,Z5816,Z2465,Z2465⟩,⟨Z3209,Z6804,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3503,Z7196,(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),Z4632,Z7805,(R Z1203 u32 32)⟩,⟨(R u103 Z2012 103),(R Z5292 u114 114),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2724 53),Z6186,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3726,Z7402,(R u4 Z555 4)⟩,⟨Z1398,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1398,Z1398⟩,⟨Z2193,Z5419,Z2193,Z2193⟩,⟨(R Z2883 u64 64),Z6414,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z917,Z3878,Z7512,Z917⟩,⟨Z1592,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1592,Z1592⟩,⟨Z2342,(R Z5573 u114 114),Z2342,Z2342⟩,⟨(R u57 Z3013 57),Z6618,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z1090,Z4188,Z7673,Z1090⟩,⟨(R u68 Z1848 68),Z5167,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2496 128),Z5837,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6843,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u96 Z3305 96) 128),Z6853,(R u1 Z7 1)⟩,⟨Z1103,Z4224,Z7679,Z1103⟩,⟨(R u68 Z1859 68),Z5174,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2502,Z5843,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z218 65),Z3534,Z7205,(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R Z4651 u114 114),Z7818,(R u96 Z1210 96)⟩,⟨(R u103 Z2021 103),(R Z5299 u114 114),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2729 53),Z6206,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z618,Z3733,Z7412,Z618⟩,⟨(R Z1415 u32 32),(R (R (R Z4947 u15 15) u79 79) u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2204,Z5447,Z2204,Z2204⟩,⟨(R u128 Z2893 128),Z6434,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z940,Z3883,Z7522,Z940⟩,⟨(R u96 Z1634 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2348,Z5583,Z2348,Z2348⟩,⟨(R u121 Z3028 121),Z6642,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3351,Z6910,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1127,(R Z4307 u90 90),Z7710,Z1127⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5193 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2635,Z5866,Z2635,Z2635⟩⟩,⟨⟨Z281,Z3583,Z7245,Z281⟩,⟨(R u57 Z1253 57),Z4697,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2052 u39 39),(R Z5328 u90 90),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2749 117),Z6270,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3763,Z7439,(R u78 Z687 78)⟩,⟨Z1470,(R (R Z4967 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2228,(R Z5482 u114 114),Z2228,Z2228⟩,⟨(R u57 Z2917 57),Z6494,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z969,(R (R Z4073 u15 15) u79 79),Z7568,Z969⟩,⟨(R u96 Z1653 96),Z5070,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u106 Z2385 106),(R Z5697 u114 114),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u128 Z3085 128),Z6692,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3388,Z6978,(R u4 Z147 4)⟩,⟨Z1155,Z4419,Z7745,Z1155⟩,⟨Z1948,Z5220,Z1948,Z1948⟩,⟨Z2672,Z5994,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z347 4),Z3613,Z7281,(R u4 Z347 4)⟩,⟨Z1346,(R (R Z4906 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2082,(R Z5382 u90 90),Z2082,Z2082⟩,⟨(R u117 Z2782 117),Z6326,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3806,Z7459,(R (R Z783 u15 15) u32 32)⟩,⟨Z1509,(R (R Z4999 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2261,Z5502,Z2261,Z2261⟩,⟨(R u121 Z2937 121),Z6542,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4105 u15 15) u79 79),Z7619,(R u68 Z1008 68)⟩,⟨(R u106 Z1743 106),Z5099,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u103 Z2438 103),(R Z5804 u114 114),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3473,Z7032,(R u68 Z170 68)⟩,⟨Z1176,Z4592,Z7783,Z1176⟩,⟨Z1972,Z5280,Z1972,Z1972⟩,⟨Z2699,Z6062,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z404 1),Z3677,Z7364,(R u1 Z404 1)⟩,⟨Z1384,(R (R Z4928 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u106 (R u74 Z2175 74) 106),(R (R Z5406 u90 90) u114 114),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2843 117),Z6374,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z875,Z3860,Z7483,Z875⟩,⟨Z1566,(R (R Z5034 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2304,Z5558,Z2304,Z2304⟩,⟨(R u121 Z2973 121),Z6578,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u117 Z1059 117),Z4163,Z7648,(R u117 Z1059 117)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨(R Z2477 u64 64),(R Z5823 u114 114),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3234 u64 64),Z6823,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u96 Z3310 96) 128),Z6865,(R u1 Z11 1)⟩,⟨Z1110,Z4244,Z7685,Z1110⟩,⟨(R u68 Z1864 68),(R Z5180 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5849,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3546,Z7221,(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),Z4659,Z7827,(R u96 Z1217 96)⟩,⟨(R u103 Z2025 103),Z5303,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2736 53),Z6218,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3739,Z7420,(R u78 Z633 78)⟩,⟨(R u96 Z1425 96),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2212,Z5451,Z2212,Z2212⟩,⟨Z2897,Z6453,Z2897,Z2897⟩⟩,⟨⟨Z944,Z3938,Z7528,Z944⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5054 u15 15) u79 79),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2362,(R Z5681 u114 114),Z2362,Z2362⟩,⟨(R u121 Z3038 121),Z6656,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z6934,Z88⟩,⟨Z1131,Z4340,Z7723,Z1131⟩,⟨Z1925,(R Z5201 u90 90),Z1925,Z1925⟩,⟨Z2649,Z5872,Z2649,Z2649⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3589,Z7254,(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z4708,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2057 103),(R (R Z5334 u90 90) u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2753,Z6278,Z2753,Z2753⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z3780,Z7444,(R u78 (R u74 Z691 74) 78)⟩,⟨Z1484,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1484,Z1484⟩,⟨Z2235,Z5487,Z2235,Z2235⟩,⟨(R u57 Z2922 57),Z6510,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4087 u15 15) u79 79),Z7582,(R u4 Z978 4)⟩,⟨(R u1 Z1672 1),(R Z5079 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5703,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u128 Z3096 128),Z6716,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3425,Z6992,(R u4 Z151 4)⟩,⟨Z1160,Z4487,Z7755,Z1160⟩,⟨Z1957,Z5231,Z1957,Z1957⟩,⟨Z2678,Z6010,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z361 68),Z3635,Z7288,(R u68 Z361 68)⟩,⟨Z1363,(R (R Z4913 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u57 Z2102 57),(R Z5390 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2789 117),Z6334,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3828,Z7465,(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1528 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2268 u42 42),Z5508,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2941 121),Z6549,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4112 u15 15) u79 79),Z7625,(R u68 Z1015 68)⟩,⟨(R Z1787 u39 39),Z5107,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨Z3178,Z6791,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3491,Z7189,(R u1 Z176 1)⟩,⟨Z1180,Z4607,Z7788,Z1180⟩,⟨Z1976,Z5285,Z1976,Z1976⟩,⟨(R Z2714 u114 114),Z6082,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z515 u15 15),Z3692,Z7385,(R Z515 u15 15)⟩,⟨Z1389,(R (R Z4932 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u106 Z2179 106),(R Z5411 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2847 117),Z6390,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z887,Z3866,Z7499,Z887⟩,⟨(R u96 Z1580 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2316,Z5563,Z2316,Z2316⟩,⟨(R u57 Z3000 57),Z6588,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u117 Z1067 117),Z4171,Z7656,(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5160,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 Z2483 128),Z5829,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 Z3244 128),Z6827,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z6871,(R u1 Z15 1)⟩,⟨Z1117,(R Z4268 u90 90),Z7694,Z1117⟩,⟨(R u53 Z1888 53),Z5184,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2576,(R Z5856 u114 114),Z2576,Z2576⟩⟩,⟨⟨(R Z254 u14 14),Z3563,Z7228,(R Z254 u14 14)⟩,⟨(R u96 Z1226 96),(R Z4676 u114 114),Z7835,(R u96 Z1226 96)⟩,⟨(R u103 Z2029 103),Z5308,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2740 117),Z6234,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z3746,Z7428,(R (R Z651 u73 73) u79 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z4958 u15 15) u79 79),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2216,Z5474,Z2216,Z2216⟩,⟨Z2901,Z6466,Z2901,Z2901⟩⟩,⟨⟨Z954,(R (R Z4055 u15 15) u79 79),Z7537,Z954⟩,⟨(R u96 Z1643 96),Z5058,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u106 Z2375 106),(R Z5687 u114 114),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3050,Z6664,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3375,Z6942,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z4368,Z7733,Z1137⟩,⟨Z1935,(R Z5206 u90 90),Z1935,Z1935⟩,⟨Z2662,Z5966,Z2662,Z2662⟩⟩,⟨⟨(R Z328 u79 79),Z3595,Z7263,(R Z328 u79 79)⟩,⟨Z1299,Z4725,Z1299,Z1299⟩,⟨(R u103 Z2061 103),(R Z5355 u90 90),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2757 53),Z6298,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z3787,Z7449,(R u78 (R u74 Z697 74) 78)⟩,⟨Z1495,(R (R Z4977 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2239,Z5492,Z2239,Z2239⟩,⟨(R u57 Z2929 57),Z6524,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4092 u15 15) u79 79),Z7592,(R u4 Z986 4)⟩,⟨Z1706,(R Z5083 u90 90),Z1706,Z1706⟩,⟨Z2402,Z5707,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6752,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3441,Z7003,(R u4 Z155 4)⟩,⟨Z1164,Z4496,Z7760,Z1164⟩,⟨Z1963,Z5250,Z1963,Z1963⟩,⟨Z2683,Z6022,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3642,Z7304,(R u68 Z371 68)⟩,⟨Z1370,(R (R Z4917 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u121 Z2121 121),(R Z5396 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),Z6342,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z840 65),Z3833,Z7472,(R u65 Z840 65)⟩,⟨Z1535,(R (R Z5026 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2276,Z5528,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6554,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4117 u15 15) u79 79),Z7633,(R u53 Z1027 53)⟩,⟨(R u103 Z1796 103),Z5113,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2459,Z5813,Z2459,Z2459⟩,⟨(R Z3182 u64 64),Z6800,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3498,Z7193,(R u1 Z186 1)⟩,⟨Z1189,Z4620,Z7794,Z1189⟩,⟨(R u103 Z2009 103),Z5289,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2718 u114 114),Z6174,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z3721,Z7395,(R (R Z544 u76 76) u79 79)⟩,⟨Z1393,(R (R Z4936 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u106 Z2183 106),(R Z5415 u90 90),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2878,Z6406,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z3875,Z7508,(R (R (R Z914 u66 66) u90 90) u114 114)⟩,⟨(R u96 Z1586 96),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2321,Z5568,Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z6606,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z1079,Z4181,Z7663,Z1079⟩,⟨(R u4 Z1836 4),Z5164,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2490 128),Z5834,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3263,Z6837,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,Z6876,(R u65 Z26 65)⟩,⟨Z1123,(R Z4288 u90 90),Z7702,Z1123⟩,⟨(R u117 Z1905 117),Z5189,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,(R Z5861 u114 114),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z268 78),Z3574,Z7236,(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),(R Z4688 u114 114),Z7843,(R u57 Z1239 57)⟩,⟨Z2044,Z5312,Z2044,Z2044⟩,⟨(R u117 Z2744 117),Z6253,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3758,Z7432,(R u78 Z682 78)⟩,⟨Z1452,(R (R Z4962 u15 15) u79 79),Z1452,Z1452⟩,⟨Z2221,Z5478,Z2221,Z2221⟩,⟨(R u128 Z2905 128),Z6482,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z964,(R (R Z4061 u15 15) u79 79),Z7558,Z964⟩,⟨(R u96 Z1649 96),Z5065,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5693 u114 114),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3074 u64 64),Z6678,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3382,Z6961,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,Z4396,Z7737,Z1151⟩,⟨Z1944,Z5214,Z1944,Z1944⟩,⟨Z2668,Z5982,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z340 4),Z3602,Z7272,(R u4 Z340 4)⟩,⟨(R Z1313 u10 10),Z4731,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u103 Z2066 103),(R Z5359 u90 90),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2761 53),Z6310,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3799,Z7455,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1499,(R (R Z4995 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2248,(R Z5497 u114 114),Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z6536,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7601,(R u68 Z999 68)⟩,⟨(R Z1736 u42 42),(R Z5087 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5794,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6776,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3469,Z7024,(R u68 Z160 68)⟩,⟨Z1169,Z4505,Z7770,Z1169⟩,⟨Z1968,Z5256,Z1968,Z1968⟩,⟨Z2691,Z6050,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z379 68),Z3649,Z7340,(R u68 Z379 68)⟩,⟨Z1377,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1377,Z1377⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5402 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u53 Z2821 53),Z6361,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z851 65),Z3841,Z7477,(R u65 Z851 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2293 u76 76),Z5551,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u57 Z2950 57),Z6561,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4127 u90 90),Z7641,(R u53 Z1043 53)⟩,⟨(R u103 Z1803 103),(R Z5132 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2467,(R Z5817 u114 114),Z2467,Z2467⟩,⟨Z3211,Z6814,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3505,Z7197,(R u65 Z208 65)⟩,⟨(R Z1204 u32 32),Z4636,Z7806,(R Z1204 u32 32)⟩,⟨(R u103 Z2013 103),Z5294,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2725 53),Z6190,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3727,Z7405,(R u4 Z563 4)⟩,⟨Z1403,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1403,Z1403⟩,⟨Z2194,Z5424,Z2194,Z2194⟩,⟨(R Z2884 u64 64),Z6418,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z928,Z3879,Z7513,Z928⟩,⟨Z1594,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1594,Z1594⟩,⟨Z2344,(R Z5574 u114 114),Z2344,Z2344⟩,⟨(R u57 Z3014 57),Z6622,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z1093,(R Z4189 u90 90),Z7674,Z1093⟩,⟨(R u68 Z1851 68),Z5169,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 Z2497 128),(R Z5838 u114 114),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6844,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u96 Z3306 96) 128),Z6856,(R u1 Z8 1)⟩,⟨Z1104,Z4227,Z7680,Z1104⟩,⟨(R u68 Z1860 68),Z5176,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5845,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3540,Z7211,(R u65 Z219 65)⟩,⟨Z1212,(R Z4652 u114 114),Z7819,Z1212⟩,⟨(R u103 Z2022 103),(R Z5300 u114 114),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2731 53),Z6210,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z619,Z3735,Z7414,Z619⟩,⟨Z1418,(R (R (R Z4948 u15 15) u79 79) u90 90),Z1418,Z1418⟩,⟨Z2207,(R Z5448 u114 114),Z2207,Z2207⟩,⟨(R u128 Z2894 128),Z6440,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z941,Z3884,Z7525,Z941⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5051 u15 15) u79 79),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2350,Z5584,Z2350,Z2350⟩,⟨(R u121 Z3029 121),Z6644,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3352,Z6911,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R Z4308 u90 90),Z7715,Z1128⟩,⟨(R u117 Z1914 117),(R Z5194 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2637,Z5867,Z2637,Z2637⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3585,Z7246,(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1254 57),Z4704,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2053 u39 39),(R Z5331 u90 90),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2750 117),Z6272,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3775,Z7440,(R u78 Z688 78)⟩,⟨Z1471,(R (R Z4970 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2230,Z5483,Z2230,Z2230⟩,⟨(R u57 Z2918 57),Z6498,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z970,(R (R Z4075 u15 15) u79 79),Z7574,Z970⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5698,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u128 Z3089 128),Z6694,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3390,Z6979,(R u4 Z148 4)⟩,⟨Z1156,Z4420,Z7746,Z1156⟩,⟨Z1950,Z5221,Z1950,Z1950⟩,⟨Z2673,Z5998,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z351 4),Z3620,Z7284,(R u4 Z351 4)⟩,⟨Z1347,(R (R Z4907 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2083,(R Z5383 u90 90),Z2083,Z2083⟩,⟨(R u117 Z2783 117),Z6328,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3823,Z7461,(R (R Z784 u14 14) u32 32)⟩,⟨Z1518,(R (R Z5000 u15 15) u79 79),Z1518,Z1518⟩,⟨(R Z2264 u42 42),Z5505,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2938 121),Z6545,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4107 u15 15) u79 79),Z7620,(R u68 Z1010 68)⟩,⟨(R u106 Z1749 106),Z5100,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2441 103),(R Z5806 u114 114),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3175,Z6788,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3475,Z7034,(R u68 Z173 68)⟩,⟨Z1177,Z4596,Z7784,Z1177⟩,⟨Z1973,Z5282,Z1973,Z1973⟩,⟨Z2700,Z6070,Z2700,Z2700⟩⟩,⟨⟨Z493,Z3689,Z7366,Z493⟩,⟨Z1386,(R (R Z4929 u15 15) u79 79),Z1386,Z1386⟩,⟨(R u106 Z2176 106),(R (R Z5407 u90 90) u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6378,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z879,Z3861,Z7484,Z879⟩,⟨Z1568,(R (R Z5035 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2306,Z5559,Z2306,Z2306⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6580,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u117 Z1062 117),Z4164,Z7649,(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5157,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2478 u64 64),(R Z5824 u114 114),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3235 u64 64),Z6824,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3311 128),Z6866,(R u1 Z12 1)⟩,⟨Z1113,Z4248,Z7688,Z1113⟩,⟨Z1865,(R Z5181 u114 114),Z1865,Z1865⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3547,Z7223,(R Z250 u14 14)⟩,⟨(R u96 Z1219 96),Z4668,Z7830,(R u96 Z1219 96)⟩,⟨(R u103 Z2026 103),Z5304,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2737 117),Z6222,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3741,Z7421,(R u78 Z634 78)⟩,⟨(R u96 Z1427 96),(R (R Z4952 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2213,Z5452,Z2213,Z2213⟩,⟨Z2898,Z6454,Z2898,Z2898⟩⟩,⟨⟨Z945,(R (R Z4051 u15 15) u79 79),Z7529,Z945⟩,⟨(R u96 Z1640 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5683,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 Z3039 121),Z6658,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3359,Z6935,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,Z4364,Z7727,Z1132⟩,⟨Z1928,(R (R Z5202 u90 90) u114 114),Z1928,Z1928⟩,⟨Z2658,Z5914,Z2658,Z2658⟩⟩,⟨⟨(R u103 Z311 103),Z3591,Z7259,(R u103 Z311 103)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4716,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u103 Z2058 103),(R Z5336 u90 90),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2754 53),Z6284,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3782,Z7446,(R u78 Z694 78)⟩,⟨Z1485,(R (R Z4974 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2236,(R Z5488 u114 114),Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z6512,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4088 u15 15) u79 79),Z7584,(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),(R Z5080 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5704,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u128 Z3097 128),Z6719,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,Z6995,(R u4 Z152 4)⟩,⟨Z1161,Z4488,Z7756,Z1161⟩,⟨Z1959,Z5232,Z1959,Z1959⟩,⟨Z2679,Z6014,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z365 68),Z3637,Z7290,(R u68 Z365 68)⟩,⟨Z1364,(R (R Z4914 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5391 u90 90) u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2805 u114 114),Z6336,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z811,Z3829,Z7466,Z811⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u106 Z2269 106),Z5524,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2942 121),Z6550,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4113 u15 15) u79 79),Z7627,(R u68 Z1016 68)⟩,⟨(R Z1788 u39 39),Z5108,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2455,Z5810,Z2455,Z2455⟩,⟨(R Z3179 u64 64),Z6796,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3493,Z7190,(R u1 Z180 1)⟩,⟨Z1181,Z4608,Z7789,Z1181⟩,⟨(R u103 Z2004 103),(R Z5286 u114 114),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2715 u114 114),Z6086,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z517,Z3696,Z7386,Z517⟩,⟨Z1390,(R (R Z4933 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5412 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6392,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z888,Z3868,Z7501,Z888⟩,⟨(R u96 Z1581 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2318,Z5564,Z2318,Z2318⟩,⟨(R u57 Z3001 57),Z6592,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u117 Z1069 117),Z4175,Z7657,(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5161,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2486 128),Z5830,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3245 128),Z6831,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,Z6872,(R u1 Z16 1)⟩,⟨Z1118,(R Z4277 u90 90),Z7695,Z1118⟩,⟨(R u53 Z1891 53),Z5185,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2579,(R Z5858 u114 114),Z2579,Z2579⟩⟩,⟨⟨(R u78 Z262 78),Z3566,Z7230,(R u78 Z262 78)⟩,⟨(R u96 Z1228 96),(R Z4679 u114 114),Z7837,(R u96 Z1228 96)⟩,⟨Z2030,Z5309,Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6238,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z3749,Z7429,(R u78 (R u74 Z679 74) 78)⟩,⟨Z1447,(R (R Z4959 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2217,(R Z5475 u114 114),Z2217,Z2217⟩,⟨(R u128 Z2902 128),Z6470,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z956,(R (R Z4056 u15 15) u79 79),Z7544,Z956⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5059,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u78 Z2378 78),Z5688,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3052,Z6666,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3376,Z6943,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1139,Z4376,Z7734,Z1139⟩,⟨Z1937,(R Z5207 u90 90),Z1937,Z1937⟩,⟨Z2665,Z5970,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3596,Z7268,Z334⟩,⟨Z1310,Z4727,Z1310,Z1310⟩,⟨(R u103 Z2062 103),(R Z5356 u90 90),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2758 53),Z6302,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3789,Z7450,(R u78 Z698 78)⟩,⟨Z1496,(R (R Z4978 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2240,Z5493,Z2240,Z2240⟩,⟨(R u121 Z2930 121),Z6526,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4093 u15 15) u79 79),Z7594,(R u4 Z987 4)⟩,⟨Z1712,(R Z5084 u90 90),Z1712,Z1712⟩,⟨Z2404,(R Z5790 u114 114),Z2404,Z2404⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6753,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3443,Z7005,(R u4 Z156 4)⟩,⟨Z1165,Z4499,Z7763,Z1165⟩,⟨Z1965,Z5251,Z1965,Z1965⟩,⟨Z2684,Z6034,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z372 68),Z3644,Z7317,(R u68 Z372 68)⟩,⟨Z1373,(R (R Z4918 u15 15) u79 79),Z1373,Z1373⟩,⟨(R u121 Z2123 121),(R (R Z5397 u90 90) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),Z6350,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z843 65),Z3835,Z7474,(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),(R (R Z5027 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2279 106),Z5529,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2946,Z6557,Z2946,Z2946⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4119 u15 15) u79 79),Z7635,(R u53 Z1032 53)⟩,⟨(R u103 Z1797 103),Z5114,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2461,Z5814,Z2461,Z2461⟩,⟨Z3183,Z6801,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3500,Z7194,(R u65 Z202 65)⟩,⟨Z1192,Z4624,Z7799,Z1192⟩,⟨(R u103 Z2010 103),Z5290,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2721 53),Z6178,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3722,Z7399,(R u4 Z551 4)⟩,⟨Z1394,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1394,Z1394⟩,⟨Z2189,(R Z5416 u90 90),Z2189,Z2189⟩,⟨(R Z2880 u64 64),Z6409,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z3876,Z7509,(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨(R u96 Z1588 96),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2334,Z5570,Z2334,Z2334⟩,⟨(R u57 Z3011 57),Z6610,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z1087,Z4183,Z7665,Z1087⟩,⟨(R u4 Z1837 4),Z5165,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2492 128),Z5835,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6839,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,Z6878,(R u65 Z29 65)⟩,⟨Z1124,(R (R Z4291 u90 90) u114 114),Z7703,Z1124⟩,⟨(R u117 Z1907 117),Z5190,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,(R Z5862 u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z269 78),Z3575,Z7238,(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R Z4689 u114 114),Z7844,(R u57 Z1242 57)⟩,⟨Z2046,(R Z5320 u90 90),Z2046,Z2046⟩,⟨(R u117 Z2745 117),Z6254,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3759,Z7435,(R u78 (R u74 Z683 74) 78)⟩,⟨Z1455,(R (R Z4963 u15 15) u79 79),Z1455,Z1455⟩,⟨Z2222,Z5479,Z2222,Z2222⟩,⟨Z2908,Z6484,Z2908,Z2908⟩⟩,⟨⟨Z966,(R (R Z4063 u15 15) u79 79),Z7561,Z966⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5066,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2382,(R Z5694 u114 114),Z2382,Z2382⟩,⟨(R Z3075 u64 64),Z6680,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3384,Z6967,(R u4 Z144 4)⟩,⟨Z1152,Z4407,Z7738,Z1152⟩,⟨Z1945,Z5215,Z1945,Z1945⟩,⟨Z2669,Z5986,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z341 4),Z3603,Z7275,(R u4 Z341 4)⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨Z2067,(R Z5360 u90 90),Z2067,Z2067⟩,⟨(R u53 Z2762 53),Z6314,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3800,Z7456,(R (R Z780 u14 14) u15 15)⟩,⟨Z1500,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1500,Z1500⟩,⟨Z2250,(R Z5498 u114 114),Z2250,Z2250⟩,⟨(R u121 Z2934 121),Z6537,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4101 u15 15) u79 79),Z7602,(R u68 Z1002 68)⟩,⟨(R Z1737 u42 42),Z5088,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u103 Z2429 103),(R Z5796 u114 114),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6779,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3470,Z7028,(R u68 Z162 68)⟩,⟨Z1172,Z4507,Z7773,Z1172⟩,⟨Z1969,Z5257,Z1969,Z1969⟩,⟨Z2692,Z6054,Z2692,Z2692⟩⟩,⟨⟨Z384,Z3651,Z7347,Z384⟩,⟨Z1378,(R (R Z4922 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z5403 u90 90) u114 114),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2833 117),Z6362,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z854 65),Z3854,Z7479,(R u65 Z854 65)⟩,⟨(R u78 Z1546 78),(R (R Z5031 u15 15) u79 79),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2295,Z5552,Z2295,Z2295⟩,⟨(R u57 Z2951 57),Z6562,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4128 u90 90),Z7643,(R u117 Z1053 117)⟩,⟨Z1805,Z5134,Z1805,Z1805⟩,⟨Z2469,Z5819,Z2469,Z2469⟩,⟨Z3229,Z6816,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3506,Z7198,(R u65 Z212 65)⟩,⟨Z1205,Z4640,Z7809,Z1205⟩,⟨(R u103 Z2014 103),Z5296,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2726 53),Z6193,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3729,Z7407,(R u4 Z564 4)⟩,⟨Z1404,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1404,Z1404⟩,⟨Z2196,Z5428,Z2196,Z2196⟩,⟨(R Z2885 u64 64),Z6422,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z930,Z3880,Z7516,Z930⟩,⟨Z1597,(R (R Z5047 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2345,(R Z5575 u114 114),Z2345,Z2345⟩,⟨(R u57 Z3015 57),Z6630,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z1098,Z4220,Z7675,Z1098⟩,⟨(R u68 Z1853 68),Z5170,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,(R Z5839 u114 114),Z2498,Z2498⟩,⟨(R u128 Z3301 128),Z6845,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u96 Z3308 96) 128),Z6860,(R u1 Z9 1)⟩,⟨Z1105,Z4239,Z7682,Z1105⟩,⟨(R u68 Z1862 68),Z5177,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5846,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3543,Z7212,Z225⟩,⟨(R u96 Z1213 96),Z4655,Z7821,(R u96 Z1213 96)⟩,⟨(R u103 Z2023 103),(R Z5301 u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2732 53),Z6212,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3737,Z7417,(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1419 u32 32),(R (R (R Z4949 u15 15) u79 79) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2210,Z5449,Z2210,Z2210⟩,⟨Z2895,Z6442,Z2895,Z2895⟩⟩,⟨⟨Z942,Z3885,Z7526,Z942⟩,⟨(R u96 Z1637 96),(R (R Z5052 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2351,Z5585,Z2351,Z2351⟩,⟨(R u121 Z3036 121),Z6646,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,Z6914,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R Z4312 u90 90),Z7719,Z1129⟩,⟨(R u117 Z1917 117),(R Z5196 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z5868,Z2639,Z2639⟩⟩,⟨⟨(R Z304 u39 39),Z3586,Z7248,(R Z304 u39 39)⟩,⟨(R u121 Z1274 121),Z4705,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2055 u39 39),(R Z5332 u90 90),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2751 117),Z6274,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z3776,Z7441,(R u78 (R u74 Z689 74) 78)⟩,⟨Z1472,(R (R Z4971 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2233,Z5484,Z2233,Z2233⟩,⟨(R u57 Z2920 57),Z6502,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4076 u15 15) u79 79),Z7576,(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2389 78),Z5699,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3091 128),Z6702,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3422,Z6986,(R u4 Z149 4)⟩,⟨Z1157,Z4480,Z7749,Z1157⟩,⟨Z1951,Z5228,Z1951,Z1951⟩,⟨Z2674,Z6002,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z352 4),Z3632,Z7285,(R u4 Z352 4)⟩,⟨Z1349,(R (R Z4909 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u57 Z2095 57),(R Z5388 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z6330,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3826,Z7462,(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5001 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2266 u42 42),Z5506,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2939 121),Z6546,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4108 u15 15) u79 79),Z7621,(R u68 Z1012 68)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5101,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u103 Z2444 103),Z5807,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3176,Z6789,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3488,Z7185,(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1178,(R Z4600 u114 114),Z7785,Z1178⟩,⟨Z1974,Z5283,Z1974,Z1974⟩,⟨Z2701,Z6074,Z2701,Z2701⟩⟩,⟨⟨Z503,Z3690,Z7367,Z503⟩,⟨Z1387,(R (R Z4930 u15 15) u79 79),Z1387,Z1387⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5408 u90 90),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u117 Z2845 117),Z6382,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z882,Z3862,Z7486,Z882⟩,⟨Z1571,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1571,Z1571⟩,⟨Z2308,(R Z5560 u114 114),Z2308,Z2308⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6582,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4165 u114 114),Z7650,(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2479 u64 64),(R Z5826 u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3237,Z6825,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z6869,(R u1 Z13 1)⟩,⟨Z1114,Z4252,Z7691,Z1114⟩,⟨Z1871,(R Z5182 u114 114),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5854 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z251,Z3548,Z7224,Z251⟩,⟨(R u96 Z1222 96),Z4671,Z7833,(R u96 Z1222 96)⟩,⟨(R u103 Z2027 103),Z5305,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2738 117),Z6224,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3743,Z7423,(R u78 Z635 78)⟩,⟨Z1429,(R (R Z4954 u15 15) u79 79),Z1429,Z1429⟩,⟨Z2214,Z5453,Z2214,Z2214⟩,⟨(R u128 Z2899 128),Z6458,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z948,(R (R Z4052 u15 15) u79 79),Z7533,Z948⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5056 u15 15) u79 79),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2373 u14 14) u42 42),Z5684,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R u121 Z3040 121),Z6660,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3372,Z6936,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z4365,Z7728,Z1134⟩,⟨Z1931,(R Z5204 u90 90),Z1931,Z1931⟩,⟨Z2660,Z5954,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z317 103),Z3593,Z7261,(R u103 Z317 103)⟩,⟨Z1289,Z4719,Z1289,Z1289⟩,⟨(R u103 Z2059 103),(R Z5338 u90 90),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2755 53),Z6286,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z3784,Z7447,(R u78 (R u74 Z695 74) 78)⟩,⟨Z1487,(R (R Z4975 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2237,Z5489,Z2237,Z2237⟩,⟨(R u57 Z2927 57),Z6514,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4089 u15 15) u79 79),Z7586,(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R Z5081 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2394 78),Z5705,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3098,Z6725,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,Z6996,(R u4 Z153 4)⟩,⟨Z1162,(R Z4491 u114 114),Z7757,Z1162⟩,⟨Z1961,Z5233,Z1961,Z1961⟩,⟨Z2680,Z6018,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z366 68),Z3639,Z7295,(R u68 Z366 68)⟩,⟨Z1367,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1367,Z1367⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5393 u90 90),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z814 1),Z3830,Z7468,(R u1 Z814 1)⟩,⟨(R u96 Z1530 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2270 106),Z5525,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2943 121),Z6552,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z1018,(R (R Z4115 u15 15) u79 79),Z7628,Z1018⟩,⟨Z1789,Z5111,Z1789,Z1789⟩,⟨Z2456,Z5811,Z2456,Z2456⟩,⟨(R Z3180 u64 64),Z6798,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3495,Z7191,(R u1 Z181 1)⟩,⟨Z1182,Z4612,Z7791,Z1182⟩,⟨(R u103 Z2007 103),Z5287,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2716 u114 114),Z6092,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z3716,Z7389,(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1391,(R (R Z4934 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5413 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z2859,Z6394,Z2859,Z2859⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z3873,Z7502,(R (R Z911 u66 66) u90 90)⟩,⟨(R u96 Z1583 96),(R (R Z5040 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2319,Z5565,Z2319,Z2319⟩,⟨(R u57 Z3002 57),Z6594,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z1070,Z4179,Z7658,Z1070⟩,⟨(R u4 Z1833 4),Z5162,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2487,Z5831,Z2487,Z2487⟩,⟨(R u128 Z3246 128),Z6833,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6874,(R u1 Z18 1)⟩,⟨Z1121,(R Z4284 u90 90),Z7699,Z1121⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5186,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2581,(R Z5859 u114 114),Z2581,Z2581⟩⟩,⟨⟨(R u78 Z263 78),Z3568,Z7232,(R u78 Z263 78)⟩,⟨Z1231,(R Z4680 u114 114),Z7838,Z1231⟩,⟨Z2041,Z5310,Z2041,Z2041⟩,⟨(R u117 Z2742 117),Z6246,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3754,Z7430,(R u78 Z680 78)⟩,⟨Z1449,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1449,Z1449⟩,⟨Z2219,Z5476,Z2219,Z2219⟩,⟨(R u128 Z2903 128),Z6474,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z958,(R (R (R Z4057 u15 15) u79 79) u90 90),Z7549,Z958⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5061,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u106 Z2379 106),Z5691,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3072,Z6674,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3378,Z6944,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,Z4385,Z7735,Z1146⟩,⟨Z1939,Z5208,Z1939,Z1939⟩,⟨Z2666,Z5974,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3599,Z7269,(R u4 Z335 4)⟩,⟨(R Z1311 u10 10),Z4728,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u103 Z2064 103),(R (R Z5357 u90 90) u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3792,Z7451,(R u78 Z702 78)⟩,⟨Z1497,(R (R Z4993 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2241,(R Z5494 u114 114),Z2241,Z2241⟩,⟨(R u121 Z2931 121),Z6533,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4095 u15 15) u79 79),Z7595,(R u4 Z989 4)⟩,⟨(R Z1734 u42 42),(R Z5085 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2407,Z5791,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6761,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3445,Z7018,(R u4 Z157 4)⟩,⟨Z1166,Z4500,Z7764,Z1166⟩,⟨Z1966,(R Z5252 u114 114),Z1966,Z1966⟩,⟨Z2689,Z6042,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z373 68),Z3645,Z7329,(R u68 Z373 68)⟩,⟨Z1375,(R (R Z4919 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u121 Z2126 121),(R Z5399 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),Z6354,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z845 65),Z3837,Z7475,(R u65 Z845 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5028 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u106 Z2280 106),Z5530,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2947 57),Z6558,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4120 u15 15) u79 79),Z7637,(R u53 Z1038 53)⟩,⟨Z1799,Z5130,Z1799,Z1799⟩,⟨Z2463,Z5815,Z2463,Z2463⟩,⟨(R u128 Z3195 128),Z6803,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3501,Z7195,(R u65 Z206 65)⟩,⟨Z1198,(R Z4628 u114 114),Z7801,Z1198⟩,⟨(R u103 Z2011 103),Z5291,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2722 53),Z6182,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3725,Z7400,(R u4 Z554 4)⟩,⟨Z1396,(R (R (R Z4938 u15 15) u79 79) u90 90),Z1396,Z1396⟩,⟨Z2191,(R Z5417 u90 90),Z2191,Z2191⟩,⟨(R Z2881 u64 64),Z6410,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z916 u66 66) u90 90) u114 114),Z3877,Z7510,(R (R (R Z916 u66 66) u90 90) u114 114)⟩,⟨Z1590,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1590,Z1590⟩,⟨Z2336,Z5571,Z2336,Z2336⟩,⟨(R u57 Z3012 57),Z6614,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z1088,Z4187,Z7670,Z1088⟩,⟨(R u4 Z1838 4),(R Z5166 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u128 Z2494 128),Z5836,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6842,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,Z6879,(R u65 Z30 65)⟩,⟨Z1125,(R Z4295 u90 90),Z7706,Z1125⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5191,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2623,Z5864,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z274 78),Z3581,Z7242,(R u78 Z274 78)⟩,⟨(R u57 Z1244 57),(R Z4691 u114 114),Z7846,(R u57 Z1244 57)⟩,⟨Z2047,(R Z5325 u90 90),Z2047,Z2047⟩,⟨(R u117 Z2747 117),Z6258,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3761,Z7437,(R u78 (R u74 Z684 74) 78)⟩,⟨Z1464,(R (R Z4964 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2223,Z5480,Z2223,Z2223⟩,⟨(R u57 Z2914 57),Z6486,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z967,(R (R Z4067 u15 15) u79 79),Z7562,Z967⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5068,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u78 Z2383 78),(R Z5695 u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3083 128),Z6682,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3385,Z6972,(R u4 Z145 4)⟩,⟨Z1153,Z4416,Z7739,Z1153⟩,⟨Z1946,(R Z5216 u114 114),Z1946,Z1946⟩,⟨Z2670,Z5989,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z345 4),Z3604,Z7279,(R u4 Z345 4)⟩,⟨Z1343,(R (R Z4904 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2070,(R Z5361 u90 90),Z2070,Z2070⟩,⟨(R u53 Z2763 53),Z6318,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3801,Z7457,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1505,(R (R Z4997 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2252,Z5500,Z2252,Z2252⟩,⟨(R u121 Z2935 121),Z6538,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4103 u15 15) u79 79),Z7603,(R u68 Z1004 68)⟩,⟨(R Z1738 u42 42),Z5090,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u103 Z2432 103),Z5800,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6781,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3471,Z7029,(R u68 Z163 68)⟩,⟨Z1174,Z4508,Z7780,Z1174⟩,⟨Z1970,Z5277,Z1970,Z1970⟩,⟨Z2697,Z6058,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),Z3671,Z7350,(R u1 Z398 1)⟩,⟨Z1379,(R (R Z4923 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u106 Z2173 106),(R (R Z5404 u90 90) u114 114),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6366,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z859,Z3858,Z7480,Z859⟩,⟨Z1553,(R (R Z5032 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2299,Z5556,Z2299,Z2299⟩,⟨(R u57 Z2953 57),Z6570,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u117 Z1056 117),Z4143,Z7646,(R u117 Z1056 117)⟩,⟨(R u103 Z1808 103),Z5135,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨(R Z3232 u64 64),Z6818,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3530,Z7199,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),Z4644,Z7812,(R Z1207 u32 32)⟩,⟨(R u103 Z2016 103),Z5297,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2727 53),Z6194,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3730,Z7408,(R u4 Z566 4)⟩,⟨Z1409,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1409,Z1409⟩,⟨Z2198,Z5429,Z2198,Z2198⟩,⟨(R u128 Z2890 128),Z6426,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z935,Z3881,Z7518,Z935⟩,⟨(R Z1605 u79 79),(R (R Z5048 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2346,(R Z5576 u114 114),Z2346,Z2346⟩,⟨(R u121 Z3026 121),Z6634,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z1100,Z4221,Z7676,Z1100⟩,⟨(R u68 Z1854 68),Z5171,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2499 128),(R Z5841 u114 114),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 Z3302 128),Z6846,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40193 ok40193)
