import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s16443 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135001672419770412) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 8117360110635189665818) (lf 7046832169) (lf 7046832169)) (lf 5436465225) (lf 140203706269886)) (node (node (lf 11476885643) (lf 1135019264605519936) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446957) (lf 7674701319752812838968) (lf 62126769446957) (lf 62126769446957)) (lf 122610245001371) (lf 3457327)) (node (node (lf 2214797335) (lf 9298276031209849946212) (lf 2214797335) (lf 2214797335)) (lf 1135011022429913260) (lf 729169) (lf 3457393)) (node (node (lf 52228882915343) (lf 8191201123528620867598) (lf 52228882915343) (lf 52228882915343)) (lf 5973286983) (lf 15906676909) (lf 1026940570734198874))) (node (node (node (lf 1597587) (lf 837768491032854580) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 8560081971703559094304) (lf 11745468587) (lf 11745468587)) (lf 48933972254741) (lf 3260675)) (node (node (lf 7600842263877932630150) (lf 125351842578496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 8560226106682844512324) (lf 101716973625493) (lf 101716973625493)) (lf 68725718556749) (lf 3547567)) (node (node (lf 14563942553) (lf 846773493613166640) (lf 14563942553) (lf 14563942553)) (lf 17114325167) (lf 1892455) (lf 3506559)) (node (node (lf 105014032031887) (lf 6051252713483388846100) (lf 105014032031887) (lf 105014032031887)) (lf 13758980291) (lf 16040714415) (lf 7527055295275178770462))) (node (node (node (lf 1171591) (lf 7600977391653600460852) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 8191327234213792120864) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151174) (lf 3162383)) (node (node (lf 11879456911) (lf 9298113888429124780108) (lf 11879456911) (lf 11879456911)) (lf 1116994424494424216) (lf 6376054815) (lf 3457359)) (node (node (lf 12684894363) (lf 7674638245168773726220) (lf 12684894363) (lf 12684894363)) (lf 4362477601) (lf 108807751488355205487591464) (lf 95666437619758)) (node (node (lf 11476967587) (lf 8560280123490093989908) (lf 11476967587) (lf 11476967587)) (lf 121510062301325) (lf 2040021) (lf 7600977379558972555294))) (node (node (node (lf 1253521) (lf 1135009369000771642) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 6936804530807277813808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8120901719) (lf 3408159)) (node (node (lf 83418980840614172431630340) (lf 9298140914424935563348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 35738222026805) (lf 140202699612319) (lf 3375457)) (node (node (lf 990895282450497676) (lf 6493974567954688507918) (lf 990895282450497676) (lf 990895282450497676)) (lf 1630279) (lf 1958125) (lf 119855693643840)) (node (node (lf 10847144907794593103878) (lf 8191147084731138834454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 100949364644900102929465358) (lf 16711884985) (lf 6862999537914772619308)))) (node (node (node (node (lf 548875) (lf 95665028333614) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 8117504225823265783834) (lf 12416524455) (lf 12416524455)) (lf 14027440332) (lf 8523751489)) (node (node (lf 81000834017446539126980612) (lf 1144027563506122816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 8560181064089500958776) (lf 97318457409680) (lf 97318457409680)) (lf 120960977551514) (lf 3211577)) (node (node (lf 3825410069) (lf 1135043453861691504) (lf 3825410069) (lf 3825410069)) (lf 69823350956091) (lf 12986931216839938277408) (lf 3473779)) (node (node (lf 86441664369572614550798350) (lf 7674728318260832927758) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7047028805) (lf 1135037413527748780) (lf 136347495825413))) (node (node (node (lf 106501) (lf 9297996781644673400884) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 8117414157129253093408) (lf 11745452195) (lf 11745452195)) (lf 121510599237829) (lf 3383707)) (node (node (lf 1140973581) (lf 1117019159478976576) (lf 1140973581) (lf 1140973581)) (node (lf 12819308695) (lf 8117540284307098763344) (lf 12819308695) (lf 12819308695)) (lf 14832853197) (lf 3293509)) (node (node (lf 10404368998033136959498) (lf 891816086956720188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 35738356228129) (lf 108203214782563297027211302) (lf 810734803271188510)) (node (node (lf 8191075032088930599054) (lf 7231862348601457147924) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14698504331) (lf 62129454063665) (lf 6862999530218191224862))) (node (node (node (lf 204807) (lf 954862084565925940) (lf 204807) (lf 204807)) (node (lf 130304812884109) (lf 6936768495413189017636) (lf 130304812884109) (lf 130304812884109)) (lf 122610110881991) (lf 3178773)) (node (node (lf 14026940557) (lf 1135019264605814860) (lf 14026940557) (lf 14026940557)) (lf 94905178124558541550600218) (lf 69825364451415) (lf 3473749)) (node (node (lf 12684845197) (lf 5903624714399380570126) (lf 12684845197) (lf 12684845197)) (lf 1613893) (lf 128108541542568) (lf 1026916381478387758)) (node (node (lf 88255274378863047984037892) (lf 8117261029244364079126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8707854109071898132676) (lf 2072757) (lf 9298086841542593069086))) (node (node (node (lf 1138699) (lf 954865383100809274) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 7674701315354766327856) (lf 131404458762415) (lf 131404458762415)) (lf 136354006221012) (lf 3244321)) (node (node (lf 47830836387863) (lf 1144030862041284692) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 140202699514015) (lf 3457381)) (node (node (lf 18144022454287) (lf 7969714093854136991758) (lf 18144022454287) (lf 18144022454287)) (lf 98531217821732469624815622) (lf 1958059) (lf 7516717063)) (node (node (lf 15503515811) (lf 8117423158830949711894) (lf 15503515811) (lf 15503515811)) (lf 114912858267791) (lf 1040507) (lf 9297996777246626889772)))) (node (node (node (node (lf 1204357) (lf 8043735274921919152174) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 6936714450018637217824) (lf 15637749925) (lf 15637749925)) (lf 14027423888) (lf 8389533761)) (node (node (lf 7527046280383705464964) (lf 1135023662652096576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 8191345264005464424508) (lf 3959840803) (lf 3959840803)) (lf 6241869901) (lf 3326265)) (node (node (lf 5973155865) (lf 846754801915494414) (lf 5973155865) (lf 5973155865)) (lf 34638576082975) (lf 811043) (lf 3449251)) (node (node (lf 105014166282395) (lf 8560226076996030562318) (lf 105014166282395) (lf 105014166282395)) (lf 1663051) (lf 7449927759) (lf 138546787516423))) (node (node (node (lf 1155205) (lf 963869282075672628) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 7674701306558673305632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 119311307415701) (lf 3260681)) (node (node (lf 2214731789) (lf 139646433361984) (lf 2214731789) (lf 2214731789)) (node (lf 12752191638) (lf 8191345279398627213400) (lf 12752191638) (lf 12752191638)) (lf 16980353229) (lf 3260743)) (node (node (lf 12550627475) (lf 999902478013808700) (lf 12550627475) (lf 12550627475)) (lf 35738222010417) (lf 127558852591782) (lf 1026907585385365534)) (node (node (lf 2214846489) (lf 7674638249566820237332) (lf 2214846489) (lf 2214846489)) (lf 51132458639373) (lf 974931) (lf 837756396404949022))) (node (node (node (lf 598033) (lf 9298194940028278063156) (lf 598033) (lf 598033)) (node (lf 8707709976289488486540) (lf 7674692301558441803812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122060287959238) (lf 3326229)) (node (node (lf 1204243) (lf 9298122896727891165262) (lf 1204243) (lf 1204243)) (lf 105016045559963) (lf 69825364451359) (lf 3277145)) (node (node (lf 14832378005) (lf 7674521152677973508110) (lf 14832378005) (lf 14832378005)) (lf 97926681079912863791333380) (lf 1007725) (lf 98964972896308)) (node (node (lf 8412490009117514285188) (lf 7231844335302459260950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8707854107422429315212) (lf 8121147479) (lf 9298140884738121613342))) (node (node (node (lf 80396297311661228071944203) (lf 1035930176393625658) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959783715651750) (lf 8117450194722365145136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 136354006204568) (lf 3309861)) (node (node (lf 10256777027746147745798) (lf 9298194960918998990938) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 68723839311917) (lf 6376103969) (lf 3211625)) (node (node (lf 34636831121431) (lf 8117315068041846112270) (lf 34636831121431) (lf 34636831121431)) (lf 127008023044291) (lf 8389533805) (lf 138547391594560)) (node (node (lf 2751782949) (lf 8117540252421261557782) (lf 2751782949) (lf 2751782949)) (lf 131406606491791) (lf 14020088513050138345532) (lf 1135001672419377196)))) (node (node (node (node (lf 1204359) (lf 9298140893534214635566) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7674638256163890004000) (lf 1400875) (lf 1400875)) (lf 5839151123) (lf 925761)) (node (node (lf 81605370651179753903570950) (lf 119854284357696) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286613) (lf 7674737355146901635140) (lf 33538930286613) (lf 33538930286613)) (lf 68725718605901) (lf 3473723)) (node (node (lf 14563877015) (lf 846761398985261082) (lf 14563877015) (lf 14563877015)) (lf 105015911243935) (lf 13134568224772871192612) (lf 3416479)) (node (node (lf 122606352326799) (lf 5682272796012252938260) (lf 122606352326799) (lf 122606352326799)) (lf 6107553867) (lf 16040911055) (lf 1144052852743716988))) (node (node (node (lf 122887) (lf 98963563216948) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 8117504229121800667168) (lf 33538393350157) (lf 33538393350157)) (lf 1761367) (lf 3178765)) (node (node (lf 5436088337) (lf 8412643151291691417676) (lf 5436088337) (lf 5436088337)) (lf 11511056563710483300376) (lf 6376087631) (lf 3457357)) (node (node (lf 120409073901723) (lf 6493974566855176880140) (lf 120409073901723) (lf 120409073901723)) (lf 4362575905) (lf 66528037642343) (lf 1116987274514333740)) (node (node (lf 10805829777) (lf 7969822183543728963604) (lf 10805829777) (lf 10805829777)) (lf 112713566560397) (lf 679987) (lf 918821190502973470))) (node (node (node (lf 79791760605869320014184452) (lf 963872580610555962) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8117360117232259432486) (lf 26941189316623) (lf 26941189316623)) (lf 122060220711062) (lf 3277079)) (node (node (lf 10134659219) (lf 1135020364117442638) (lf 10134659219) (lf 10134659219)) (lf 855787295844155546) (lf 140202699612375) (lf 3473755)) (node (node (lf 14832607373) (lf 6493947546356924235790) (lf 14832607373) (lf 14832607373)) (lf 954875284410613892) (lf 811083) (lf 1116994971095728186)) (node (node (lf 56628003266595) (lf 8560009908611962896406) (lf 56628003266595) (lf 56628003266595)) (lf 44535523106831) (lf 8121032793) (lf 9298275992726942973982))) (node (node (node (lf 13624254603) (lf 954875276826345536) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 8191345257408394657840) (lf 35737416622125) (lf 35737416622125)) (lf 104576584825608357357895706) (lf 3260711)) (node (node (lf 14429708439) (lf 9298194966416557129828) (lf 14429708439) (lf 14429708439)) (lf 139100906021037) (lf 6241853473) (lf 3391851)) (node (node (lf 52231030448159) (lf 8191147080333092323342) (lf 52231030448159) (lf 52231030448159)) (lf 1035945575395639430) (lf 7315693645) (lf 1026933973664432206)) (node (node (lf 3288670245) (lf 7231844337501482516506) (lf 3288670245) (lf 3288670245)) (lf 8781650092016033906830) (lf 140203773386943) (lf 981879284283686956))))) (node (node (node (node (node (lf 548871) (lf 837765195719196718) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 8560081968405024210970) (lf 7046897705) (lf 7046897705)) (lf 7583965263) (lf 1040509)) (node (node (lf 13624369291) (lf 113257214492736) (lf 13624369291) (lf 13624369291)) (node (lf 91882494649641645356941328) (lf 8560145035292481929272) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 122060556427466) (lf 3522863)) (node (node (lf 3825410071) (lf 1117019159479058534) (lf 3825410071) (lf 3825410071)) (lf 1564735) (lf 5973352481) (lf 3482023)) (node (node (lf 34636696838159) (lf 7305766415188206534670) (lf 34636696838159) (lf 34636696838159)) (lf 7047028807) (lf 16980484301) (lf 1117012563281772634))) (node (node (node (lf 1597603) (lf 7527109350565335220276) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 6936804522011184791584) (lf 11611234467) (lf 11611234467)) (lf 51132995510293) (lf 3293443)) (node (node (lf 7600842271574581174406) (lf 1117018059967332416) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622741) (lf 8117540277710028996676) (lf 12416622741) (lf 12416622741)) (lf 121510733455565) (lf 3178821)) (node (node (lf 14564139161) (lf 846777891659677752) (lf 14564139161) (lf 14564139161)) (lf 17114325151) (lf 65427989127239) (lf 3539327)) (node (node (lf 122606218076303) (lf 6789122476433113088020) (lf 122606218076303) (lf 122606218076303)) (lf 14698520779) (lf 7584194609) (lf 7600842271570151194654))) (node (node (node (lf 1237127) (lf 918833287546896436) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 8191345248612301635616) (lf 103915728511117) (lf 103915728511117)) (lf 103367511432038939215151126) (lf 3211535)) (node (node (lf 14026940559) (lf 9298140910026889052236) (lf 14026940559) (lf 14026940559)) (lf 1531963) (lf 6375989279) (lf 3539279)) (node (node (lf 14832378011) (lf 7674692288364302270476) (lf 14832378011) (lf 14832378011)) (lf 4765294659) (lf 108807751488355205353373736) (lf 918829990421299246)) (node (node (lf 11476983971) (lf 6493947550754970746902) (lf 11476983971) (lf 11476983971)) (lf 130306155323533) (lf 2039989) (lf 7822338308443889827870))) (node (node (node (lf 1384593) (lf 7600977394952135344186) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 7674674293757002055728) (lf 105015240155307) (lf 105015240155307)) (lf 5973401625) (lf 3522847)) (node (node (lf 10182981059645284720644) (lf 9298194957620464107604) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 35738222026797) (lf 140202699579599) (lf 3514795)) (node (node (lf 990895282853150860) (lf 6936696425724523053070) (lf 990895282853150860) (lf 990895282853150860)) (lf 56630687948871) (lf 1941707) (lf 125353251864640)) (node (node (lf 11745435815) (lf 8560081966206000955414) (lf 11745435815) (lf 11745435815)) (lf 100949364644900102929432590) (lf 136904835801273) (lf 810742495222071340)))) (node (node (node (node (lf 286739) (lf 1135002771931004974) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 8560226083593100328986) (lf 15637749927) (lf 15637749927)) (lf 114912791199888) (lf 1040449)) (node (node (lf 9887797121270128132100) (lf 981901273039798336) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318457376912) (lf 8117540271112959230008) (lf 97318457376912) (lf 97318457376912)) (lf 122060489179290) (lf 3227961)) (node (node (lf 5972893717) (lf 1144050653250650224) (lf 5972893717) (lf 5972893717)) (lf 35738356146207) (lf 827491) (lf 3506547)) (node (node (lf 86441664369572064459407374) (lf 8191237152325639897102) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 5973352521) (lf 1957999) (lf 136347495825415))) (node (node (node (lf 172037) (lf 918833285130879028) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 8191201133424225517600) (lf 12550791339) (lf 12550791339)) (lf 14832836821) (lf 3178761)) (node (node (lf 2214731791) (lf 1135033558256894016) (lf 2214731791) (lf 2214731791)) (node (lf 12416508055) (lf 8191327260602071187536) (lf 12416508055) (lf 12416508055)) (lf 16980353243) (lf 3342661)) (node (node (lf 10671579283) (lf 936852083230507068) (lf 10671579283) (lf 10671579283)) (lf 4362592313) (lf 128108608413863) (lf 86870344597534)) (node (node (lf 8191210140627843104918) (lf 7674584206371291693076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1679437) (lf 7583965233) (lf 810734798640676894))) (node (node (node (lf 204805) (lf 9298122882434240004148) (lf 204805) (lf 204805)) (node (lf 6936768500368374268044) (lf 7674638258362913259556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 122610110881943) (lf 3195157)) (node (node (lf 11879587985) (lf 1144026463994773580) (lf 11879587985) (lf 11879587985)) (lf 94905178115550791936065562) (lf 52232909938719) (lf 3408215)) (node (node (lf 14832328845) (lf 6493929531958414721038) (lf 14832328845) (lf 14832328845)) (lf 46734412161093) (lf 136355080093864) (lf 95666438012974)) (node (node (lf 88255274414891845003001860) (lf 6493974572352735019030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8117504253868195217548) (lf 1876181) (lf 8043735266125826129950))) (node (node (node (lf 1006739467) (lf 9298122885732774887482) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 7969849220534656024624) (lf 105015105904783) (lf 105015105904783)) (lf 119311374647448) (lf 3277089)) (node (node (lf 47830836371475) (lf 1026938370301657174) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860077) (lf 1004422578034032798) (lf 3408231)) (node (node (lf 34636831121435) (lf 8117288046444081840142) (lf 34636831121435) (lf 34636831121435)) (lf 98531217821735768226848774) (lf 1663147) (lf 9060614208)) (node (node (lf 15503581351) (lf 8117504223624242528278) (lf 15503581351) (lf 15503581351)) (lf 122609573945487) (lf 1007707) (lf 981879282807078956)))) (node (node (node (node (lf 1335429) (lf 9298113871936450363438) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 8117306070738196004896) (lf 12416589993) (lf 12416589993)) (lf 5839167571) (lf 1024065)) (node (node (lf 25840603750411) (lf 1144030862041055296) (lf 25840603750411) (lf 25840603750411)) (node (lf 3959840787) (lf 8560280145480326545468) (lf 3959840787) (lf 3959840787)) (lf 8389369947) (lf 3359035)) (node (node (lf 10268893333) (lf 936826794463068174) (lf 10268893333) (lf 10268893333)) (lf 12819325103) (lf 57731139018789) (lf 3187075)) (node (node (lf 122606352326811) (lf 8117540248023215046670) (lf 122606352326811) (lf 122606352326811)) (lf 5302231115) (lf 8523735119) (lf 138547525812336))) (node (node (node (lf 1220741) (lf 981883680853590068) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 8117423164328507850784) (lf 1417261) (lf 1417261)) (lf 14564368533) (lf 3293449)) (node (node (lf 3288473613) (lf 1135043453861691456) (lf 3288473613) (lf 3288473613)) (node (lf 12349390998) (lf 8560280160873489334360) (lf 12349390998) (lf 12349390998)) (lf 1135028616763703500) (lf 3293511)) (node (node (lf 14698111123) (lf 1044938474623098940) (lf 14698111123) (lf 14698111123)) (lf 35738222010401) (lf 130857387475110) (lf 1116979577932939294)) (node (node (lf 4362346527) (lf 8117360107336654782484) (lf 4362346527) (lf 4362346527)) (lf 100344827939109294114947140) (lf 974899) (lf 7600896314765679738910))) (node (node (node (lf 335897) (lf 1116991671688364084) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 8117414159328276348964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122060287959190) (lf 3162391)) (node (node (lf 1543675923) (lf 9298140911126400680014) (lf 1543675923) (lf 1543675923)) (lf 105015911211163) (lf 69825364418639) (lf 3359067)) (node (node (lf 14832377997) (lf 7969669057857863204878) (lf 14832377997) (lf 14832377997)) (lf 97926681115941660810297348) (lf 893003) (lf 1116991672560844852)) (node (node (lf 8412526037914533249156) (lf 7674566193072293806102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8707854109071898083468) (lf 8523800663) (lf 9298185920734395400222))) (node (node (node (lf 9597722763) (lf 1116994970223247418) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 8117459201921619902512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1794139) (lf 3162407)) (node (node (lf 10256777031044749778950) (lf 1117012562409291866) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 68723570810925) (lf 778329) (lf 3309929)) (node (node (lf 52229017165847) (lf 7010555459613533536270) (lf 52229017165847) (lf 52229017165847)) (lf 127008023109831) (lf 7584194637) (lf 138547525812288)) (node (node (lf 3288670247) (lf 8191327228716233981974) (lf 3288670247) (lf 3288670247)) (lf 8781650092566125297862) (lf 139104127525053) (lf 1144008871808335916)))) (node (node (node (node (lf 1204363) (lf 9298194936729743179822) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 7969786161343779700768) (lf 3154485291) (lf 3154485291)) (lf 1744981) (lf 3162371)) (node (node (lf 113811198828687) (lf 1117012562409111616) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 8191246189211708604484) (lf 31339638464533) (lf 31339638464533)) (lf 6241820749) (lf 3506491)) (node (node (lf 12416393365) (lf 846764697520144416) (lf 12416393365) (lf 12416393365)) (lf 140200551866543) (lf 15638241445) (lf 3441021)) (node (node (lf 87421577519247) (lf 5903633724897170210836) (lf 87421577519247) (lf 87421577519247)) (lf 5302214667) (lf 16040911023) (lf 774706001621647390))) (node (node (node (lf 188423) (lf 1116991671687970868) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 8191291205416773091360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52232775720983) (lf 3195149)) (node (node (lf 5436219409) (lf 9298086866831360507980) (lf 5436219409) (lf 5436219409)) (lf 11511308769138242289688) (lf 8523604059) (lf 3359055)) (node (node (lf 8043618172539877081226) (lf 7674566187574735667212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35737953509409) (lf 66528037642341) (lf 1144008872278605868)) (node (node (lf 88521290481808) (lf 8117396136133673811988) (lf 88521290481808) (lf 88521290481808)) (lf 121510062301381) (lf 13651140118577370775602) (lf 86868935311390))) (node (node (node (lf 1187973) (lf 1035930175722225722) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 8117423167627042734118) (lf 34637904994319) (lf 34637904994319)) (lf 1777753) (lf 3293463)) (node (node (lf 10403111059) (lf 963886876006727764) (lf 10403111059) (lf 10403111059)) (lf 103366643761306) (lf 122610245099679) (lf 3490139)) (node (node (lf 846764701211852940) (lf 7231817309306648477710) (lf 846764701211852940) (lf 846764701211852940)) (lf 1026932878448541828) (lf 811051) (lf 112159112134720)) (node (node (lf 10846892702916925472774) (lf 7010555464011580047382) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 52232238784527) (lf 8121032761) (lf 783720897457799212))) (node (node (node (lf 10403045515) (lf 981896874993221696) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365777) (lf 8560280138883256778800) (lf 26941189365777) (lf 26941189365777)) (lf 104576584816600607743361050) (lf 3309863)) (node (node (lf 7895918115861830975622) (lf 1117018059967430756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980091067) (lf 761937) (lf 3441003)) (node (node (lf 17044242358287) (lf 8560081961807954444302) (lf 17044242358287) (lf 17044242358287)) (lf 1035945575865442438) (lf 7315693613) (lf 1117005966212005966)) (node (node (lf 3825541157) (lf 7674566195271317061658) (lf 3825541157) (lf 3825541157)) (lf 1712209) (lf 17114710238) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 155659) (lf 9297996778346138517550) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 8560117997202043240474) (lf 11342766245) (lf 11342766245)) (lf 5436465169) (lf 1040505)) (node (node (lf 9887652990688889487364) (lf 1117005965339246656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 797232803100295312) (lf 7969876246530466807864) (lf 797232803100295312) (lf 797232803100295312)) (lf 122060556427418) (lf 3309873)) (node (node (lf 5972893719) (lf 1135033558256975974) (lf 5972893719) (lf 5972893719)) (lf 35738356244527) (lf 729121) (lf 3391859)) (node (node (lf 52228882882575) (lf 8117423154432903200782) (lf 52228882882575) (lf 52228882882575)) (lf 5436416069) (lf 16980484269) (lf 125353251962980))) (node (node (node (lf 7158066364012550996100) (lf 7600896326860307644468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 7674674284960909033504) (lf 12550774955) (lf 12550774955)) (lf 12544200349672429731908) (lf 3514795)) (node (node (lf 7600842271574514024582) (lf 1135032458745249856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846777897163456660) (lf 8117504250012521594950) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832853205) (lf 3195205)) (node (node (lf 1269787) (lf 855787289937690684) (lf 1269787) (lf 1269787)) (lf 140200551768223) (lf 57731273252903) (lf 8926003207)) (node (node (lf 122608365592731) (lf 6936696429023057936404) (lf 122608365592731) (lf 122608365592731)) (lf 14698537163) (lf 7584161873) (lf 783713204097630238))) (node (node (node (lf 1368199) (lf 9298077846437966217268) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 8560289137286418513952) (lf 130304812916909) (lf 130304812916909)) (lf 103367511432038939215052822) (lf 3244303)) (node (node (lf 10805715085) (lf 9298185946023162839116) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665770) (lf 8523603999) (lf 3375445)) (node (node (lf 10403094669) (lf 5534689832924518449166) (lf 10403094669) (lf 10403094669)) (lf 13356277955) (lf 136904835915945) (lf 963865986695086126)) (node (node (lf 55528894341157) (lf 7231817313704694988822) (lf 55528894341157) (lf 55528894341157)) (lf 121509793800333) (lf 2072805) (lf 8043699237328807100446))) (node (node (node (lf 1384601) (lf 918836586081779770) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 8560118009296671146032) (lf 105015240155303) (lf 105015240155303)) (lf 8120901717) (lf 3178785)) (node (node (lf 7822230218758660702340) (lf 1117009263874408532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723839311931) (lf 122609976598687) (lf 3375461)) (node (node (lf 1302559) (lf 7231844330904412749838) (lf 1302559) (lf 1302559)) (lf 98530627489893313900199942) (lf 1941675) (lf 7516717061)) (node (node (lf 127005338443943) (lf 8117414151631694954518) (lf 127005338443943) (lf 127005338443943)) (lf 100949364644899552838074382) (lf 136904768684216) (lf 9297969755648862617644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600977388355065577518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 8560280126788628873242) (lf 11879653541) (lf 11879653541)) (lf 114912791199888) (lf 1024121)) (node (node (lf 9887797121270329483268) (lf 116555749425216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318323159184) (lf 8560280143281303289912) (lf 97318323159184) (lf 97318323159184)) (lf 1810525) (lf 3277113)) (node (node (lf 3825475609) (lf 1144052852273938544) (lf 3825475609) (lf 3825475609)) (lf 69823350956079) (lf 843875) (lf 3539315)) (node (node (lf 88521357615255) (lf 8117504219226196017166) (lf 88521357615255) (lf 88521357615255)) (lf 7047094345) (lf 7584211023) (lf 138546787516421))) (node (node (node (lf 303109) (lf 927840484519837748) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 8560136014899087638560) (lf 12550758563) (lf 12550758563)) (lf 121510599237781) (lf 3211529)) (node (node (lf 3288473615) (lf 136347495825472) (lf 3288473615) (lf 3288473615)) (node (lf 12819161239) (lf 8191345275000580702288) (lf 12819161239) (lf 12819161239)) (lf 14832804045) (lf 3162439)) (node (node (lf 12550660251) (lf 972880880249536572) (lf 12550660251) (lf 12550660251)) (lf 35738356162593) (lf 130857454854342) (lf 927828393583034398)) (node (node (lf 8191210140627843072142) (lf 6789194534027151147028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 51132727140421) (lf 111225344864161882050265136) (lf 7600869293167915466782))) (node (node (node (lf 204817) (lf 9298140896832749518900) (lf 204817) (lf 204817)) (node (lf 8707709976289488486564) (lf 7674674287159932289060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311441649815) (lf 3277077)) (node (node (lf 14027071633) (lf 9298113889528636407886) (lf 14027071633) (lf 14027071633)) (lf 94905178124557991190806554) (lf 69825364451407) (lf 3424599)) (node (node (lf 14832607387) (lf 6936651389728249266190) (lf 14832607387) (lf 14832607387)) (lf 55531042086981) (lf 136355080077480) (lf 1116988374025961518)) (node (node (lf 125905692598437) (lf 6789122477532624715798) (lf 125905692598437) (lf 125905692598437)) (lf 8707800064226900869260) (lf 1876149) (lf 8412670147600688250910))) (node (node (node (lf 1812045835) (lf 9298140900131284402234) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 8117423173124600873008) (lf 105015105872015) (lf 105015105872015)) (lf 1117012018962530456) (lf 3178789)) (node (node (lf 10256524826167014998022) (lf 1117010363386036310) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738221977645) (lf 6376104017) (lf 3424615)) (node (node (lf 52229017165851) (lf 8560009904213916385294) (lf 52229017165851) (lf 52229017165851)) (lf 98531217821735768159698950) (lf 130857723052202) (lf 136348368306240)) (node (node (lf 8486285992611741450374) (lf 8191291199919214952470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122609439694991) (lf 1007675) (lf 94565516705836)))) (node (node (node (node (lf 1597573) (lf 9298122879135705120814) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 6936768493214165762080) (lf 15637815465) (lf 15637815465)) (lf 6107603027) (lf 991345)) (node (node (lf 43433863667727) (lf 117655261069376) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 8560289152679581302844) (lf 1482805) (lf 1482805)) (lf 51133398294605) (lf 3391803)) (node (node (lf 10805780631) (lf 846758100450377748) (lf 10805780631) (lf 10805780631)) (lf 12819325087) (lf 13134568226422340206660) (lf 3219847)) (node (node (lf 88521357582479) (lf 8191327224318187470862) (lf 88521357582479) (lf 88521357582479)) (lf 6107537483) (lf 7449731119) (lf 139646903238768))) (node (node (node (lf 1351813) (lf 1026919677798383668) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 8560181050895361425440) (lf 33538393350181) (lf 33538393350181)) (lf 121510330671253) (lf 3326217)) (node (node (lf 5435957261) (lf 1144050653250650176) (lf 5435957261) (lf 5435957261)) (lf 12752044182) (lf 1826911) (lf 3342663)) (node (node (lf 14698111115) (lf 972891875365814352) (lf 14698111115) (lf 14698111115)) (lf 4362575929) (lf 1908841) (lf 94566925991980)) (node (node (lf 10625612834976808763408) (lf 7231952420594004721684) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 121510062301387) (lf 811091) (lf 837756399626174494))) (node (node (node (lf 598041) (lf 1135006070466281524) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 8117540260117842952228) (lf 1433647) (lf 1433647)) (lf 118761685827734) (lf 3211543)) (node (node (lf 1812111379) (lf 1026933972255146062) (lf 1812111379) (lf 1812111379)) (lf 104466222637226) (lf 52232641437727) (lf 3391835)) (node (node (lf 14832607393) (lf 8117243010447808053262) (lf 14832607393) (lf 14832607393)) (lf 97926681115943859833552900) (lf 892971) (lf 102263507386426)) (node (node (lf 8412526040113757855876) (lf 7969714098252183502870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1695823) (lf 7986798679) (lf 1116979577060458526))) (node (node (node (lf 10403029131) (lf 1135009369001164858) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8117504237917893689392) (lf 1450033) (lf 1450033)) (lf 104576584825608357357961290) (lf 3211559)) (node (node (lf 10671546515) (lf 1135026961187209306) (lf 10671546515) (lf 10671546515)) (lf 12685107381) (lf 778273) (lf 3342697)) (node (node (lf 34636831121423) (lf 7674638246268285353998) (lf 34636831121423) (lf 34636831121423)) (lf 963883583311200390) (lf 7584194605) (lf 139646903238720)) (node (node (lf 3825541159) (lf 8560289131788860375062) (lf 3825541159) (lf 3825541159)) (lf 8781587041621250719886) (lf 139104060407996) (lf 8043735273822407524396)))) (node (node (node (node (lf 1597579) (lf 1116988373153480750) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 8117360113933724549152) (lf 3959791659) (lf 3959791659)) (lf 51133264076869) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 1135026961187029056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 8560181070686570725444) (lf 33538661720085) (lf 33538661720085)) (lf 8389369941) (lf 3522875)) (node (node (lf 14563877013) (lf 846766896543399972) (lf 14563877013) (lf 14563877013)) (lf 140200551866527) (lf 128108474179749) (lf 3383707)) (node (node (lf 105014032031895) (lf 6789077440436839301140) (lf 105014032031895) (lf 105014032031895)) (lf 6107521035) (lf 17114718415) (lf 774706004842872862))) (node (node (node (lf 319495) (lf 1135006070465888308) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8560226086891635212320) (lf 103915728511147) (lf 103915728511147)) (lf 48934106488855) (lf 3244301)) (node (node (lf 9731956877) (lf 8043735291414593568844) (lf 9731956877) (lf 9731956877)) (lf 16711622837) (lf 6376087583) (lf 3408207)) (node (node (lf 10805797013) (lf 8117288045344570212364) (lf 10805797013) (lf 10805797013)) (lf 4362543153) (lf 108807456308923179341512744) (lf 810743599364210734)) (node (node (lf 2617548835) (lf 7674692292762348781588) (lf 2617548835) (lf 2617548835)) (lf 114912724033677) (lf 2072825) (lf 1116979577060065310))) (node (node (node (lf 1253509) (lf 102262098100282) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 8117540261217354580006) (lf 34637770711055) (lf 34637770711055)) (lf 5973401685) (lf 3326231)) (node (node (lf 10182836929063844724740) (lf 8486484175180238897236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 104466155389082) (lf 140202699612367) (lf 3539291)) (node (node (lf 990879889287708812) (lf 7674539167076483022862) (lf 990879889287708812) (lf 990879889287708812)) (lf 1026937276495052932) (lf 614443) (lf 113258623778880)) (node (node (lf 88859811084653856798556166) (lf 7674638250666331865110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232104501263) (lf 66527500640313) (lf 8043564137036567134252))) (node (node (node (lf 11476787339) (lf 112157702848576) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 7674692312553558081592) (lf 62125695688749) (lf 62125695688749)) (lf 104576584825607806998102042) (lf 3326247)) (node (node (lf 1253401) (lf 1135032458745348196) (lf 1253401) (lf 1253401)) (lf 16980091061) (lf 6241787937) (lf 3457387)) (node (node (lf 34636696870935) (lf 8560117990604973473806) (lf 34636696870935) (lf 34636696870935)) (lf 4899528773) (lf 8389500973) (lf 1117010363385823237)) (node (node (lf 7046766629) (lf 8117288053041151606810) (lf 7046766629) (lf 7046766629)) (lf 5436465229) (lf 17114710206) (lf 1026915280557473836))))) (node (node (node (node (node (lf 286731) (lf 981880382318706734) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 8560136011600552755226) (lf 11879653543) (lf 11879653543)) (lf 7583965261) (lf 1040497)) (node (node (lf 9887797105876965343236) (lf 1135020364117164096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318457409704) (lf 8117450199120411656248) (lf 97318457409704) (lf 97318457409704)) (lf 999920078253801626) (lf 3375413)) (node (node (lf 2214797333) (lf 9298276032309361573990) (lf 2214797333) (lf 2214797333)) (lf 35738356244511) (lf 663585) (lf 3424627)) (node (node (lf 52231030431767) (lf 7305793436785970806798) (lf 52231030431767) (lf 52231030431767)) (lf 5973286981) (lf 15906480301) (lf 1117018060839911524))) (node (node (node (lf 1089541) (lf 837768494254080052) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 7674692299359418548256) (lf 11611234443) (lf 11611234443)) (lf 12544200349672429731860) (lf 3547567)) (node (node (lf 1187857) (lf 126451354222656) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 8117540278809540624454) (lf 12819308711) (lf 12819308711)) (lf 139103053766861) (lf 3227973)) (node (node (lf 50031738740763) (lf 882808887701962812) (lf 50031738740763) (lf 50031738740763)) (lf 35738356228145) (lf 108203214782563847118798918) (lf 136348368306183)) (node (node (lf 7010483411371519295630) (lf 6493992585651732906004) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14698504387) (lf 7584161841) (lf 9297942726354516951070))) (node (node (node (lf 1630343) (lf 9298086853637220974644) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 6789194542823244169252) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038389123694614) (lf 3293455)) (node (node (lf 11879456909) (lf 1117004865827897420) (lf 11879456909) (lf 11879456909)) (lf 94905178124558541550665754) (lf 52232909938767) (lf 3424597)) (node (node (lf 14832328853) (lf 5682263785514463297550) (lf 14832328853) (lf 14832328853)) (lf 13624713411) (lf 136355080093924) (lf 981880385204600878)) (node (node (lf 88253503491431971867082756) (lf 7674539171474529533974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130305886822541) (lf 2072789) (lf 9298077834343338311710))) (node (node (node (lf 756688309946728580) (lf 9298086856935755857978) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 105015240155279) (lf 7674692308155511570480) (lf 105015240155279) (lf 105015240155279)) (lf 103972048106303450790821912) (lf 3211553)) (node (node (lf 1237015) (lf 1135023662652325972) (lf 1237015) (lf 1237015)) (lf 33539064504365) (lf 140202699579551) (lf 3424613)) (node (node (lf 18144022454295) (lf 7674566188674247294990) (lf 18144022454295) (lf 18144022454295)) (lf 98531217785703672605851654) (lf 1958091) (lf 8926396480)) (node (node (lf 127005338427555) (lf 8191201127926667378710) (lf 127005338427555) (lf 127005338427555)) (lf 122609573945543) (lf 1024123) (lf 837764092986343468)))) (node (node (node (node (lf 1138821) (lf 9298086850338686091310) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 6789140497428692369440) (lf 12416524453) (lf 12416524453)) (lf 14027440272) (lf 1024113)) (node (node (lf 13758734477) (lf 1117009263874179136) (lf 13758734477) (lf 13758734477)) (node (lf 3959857203) (lf 8117540273311982485564) (lf 3959857203) (lf 3959857203)) (lf 6241869909) (lf 3309881)) (node (node (lf 5972959257) (lf 846753702403866636) (lf 5972959257) (lf 5972959257)) (lf 69823350956063) (lf 811075) (lf 3252619)) (node (node (lf 88521357615247) (lf 8191291195521168441358) (lf 88521357615247) (lf 88521357615247)) (lf 7047159881) (lf 7584210991) (lf 138547391594608))) (node (node (node (lf 565253) (lf 954862082686713908) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 7305766425083811184672) (lf 12550758539) (lf 12550758539)) (lf 14564368581) (lf 3227913)) (node (node (lf 5435957263) (lf 138546787516480) (lf 5435957263) (lf 5435957263)) (node (lf 12752191654) (lf 8560280156475442823248) (lf 12752191654) (lf 12752191654)) (lf 16980353237) (lf 3211591)) (node (node (lf 14698143899) (lf 990895278759051324) (lf 14698143899) (lf 14698143899)) (lf 4362592289) (lf 130857454854310) (lf 963857190602063902)) (node (node (lf 8191210140077751713934) (lf 6936768486617095995412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535388872717) (lf 974947) (lf 9297969747952281223198))) (node (node (node (lf 335889) (lf 1026919678603984948) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 8117396144929766834212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122609976533143) (lf 3293461)) (node (node (lf 14027202705) (lf 963883577471844430) (lf 14027202705) (lf 14027202705)) (lf 105016045559979) (lf 52232909873183) (lf 3490135)) (node (node (lf 10805747853) (lf 7231799294908138962958) (lf 10805747853) (lf 10805747853)) (lf 97926090784102505085681668) (lf 893027) (lf 837768495663366196)) (node (node (lf 6641602578041397330052) (lf 6936696430122569564182) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854109071898132620) (lf 1745077) (lf 9298113863140357341214))) (node (node (node (lf 1812062219) (lf 1026922977138868282) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 8560145030894435418160) (lf 131404458745999) (lf 131404458745999)) (lf 136354006220952) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 1135024762163953750) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311925) (lf 778333) (lf 3178857)) (node (node (lf 18144022421519) (lf 7305658328797149446158) (lf 18144022421519) (lf 18144022421519)) (lf 118211393151171) (lf 7584194661) (lf 136348502523968)) (node (node (lf 1384489) (lf 8560226081394077073430) (lf 1384489) (lf 1384489)) (lf 122609439662223) (lf 2072701) (lf 1116987273641459756)))) (node (node (node (node (lf 1138823) (lf 981880383795314734) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 7010555469509138186272) (lf 15637881001) (lf 15637881001)) (lf 6107619411) (lf 991297)) (node (node (lf 81604190059559036492267526) (lf 1135024762163740736) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 8117540274411494113342) (lf 33538930286629) (lf 33538930286629)) (lf 68725718605909) (lf 3440955)) (node (node (lf 12416393367) (lf 846759199962005526) (lf 12416393367) (lf 12416393367)) (lf 17114325179) (lf 13134568226422340206628) (lf 3375485)) (node (node (lf 105014166282391) (lf 8560289127390813863950) (lf 105014166282391) (lf 105014166282391)) (lf 5302214723) (lf 17114718439) (lf 1144050653720461432))) (node (node (node (lf 1613957) (lf 1035926877187342388) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 7969930276531855818784) (lf 26941055082509) (lf 26941055082509)) (lf 14295802005) (lf 3457291)) (node (node (lf 3288604689) (lf 1144052852273938496) (lf 3288604689) (lf 3288604689)) (lf 66524816023605) (lf 6376087639) (lf 3375437)) (node (node (lf 14698373275) (lf 6936615359831718608908) (lf 14698373275) (lf 14698373275)) (lf 35738221944865) (lf 62129454243941) (lf 94566926385196)) (node (node (lf 10805829785) (lf 7674674278363839266836) (lf 10805829785) (lf 10805829785)) (lf 114912724082829) (lf 811059) (lf 9297996769550045495326))) (node (node (node (lf 598057) (lf 918836583665762362) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 8560280132286187012132) (lf 34637904994343) (lf 34637904994343)) (lf 999917878962077846) (lf 3227927)) (node (node (lf 1812127763) (lf 1117005965339525198) (lf 1812127763) (lf 1812127763)) (lf 104466222637210) (lf 69825364418591) (lf 3440987)) (node (node (lf 14832279693) (lf 8559964868217642598414) (lf 14832279693) (lf 14832279693)) (lf 125907840311491) (lf 909387) (lf 954865384510095418)) (node (node (lf 1368103) (lf 8117288050842128351254) (lf 1368103) (lf 1368103)) (lf 52232238784583) (lf 2039929) (lf 1134993975838375966))) (node (node (node (lf 11476770955) (lf 927853678659469376) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 8117540266714912718896) (lf 26941189365801) (lf 26941189365801)) (lf 104576584825608357357961242) (lf 3227943)) (node (node (lf 14429642899) (lf 1144034160576168026) (lf 14429642899) (lf 14429642899)) (lf 12685107373) (lf 761945) (lf 3359083)) (node (node (lf 52229017165839) (lf 8117360104038119899150) (lf 52229017165839) (lf 52229017165839)) (lf 1035941177349128326) (lf 8389501029) (lf 1117004866700378188)) (node (node (lf 7046766631) (lf 6493974574551758274586) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125297806) (lf 115457101795695841518534718) (lf 9298113870836938735660)))) (node (node (node (node (lf 1335443) (lf 1135002771931398190) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 8191147090228696973344) (lf 3959808043) (lf 3959808043)) (lf 51133264076821) (lf 3227907)) (node (node (lf 7600770206283894702214) (lf 1144034160575987776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363464594523139899412) (lf 8191291225207982391364) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8389369933) (lf 3350935)) (node (node (lf 12416458905) (lf 846767996055027750) (lf 12416458905) (lf 12416458905)) (lf 12819226783) (lf 15369543845) (lf 3408255)) (node (node (lf 122606218076311) (lf 5903651739295679725588) (lf 122606218076311) (lf 122606218076311)) (lf 13893214411) (lf 17114718383) (lf 783713200876404766))) (node (node (node (lf 581639) (lf 1144013269854847028) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 8117540257918819696672) (lf 95119232770189) (lf 95119232770189)) (lf 52232641372183) (lf 3260685)) (node (node (lf 10805715087) (lf 954875278705459276) (lf 10805715087) (lf 10805715087)) (lf 16711622825) (lf 6376054863) (lf 3440975)) (node (node (lf 10805797005) (lf 7674584201973245181964) (lf 10805797005) (lf 10805797005)) (lf 4362543137) (lf 108807751456828358694338600) (lf 837765197128482862)) (node (node (lf 11208532131) (lf 8117540251321749930004) (lf 11208532131) (lf 11208532131)) (lf 130306960662733) (lf 2040037) (lf 1134993975837982750))) (node (node (node (lf 1384581) (lf 1116994970222854202) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 8560280133385698639910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 66526426882133) (lf 3277083)) (node (node (lf 10182981044251920580612) (lf 981901274516242516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1548349) (lf 122610245034143) (lf 3318163)) (node (node (lf 990895282853200020) (lf 8117261024846317568014) (lf 990895282853200020) (lf 990895282853200020)) (lf 1026937276964839556) (lf 109412288176133264657432618) (lf 116557158711360)) (node (node (lf 10847144904496058220550) (lf 8117360108436166410262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 100949364644900102929465414) (lf 16712016089) (lf 9297942734051098345516))) (node (node (node (lf 13624270987) (lf 1117004865827602496) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 8117414170323392626744) (lf 62126769446959) (lf 62126769446959)) (lf 122610379350171) (lf 3375405)) (node (node (lf 1677910037) (lf 1144039658134306916) (lf 1677910037) (lf 1677910037)) (lf 16980091053) (lf 761889) (lf 3285391)) (node (node (lf 52228882915351) (lf 8117414147233648443406) (lf 52228882915351) (lf 52228882915351)) (lf 5436416071) (lf 15906676941) (lf 1117010364258517078)) (node (node (lf 3825606697) (lf 7674638252865355120666) (lf 3825606697) (lf 3825606697)) (lf 62127843434573) (lf 17114579134) (lf 1116987273641852972))))))
set_option maxRecDepth 524288 in
private def p16443 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18ce367863288bf105c22f8710965b165c299852d04161532555c45d15552cae1a7869f00b12ca631286328e230d343884b2780f60272589c12308e12c4611282da9603110436686d68cf719ec3154af184560b52572c07b014914562bc85148e23125438886b095c72b942f34ae18bee190a561c07b013d1b8e24883950dc5128e2518482957f167c2fd471989221c6255ac59f0c01238614782cc8deb0ff437a48218d821b623efc5830be91c7e224846e8e330e5423a4715882a1c4e1cc84748e23109436386d68e1f18ac33d82828a2b0d3428a470d843e0b32385c59d0bf51c2635f86cd08811c0e06080a28d1b086c36f40eb821a1a32074c0e901d6186c31046b1872a1ac2380c5ed16251bfe10e87de80ff010403f4551856a2c422a7c5510a9d149e2ea85268dfb07fc57046fb8bda2b0a37ac59115690bc617888208de717b455f46e780762382371c5eb16011ac62f58af0859317b416445158a16145206ec02b01b9072601681c8839700b40e541c7805a071a1aac02f06a90d460178350869f00bc1a74353805e0d4a044c0290111022e014808a810b00a404240878052021a046c029011903c601d80f081df00ec07740f3807603ca076c03b01d9038601580e0812f00e404b4099807202620eec03d03b9077e01e81de83b700f40ed41e1807a0782071c02b01c5037e01580de86cf00fc1b34369807e0da21b2c03f06c90db601f836c86d700fc1b5400d8dfe003233cc6ff0cf118fe37f863e8d4f1bfc358461d8e1e1872350c70f0d4d19de38786768caf1c3c32b46638d42198a367c6e30d9d1b7e38186fc80e31c0c03846d58e061c02363c7110d8d1aae38886e68d3f1a7c35546b58d3e1bd2352c69f0d691a1636f86f28cf71b7c34246738dbe19ea338c6df0ce117de38a85f68c6f1c54352461b8e26186a31ac7130ce516ee38685ba8c671c2c2dd462d8e1216ea2afc6fb0abd01c631b807080b318d402c462b8c660162311c62d00b118863158058801b1884006461f8c46003230ec61f001917de30e800c8be31c7c38c86d508f90b162f682c4859b17b416642c78bda0b1a165c5ed0595179e2f385f08bd317a42fb44798bd611e223ec5eb08f911d62f5847488ef17ac23b447b8bd611ea28bc50b0a2d27f602089fc95bf00cc5714ab9808e2b7a0f6c04503d90de6023837886ef011c1bb4375808e0dd21bdc04706f5074601a81d08143010405040a58082029207dc04301f5028e02080a2813b010404e409f8082027a048c0310121039601980e4839f00d40e741d5806a07520e9c03503a50d6e01b835a86b300dc1ac435d806e0d721afc03706bd285601b8ab88fbf0bac3ef46f98df2157a3efc127159e2ada30dc61b001901fe04e807d00fe15b219fc33f0fbe202c13e87f08fbf09fc14087de867f22bc40f827910010cf619f8a23067a285219fc33f068229824fec07f013d08ee2bd81c5047527e618a8af493a30e4c1fe83e092cb25944e8817b13f11a4e4fe89d702f625aa314c6290d252aee1cc8aba957f087c55f423d847a15b2360c7030d812bae10f828f15d60b12592c6810d312b3656685ba96472b9c1d946e98e061ba2317c70f0c5e016238dc6e70e221c6a590c11700cd194e38986528e0b1c6438285ba963f20843f382e90fc5208617582f31041192e38a864a91c3034c07748c39186123c24888c09187230c24d88e0856b010c02282b48e0f1c4438385ba8c831c4c320463b8e2a18ea58ec1210196019a58dc0cd00cd2c6601d865501dd2c5e1a48424962b048c0334b1385921a7423e4b11856a0abc06d811701f52c3e24385670c012c361118024961703342074abd825a0bdc55e431b8b3e0c6a34ec69d0d421b72584c5970bf91b3638886cc960f033c0334b058d421a7241dc8530c3220ea575c55f15d61a62581c595012a09e412f471795921c5a580c417096e11d238ec5ed024e12f423c46bb819e1042335c71d0d75149e1b185268c6319ac318805895ff15ac2444afd8cd21a2e387868a8df31be438c86bc8d1f1b7c3474443882e110a314c6290cfd1bf637e855e87ef026c1fb4289825a0a2257dc587011e0942369c71d0da52be617d8af78b0612c42fa4289862a0b5a143c28900c60a1a26dc13909b52bd607c82b48a5314342944ad9873e2b6218dc31b0bf91bde19085fc8db718a437b855e8c4b189436d4af38e321b5226dc4db09151ae638186b895b3161c56c4af1882a125423a468381f20ac2313c6270d051bb638886ec95df031c1454aed8abe1b64575c7030df92ba6209844095cf1b4c38e86b695cb1b4c38e87168d031c0c3404ae381b20392570c32705711a3615d80590d1a18c637f863095bf0d141bb4add806a08140df81d295b700cc08d806695b308942b64ad7808a08240334ad587ce103a569c04700cd2b462d385ab147919be38a866e8d5b1c4c35646958d2a1c643304acf8bce1a4c34d86290c4a1c5c36d84790aa617c20c4c311012a06222a7c54f0aaa16ec1628acd8e0e1c4434b4acb80c211aa564c71d0d251466285857b0a311b163698415069a18a43628424958f195c3878644958b0e8c2444ac3824e0b32560c7190d292afe14782c48a33071428c4abd844a0b6255dc5eb082a125c23a4ab9868a16fc2e0835c956f17ac09382c8956b12fc1c9836307bd) (q (ReplayFast.packedGroup 6 0x21a25c2c3bb086a0d62400c0ab10012e0e07f8b8181a603b2326c64d01bd2dfe05e8073013910b608e842d08e12df603980a096f7018c03082c0905f20bc41a834d10551a1e564868696f304040774b7782460b02387c0b70e1d2dd6342862a884f18642134b4d81920ef420846d181922d32163c6dd160a0b1a353c59d09d21802233c381068610841b484670d4e1b425b9c119089a11b25b8c34506b92b7e0898ade96df06fc0e74531840e08542984441882e1102406c407080620325b6c41708f92dae1d1848296d3083c0ea4b67803e074a293c50d0a4d28c608a80fa89b728645188327144904e626d81390ad60b7222bc0f908ad18b636f862c96cb08440ea4b638d820f7a3fdc1270dc11fde10e82c48feb03340dd42bd857a0ac21fcc32301f509c613887f509261fda138c48f093a1fea114c4090822030c1fc41c78536071a046c39f0b4202320f3c22903ce166c13845638232113407d43d38ac2159c1e643cb87a6158c1e5464f85721a3c3274b6187d2102a000c001010d2d7e01480b50c412d762b2856b079d2d6e15080e496b31a9432e4b4f8b2e18022a5c54b00ca11ba5a6c3c108212d26064840e876f0edc20845b180ca16c25a3c0ed0016076a59dc12f0909128e1d184a2963f167c58bc3250c012b362b08567079d02362c3808c9353018c207490b819e103a1e1c59b03d614ba1dbc3b7078615b247bc5c108d523761f480a08e4702f439148db81a6037a45fc0d501bd21a637386550c96037a424c1cb0cdb077c31a866c908719c43274829837a077a301c6030c89200e03980bd013d137e1d284df091520060b781010c7e035c322865701dd1fa601b80668fc314741af4769907a1fc4173886085c720a417187e48ecb0bb417087e88e4701cc04846ff893a124c46e44418ba2118425b84408def2b3437946d381ae03b231fc06f0131180e32b80ec8a8700ac017802d1351145e31586850a85074612081d085e32c7c17882e505de1f82164c311043e062434a82c880e301c425585170aaf182c30188ae8a2f01c425587fd08eb145c458439d817e028a038c0710ffa0e7444c44438c961952213c60b0c2e242a1cec60b11ed0a4618b863f0cc501c624682910aae12bc25884750522155c0388127096212bc2e2844280e30a4425884af00e20e742ab80710da60a4425884af0aae01c436e8b050b8a110c2de85c90dc2214c4248465084d1b8614782e1058d110e43485bd08851b4e18583070316200a2d8c06105151576189822b05b9155e3fe829100e212c4257839d8b8a182c1ce450988c21174472447981b603ea148c071091a142423c829110ea049c183871d08ee15742ab83990b6216e420b82cd11b223bc58284e30e4617a4486429180e211e4148860b12190a46038847903660c5c33d86d3067e0a1c40f830b142e0554148450980e2182c28446d384562d3c578467b844a0bdc16a450980e2145c28480710ffa1b74582818b0c2621d440f8093051e173c42a4663862e17f231fc56905b9142603885090a2f184c486450980e21ff431f84730966059428b84eb073e167446d8071091a17f418185090c26239a284c6d30dc21b7458286d70d8e184c47788750366117459d850910020fec0478587162d145e03885170c7f049c2d9c61310e9145e27186dd0cc601c40c5861311b221d440f81b3031111e6309807188f201c445886050b7a22b2256c501076511e645780710c0622c223ac47510d22d2445f4475882a1ac45a38476888721cc232841510ca1c444374427882a210c388884e873b23a446588ff082a1c4423285bd12150a4e0e285168523050c16b428385d21bca038c0710ffa1234457885d0316202414184af11190a0e093841508ee1b745828093051e172441c418b8b3e1bda049c311043e1bea038c7fd00e22174093818b0bfa16742cf809283171ff442e812700e20c0c1908809043e024c2718895082e11d436e8b050df60a3c2e7883881271234441839908f21b6425686c116990236110856c80e31ff424687690eca223442e8415024e11dc36c86dd0d021b0433180710bfa16742cf888310120c4437f818a80e31234093888d082a11dc36986e10dba2c1433186d70d9a1b1c36c86c10d021d943b485ef08e60c0c19086ff10121fb410f8ab70df60ba42d982930522062c44184e3112a12cc22e83ab0b0e023c1cf8441084e109422180ff06920d0c06e83cd0c9219341fd861b0c7e14241ce809300e202c4046418b843e049c1cc8595012a2d0c0c483e5168a062c13080b906fe07cc14181010cf52d5e09382ca968f049c43247fd862e2d1c2fe45778aee15f43fe4b55882a11da5a9c2f505ad2d461cc859507c92d3e0a682dc969b220c43e89d110112d2e309880896930e5438e43f38b320fca5a3c56905ba053416a4475891a11d423b8395024e12b4432468d8b2a1a3216cc22f05b12d1604a859504bd18c631881b493a302542ca89d091b7105c20a88da96870e6404a859507c12d0656782c6967f0e7c2754a79850e09e453c49f380c210424cac9f302de265259ec3a316652cee171821d05912ce6090846e966f0e8c254848880fb01f405243f386e60fca59ac5970bf52cce2c3808f079d2c5e58b83cc96630d842994b2f868a0dd2367c57908ba104c24d86c9869a10941d986b90d91) (ReplayFast.packedGroup 6 0x15065ba854089bf0e9426e8482863f0fec59e427390e2186442d41e3825e137a0e1c3230bfd06b60e182b2813703e4272809b063e06b413985a103c6114c09080668b430c7c57a42738136168406680cb04e5195e32b8677168d305603580969827062c1454c11818e0a32594c5eb0dc6105c5944c0f882e131c38946df872a1b7a59ec4a916790c2e2b8830a852715ec14943b38af20eca606c1ef03b922c630286150c2e22c20dcc5850371302e24e888095ff129c5e843b3869a0eca3d3c7a709522bfa1d9c3fd07650b1610f82c4897712ec47a4c09837e0d3a45cc403080e22e2420c4071081301e1ff88cc980b1714450445986e61162266c593099a17a25fbcbf717cd2ff610f8717858a1c5c2f34aff97fa04ca564c40f15991a1e30d8be2853f0c4437941c5851e08740e282cb0d0e0a7a1fbc2fb15fd09ce1fb856b04e51b9656486e4961f12ac2708b0e98070c8c5f7465987321962600c5fd0bfe2ffe2ce84ea96d712a45b54135826a0ea42454bfd8ad22bea5e8c3a317a12fae2548bea97f702fc04f4bf989b22afa5fbc56717e92c3e0978b0e97eb13642454bed97a2159c5f34aff826e12ac57f82da972713745c94a1782262fb24edca1713b605bc4b949d9860e27623efc4a70fbd0a2617d828896a704b45a9460189c218025f9c4d90bfd2fc626e870a979b0c8c5e64bef89ce17fa17ac2f506ad2f9e26c85fa97cb0c8c2fe455b958217b4170828f060e156c382455d825a157258cc4e1025e2f9a58bc69d16a928ce4c289e902de28ca300c3230c010be617c82d495e30c8c341431385f60c4a388c48f0e212a162cb852c948b17dc07f8b189457167c2738b1693cf0c7455e471189721c5233cc4150e21156e2ad85b7058919662ca86de83b7076c33c86588f3b1e7413c87a493cb0c5c2ff482587fe20924ecc1271302275634e86e093770ffc1d9466386ba0f2a1e1c663078526d65f289808ab3156438342cd8bda1b5c36e8707160a156c1664981892a2792462c981136a26ea402ca4512da06144ec47a7806a00c4125430b8ae615bc462430586161edc18287a68277008409d430b860e0c2c402428580ca018414249cf818e02424dcc213050925a64ea818512d1258e4b189cf030a28aa4c0c9bb083e108c542494d9302279c0bb894c930305cc0b78980936b26d420e89b8920f05dc4a5453b8a76241a514c3b9078e15b24f2c415072a11ea1e4c5610ace0f224bfc97f145205bc4f2431386262bc21a3c34706b12f3e0b38a1c8b330e342cc4371823a0392023c04706e20092176c2ed179d2a2e34189f9041207b2543c11901f526ee54589bb08422a1a1fbc5a107ed0c66115831905b92fb606c80fa874f0e9c2414beb8746023c5d3c58707a1198e10b854c84370bb413c821b04750d5e331856906ad0b5611282d496631b04340858f012a2d1413085ab03ae2cc41f147f7851e0b9c3fb40e9807603a2294c50d0a510ede0808ba6869703241db42a3820e0d2a08dc11b0545180e0bd860288cf042c233463f808618fa06ec10901b92e3e0828b8e811302bc0444be9820e037a0e3c1fb038d155e303855680e312d403849d1898627421a7c211069d2d6e08d8b5a8a4f16442934b1185f22c420e8c20d03a115de2b885768dcf03fc3734b7d817a2df2586c3230d4d0d5e18b82d48267023c1d1848907a215b4099813506ae2c325a1c4cf168506e617f85f4836f06e40db806697cf0e8c254848697cb1a741654b4f89ce2d3a58ac21316292f8e1c580bb0c412f860de81c897bf14ac1bb4bdd81860fac0d1c1a315850d3e28e81d2800700bc350862f00060d3a2a3cb2d0a8d09362b0856904992f0e0648bc2979703245e54083842a2c1a040c083010215b25edc3bb08522f125ecc0cd08212f5e0668162970b0d145c24b1b8186102a31fc11516350c962cf83250bf90ece1c983b28c0718fc06b860284bf163c12f4b53862a2d4a5eac5bd0b9220ea5e9c0bf15852f4626c8482979f07145244bcd89c217fa5c0c0d317012eae1c2834307ae2eaa46dc0ff11b52f2e1de80908b332dd429f437986ea16641bc4bc980d602a4043436587ae0d92078c0d101e10fbe1f781991005094e35280588497092c2b28252869701ac028863b0c96021c1a580de978f0fa42074b9782422e5a5e2c34506b12f0e1de840a978304842354bbf80da021a5dec4e317250d961bf83649777085c0334bb9894a12225dbc121017e06ea5dac12103752e0607f8b809767063423c4bb180d602a404c4baf87d62eb6061840e9703037c324865317012bf60da8afd05752eae21f8364974708445694019802200640334017801e005c033419f833e2e8a5d4c3b1010d2e9e01d81670c611bae066840a8a531c143758528974b0f9c2248374878b0f14214835885470a8c0724b7982e62de22ccc5990a5d01e608388be80ef01dc03c856c9747112c5cc4ba18232112c235435b8a3a0d6a5cfc25d012d2dbe1028b6e973b018c048801d06b118fe0bd863e97370684593408980d60ebc0444b99823211e25cbc031018a019a5cac6370d5d2e4e2ce860097230b8418286f29187138c38548bd9722230c24e849f11792e4624988c2971f10f407740dd81aa0a6c06e4b8d8a362b725c5c119089603ea5c4c67303bd2e1e0f881bd039521a607f80d302fe))) (q (q (ReplayFast.packedGroup 6 0x9c2b5449187b62c2419182fb0b7a0b7c2e2801509222fc41ba8b2c892311d41ed8b0906062cd425a84eb09220b142bb449187b6171401880370b060e7c59683e7079911d623a8758858b0b143a987330efe1e0c3bb828f024e105c24882c6858b152416286170eb50b1610f8395058a16e41478701024e1ca2162c2c50d3a1c642da8395094e124438e872e8aef171426287490e9a1cf439f87450e8e1d0c285828f094d15ae30b87408acb1714013c0270e621d8c3bc8af30f01009e28a8549004e185c3ae45498c2e1d82013c027036219840d987248a67171426280270e9a1c9c3c387590ef61ccc0d887828a5b18543b6452186220c1c3a044a78ba22ca21edc5210b7a129a0ebc1d715ce1c421ebc3db1312262c1eb89868a43182c290423b8af608ea290c6070ecd0ade1cc8aed0e2100ce02f805d058200cc01b87590eaa1d3c15b8756849f0a2c12744c5898a181c262860b0ecd145630b872a8a130ebc5e444e5941e0a7451144c58316131223bc127058f0b1c23b44c589ca16f426244e58f32183c3ca44c58316129e3cb86170ee90ade15b88c488eb185c3aa42d78afa0b5a11dc50b0db619fc11d41c781862d8206ec1c7108603721edc3db153e0f6454d43db87ba0f6c54c41db88462e02027c1bd009e2e22076c1db01d90f9606083e488cf085c3f44463842e2b6a22cc6730c8d111e08a8bb2888b12643e54427892a12843e844198dfe238c24788f0880b04742374401846e021603680b301090ae608481fb05360ae21f2c26717350dce0cd8b268633049c25e849316810b5e10e871683d311d416b861303d10c5614986e50fed0bce10581ec85af183c45b41d98c2a076216ac0630a910af614c829b14a508be11785070a0a2aa215ac6170c3203a2117ca3f0a0228e2116c0b10137041c0da400f8136003c11742299426287411b893c81370a2404d4225900e09f43f5409b8aae026c09c8225051222da112c09b02720a240f4c6191219026e09c8613013506be01181e906ed04e618a8bee8137170418a8893027206bc55d8315001e0ad404d41af862a2fbc30980f9057a20fc0d7800f0272227c15a82251112026e04d812d04590896480857d157a1fca0d7c2df05e60b543f9400f825a003a0d5c32f14d5003e02e805b0062003c009803713f20c543418209027203e421c831905ae0b740f681ab05be15942b4856b044a2d3c4dc82fb16a6055416083d10b8216fc45e82290142103c0d783e508920dcc20083f314ee140453a44018aae1dd21f2c5d700b626e4290852d0a6a178c1b983e5067e15dc1f9875f0eb614543b143f384f20a043a543e5806600dc53b8a731366119c53843738e6a1cec3048736845313941b9822907e506ae02d800f03560f92117c9f9062a1a0c10482b501f22d4c0968b7b06320b7411681b7045e0f9605081a681c300d45d1400b81c2002c0e5422d81f2139418a822d08b22a2a1d9c4c50fae0e6e2de839a81332b8404c439b8c0a03a21cbc7bb0c261f5a130c43315bd06ae27281aa83b3181c30c88b481d3142447980e910e622b41fb890881d303a421341d789360eca074c5e70c521f5412a80e91186235c04a839681d30e6c34b86cd0d321b0434086290faa0c4410f850911e61e2c3c488ed09822fc446b8595012a2d144e88261118e075c07489030b2e14cc1b083e307f622b45818b3d0ffd03a60f980950b2a17541b181d901d10e6e4568b9110a6172448443978faa14244798bf111ae130c26c8be7094e159c463840917ea0ff4572898e81d3130c1f183e5080210141cd839701d2111c222841908c61a1a253c50911e62fb4253885a8c5314245e688f28a131424213c42711591426314885b0a1221cc60388e510b6171447d848f183212b2314c5c710b5142642d85c70a11086e5c88629043514264568c1911ca142446386b10dba2c1442d818b103a2e445e9450991ca10542478c1910b612c42e48853115a2f5453c871311da11a42848a8f05fe275460b8477024e1f524eac7ff043a214c14786dd160a2e445ab881d064a1f52389c415091e139c27187d511ae049c18389d50e2529e64568abf103a2a4417f8a790ffd306625c84b711ae230c47649098c26242260bc4e709d223b460788d690b7216c4844c0795f2231a5cacb9506d10b6604e8b2705b1137e25284de97ab0b94170890917a717244294b75851e1c5a5a3c2e717a91c1e20a8706964b087c5a28b25156d2c8e26c8b6a845b08b416e4abb913e12e444448219042172455d86150c2e22ba57ac095101519662f6865888fb105c093847c8cb3133c09383990cb21a6436c868d8d1a024a0d8c311098606c4579c1b30cc106c61888127073219840d886990db22bd2346c5b908f906c60d880950b2a0e64188821f0bda142c34086c10cb21a345a28261168615bc0f984010e1d19860938399031219845798ac115eb11f42dc870c8d1b142c3464ae3831e2f4a55dc60d1041230660388c08d1b15ec3464659843e1962480cabb092e2b8a438c2cd08f91c6e2b7848f069a0e5435884071645179e0c5881c881b033c20645158942145438d85e69043170c2e488210c1e216e30988ac904322cc30c89088d9f112c23446b988061c444108b428a7314e429b89008b430ff41c986ce895b1ac436c86b9072a0d342bc84ad0cf1) (ReplayFast.packedGroup 6 0x996132828a8e9f058423f84e1176a056a0b0c16302c206ee0908193037509160b9899683db18344e441bf837e07b211ec24504791c7e10a80408e3b18543de41d383a6017a198c39f174d002619880088567170c56e82b28007000c38f45478a8e1c723a6c33b065a2a023a5c587079d1d265248a61053626ba3a3c40710891d1618b82b08e83100c416456f8ae215bc45247278e4e2862272c4e51342268c14b89a48e331d0438c89bd053629423a1c15d0486057a3a0c71905320a5c4d5456b8536038a29dc56b05ca209229cc5390a7623e239fc40711011cf64238851109a06dc4254739901e205440d81b7103109ce139886b10ce06dc436472f821a2bf238cca4d136e0a7453e4039807e00f401c896e82771c6409d471f8e72266c08189a28a9b100c4204547865a0cec54140658a9a151c032871e8e4f299c525873d14c500061d880008e3302dc397413b8e5e02ec059893a803b007409d427d8f3e09f43cd47178806101c43b421b86fe086a274cb7f09d22df2317c62f0e3205bc0bb89ec8c5f1c9c4b34285850a11ba05ecabf00e62c345bf40a1907a0a043f24073817a01cc0508802866f172c56e433392b605bc4e24331866629f419b8a62801328645128331144d000e08387168003000c000802f0c5e18f41d88ba900122caa000c63d00010cce199833b14cd14de41a8537106d1cf6199829705e220f2022c045040e019a272c4e505320a6c5084737943227fc0b389dc8b131cdc2c4473b82de277239ac60f0e691ce6084810701fe2732305c38506a50106020860a8e6f1cdc0b4816712891cde4cd817b12911cd630a87d88e6716944f1473192ea16944bd472f8e5e02c405c89408e5f24e405a8a188e5b101c20187c08e57298c1948a688e53259c2d2896c8db7186436d472793a6061451d472582de05cc4bc471d94ca0ca45374719931a13c44c74717821a04044ce4713808202f4033470794321694510470192c2272c0c28a1e8dff0eac5e444c5910e202c430889d098a1efa372c61910c11b7e2e386cd8c1e18643664225844a0a0413f87dc802f032400b45578c32155a36dc60f0f7d1b3630a88b28d8b183c19f4589928e267c0b7899880ef162403b46b192ba05bc4e345578c1e1dca050cb1f014107a62ab81e88d4f05dc0b789f4802f005c5e5464f81921042071c1090c9e038a34ec46f08e210e420d84438dce110c46d46878756106c5e2468390420982120c241139d19fe08c82388cc30efc4f9436b887a2e3c5ac836a800f09640034605891e181211fc59f0bf9073e20b8b01181d047e08f80cd05f9070611f81c1039d03d600d80f50139002e084829b0015195e0698b788c8f25644fb816f138518fe28685d508ba104c314c3630e0a1b2c574460d81ce1a4c0b3816f12bd182e06080668c1314745b24605897a049c58b8b568bcf011410580668aff1b144c04235846a15fa2dcc4070806218a2c8c5910b56169c505459193fe1694501457f94a208dc4a143158a6e0c522bec06508d5144e28983890a2d146e28d86d68943049424440fb81f6222c24c887881f7125c250887a81db0ef41ac4097977a1a9c07d400783e6195c3228097000a001c076457b823a10c4235439b8aae181c1cd407780ee02422bbc5eb0dbd15ae2b582ef05ca208a2b5c85705d220aa0dbc5d506c616442638399082e1c241ef4011802206da023c011008d1596008863e8a93004458a4133802204ca041c011010514ce0088b1c8a5b004456b423980222b4a012c0110049019e0088066846b08e411a893e83db167c2cb81ec8a43004458341cd877a2e740e6835e8a3717ac3834377823e0dda013c28f004d14561748b74898b0c4459244ad86221982253c48f0959071617381c484b7030c12d44918152305223ac57f0f4d11062b989ba87e7004410a8b1c87e320845c643ed8b7a03a20dec16912a903760de80dc87b70fc41f6856c86ef2dec0dd42fd80222eea176c16701dd0b161a1837d06a50b06107851b0a990afe10782a116ce2d6a12dc3e9013d095e15f82ae849f0d8c220421b870a0e3454e41d384b6096452d405f92ee25c412b898480bb030c46e405b820a03ba021c585006f092c12881c103a500d600880431641009e1748bfc8023009c3b3860f002100ce307860d01d100c60ba8183139500460088771004f184c00886190f1d005618b82ae80270c0c58440118b7a009c262805b00be0a2c00884c5006a004c1f9803105da208400a40318b8a18643c240158c321d42009c011006200d412586190e6d004617e85bd05f6004423a84ab0b7a00442f985c507b60bec02d8031006e00541918b0d0bfa2fbc207801307a615dc01386170435009e2968766802b004425882fb0b7a0f6c16f80150b3a230c38585fd0aee12d418182c4802b13142e285330a92005401385210a29005625c84bd0e59004e262805b006200d402f8569049d00462e3801300be131424881ed05f616f402e8471006615ac008801507b6230c1bb801300be13140f6805d058211441578af1096a0c0c2998565094d00461ed805f00ba0b0400882b307f20aba2b5c01300be13140f683db00ba0b040088bed179a03ec15944a78ad61d3210dc7870ea6086c39c449187b6165c17d85bd0b8a2cd458484b506060c8c23a849111862f9c2998027898a)) (q (ReplayFast.packedGroup 6 0x48c2be8003033e0a2c0b0801d0cc20534040856d0b7e06b4159824a803b16f400e80a1104216fc180835d066105862fe82d105a60284330856c81432f5c0b040098bbe002203ac707059e1cb2004c0030012052c2e0857d00ea00240dd808f18220c2a03ac003001206940dd81490b8215f4565814b00ea16f405085f9056212042f081bf0516098c123856c837f1c1c122828d093d02860018acb00ea05242be85fd0b3e2bbc12681bf0aa100260d281bb0006067c11e83cb03da17e42e0857d15960a042de816308fe13ac17b801d104216fc2f0800900f60f9404e8707011a075428380a0801317842df8821159615f41fa8a1506f20f341328add0b0e0cf43938719001208d43f142f78b7a0c6c56c8497164e1c1c19e82f70db61b1439d433d8e0e1b6c167c5ab0e6216940b789e28503053416883cf0e96160c4108300847b1704565823d0e9e08f42e081bb0ece058a11ec2810bf2000c16882b1090220842de8301047a000c0dd85c10562137423f81a515962b0c2de819f048a127c38384fd0e0e0bdc1a0873b0db50ac62e08acb0afa16f46098248850306940dd8003180217f423f859f0b7a17042be8acb05161c1c122849f0bc2136c2d28546834b0a040018325037606940a5808f050e0c2a0d2c2810006067c0d285fd159a0f4c21482b108d50a3619c833c85030c9427085c10afa2b2c14585bd049107b660085fd08fe2b320ddc0030b822b2c0dd40198e5228d41ec8a3c8007000c22284690afa2b2c00c8ba1081e11ac5e08b0d17e20fac08e82cf0b7a2d341e0808f051a1b6c2c48647037a07b4138842305021016448849311150b3e2228469159600642078b0d17e23004235811d1782056c1f58ba100060e7c2ce815d077e15b416782190b7a15f425a8c1302ba12340ad830317e22c3436d861910420b7c32380770b4610140938ab70d362b3c3128b5511211016419851511390f2e1d18b3e8033062c00c40658b7a1b6a00cc445159615f4145854d176a11a42de806509d20062032c54d088a2b2c5da8003079612a4001844508d216f42be8acb051615345da84eb0b3a019404e801b150e1b6c2ef840480cb0e7c565857d05162ed41fa867f00c91536222832308d60464158c12305610f2e1e5857b02b90a662e38734852f0a644d68297134d0c5645588a5062a20f224bc59d06362b64143415f892e057a257c58704a1125e0ae808f060101de30788608007111423484450afa2b2c60985bd088a0ccc0018445092e01dc26e8acb08222ed42be874f1006006600c806480ef2b2c2088bb5096622f40af8a1700ed125e2228333088a13845e080030ece057a124c4b3049111162e086de80ef01dc36d426784ce1c0a202c7070b22059c20285ab0e65101638387370b4e1a4a032c1a70db5000e001840500c90a161918b0880cb01940018469095e1112032c00300ca2ce43a1818b050901962228003092e2ce42e280650615125e4f9846e888b000c36644278f8e18443dc40fb81f62244440849511390cce08e846a8617091427f870684ff07fc31840038006047447b4249917a0916185875c83db2594199816902ce253a0d3c6470eea1d5c3ac86b082ab1c1c2c8816905ed04ee2c881690e6101fe03f87cf088a1f0a03fc4270f8a109c24b87c680ef1d442d582451471000e2e0857d1596304c2e08acb0822069c03b8bf107aa15f412484b302aa17cc17f8159003204ec03f8003031607b413f875b04f909fe4ba89b113fe2774083860283db28643a6827c80ff16740c5807e800717040d3807707aa2b2c208857d0492055400c850702b21dd4306813b0e0e178c001818b0d4e09fc0f642498b7a09220f6c1ed12c109262e0807717e222f45658411034e2ed40ae82490a9a263451c876d141115362ef830b8b561d7a124c72316fe092411083da80ef1704565857d182617040d3807702aa13ac2048acb09560c2c2a685b88d271a4c2c845b98bbe1c1c3b885908617069c03b815509d612ac24682df061515360c580a286171cb420485df03160a4441085bf0e0e164440685b90a9a0c2c0b58169043e1bcc01386990e7e1a0413f825e80332e2c08c801880ef1704565857d178201dc3a1828c80ef16f42ef80768eeb16ac32340778b82069c5e0840915961c1c2c8815d100601dc3b8c2f70edb05a436d42f792ea169c4c84077900613ac396816b02d21db42fc818b101a163c16f88210b7e12242a6830b00ee22e41c882f70a1616e42f68aea8edb16ac4b941a78ec217042708325034e13a40ae87678b7a12ca0d3c7610b820c8c0d38763823211aa3b0c5c117811d7e2d28a7a8ebb29d42d38aae8eb71d5c3ac85ab0d611d660b481670b5625423abc5ab0e99191e323875702d2059c4a5475792c205ec4e5475193be2f3c500427d8c3209f23a6c9d312ce05ec4fd469382ce27ba23bc41708ed183620387b883db272c30189f6837b07b430681bd0d25074e2a2806680bf074c02f875114d91c1e56887068d4f101c3d0418393ae060c4b542459412059c4f54231893a123c44e419d8d4e09144ab40078206001a048c19d173101d603a8090835b06b4118472b8602028639387190c1e028226dc4db0e9a1caa3aaca9509da2a4a3a9c9fd09151d4612e8a5885331d2414e8299148d127e24f8c0b10f1127e24d849f1121) (ReplayFast.packedGroup 6 0x88e1188225047a088a135c21f012616dc2bb426981862b0a133c0f708a509961c9844107fe1adc33583e082ef09944b4817702e6254a132c995148107962cd81e4838300b40e040a189520282131c38106d5002e0fd800a84a3033c2a4424d85d60b5a00cc01905e21d94171424b84fa1e743dd4249856a1c743dd424784d60f6a0d7c1af048509161de8bc4848714ac179424181862f1a11ec2790ff100de2c38036846b146c38a41cf8732303c0e786d90a022d8a118c225113103ae47488cb01d623fa111c225102d086e2d8808283cb07942a2852e82c309745a840ad8bda0a3c37b4007815a001a019c6cd0065057e0af849d02c108664f987f482bf057c47341bf912e216417488308307060c0df82e505de1ea20f6c52d06f107660ec8a9683071eac3df82e90f6106060c081831465010e2e285c9008507664c98175147d06960ec81a4837f1edc17087ae837706fc11741a7834e06ea0e8c2010a2d06ee0dd84f309ea28fa0e0c1fd0a2500961118024837f13ec27f84f7146d069e27781a683772ac42828a4283530e642f884cc834f13dc27f8a40834b22c4074419d846210120c0c18102e205bc4c2418193d205d44aa416d823a10c42384033856a00cc4574169911a22841a6887c82c71ba428c4161891e23d20afc49311bd05761e783a10cc50566188831882ab098c134856c829b2b1c248414b86860df41b4413b8c321c5a040c127010104ce333822c81bb035c06e40fb929a258a075c4950afd037608082ec817b07c441440ab899e12b2051c1f117c102862c081328063276c018894b02e2258203fc0391026124c408407390422b7a032c5bd03d100e6247849d1031009e137826b1451007e05580b1126d00760618b2680330bc43b4400980e6221a001c003023a10cc235400380061c2c00e814d003a00240328119000603742ff83f900420f1400f80910606062c5be81ad166a0dec246845b0bae17ec2df85670916177c41085bd0b8217842a689e5055a02f413a80c702b20744143828b03de023c01c807f0142006451e871915420ce441740198a86086c01380190146057a00cc019017205a40758a048033139400c882c804f058401340a1945a281c0b480a0817b1b6c383859102aa04ec2d4816880ff169438c873d0c2214da039c86705c2211a00ec15d02c600240a580650232000c00e85ff07f2024400d89cf16721d0a00ec009029609d4032811900062cd422d85ff0e162afc2fd807306060fe404880bd06f610342b085690ace006c24385f505b6177c15689cf048220842e085e104661d0c0cb807f030200742d280fb0eaa0cd40af8a8907b225f20afc15f05de14ea0afc8c110ce234c45d89d9108d052e03281190006052c0b68b3908da171c2ff80911042057a0b6c14b02c7019408c80030bfe1c2c2fd83f9004216fc2e0835d03760f220afc9e502bd052e0a5815d80ca0464237414b80ca000c2ff870b0bf602442b385bd090e177c2e081a4817b090c1434065817a019406e854d00061c2c0018b3502c611a42a585c70b96067205ec003157e05b4032c0030012019406e814b166a152c05e81a8829701942a6829908d1019600480030e162d24001870b001201cc06e8065034e052c0ae85ab0c5d01962a68064835b0f0420440dd8a9a00240628bb4803b16945468a571382297c06e8a0c8013002400e419d8c1e1cd429c819c835305742d3819d833a20120b1c267156a1c0a0a6c42b08d1028e2d283390031002641080088103105416340098012000c0d6400980061c2c2e08bc1157e17fc051800902b601d60d08ae48013000c2fd80a300ea170438581a9178200241dd81628013000c2fd85690ac2028c12885bd0e1617045e08abf001215f423581230c3202042df81d481031cac3a086c50101002603a80030bf615a42b080a304a216f42ff85c10e1606a40048bc1157e0c7436d86c502b9028e001870b0bf6170403a81a9029a2b2c3858abf0386028a0d4c5670ac206ec1e6414d80061c2c2e081bb029905760ae8700829b000c2ff85c1001217ec03a8bc1159a06a40a681a683772b2c20741a9800617fc2e0800900ea17ec566814d0351002608c83f9004200220d4c0030b822f040d4806480eb000c03a81ad957e05b62e085b108d50576392890713c101d62ef85bd0ec2000c0ae85c10bf615a42b0816d029a09440d68003157e1c2c57285ff0b7e02442be84090966075409b80750bc21caa0d6c70b025e06920b6c0030b821c2c20482450c32127a0b4c16d02d2265a0aec761000617ec2b3848b0b7a1704259815c834b10241244181834a282455681811319069607d86110e721cf41398b91043e1a643408b4511a6233424a88ba80ff01fc0138161154a2ab41ee898c8143009c05083d70c221f1c3e7834d0fa502862628571014105861ff8426804f1f043d187ad0f661f242b9802681431efc3d887ab004e1e7a001c0a10666000a050c4330005020614b8748803b1b7c2344003800611a42e380030d9900262df835c80071784001801d0012052404082a50bbe000c5a484dd0b3a17f4181864f0b7a0f9c54285bf0b820d2c10c82d3011e18642b780a10c1e0c5403b40a184e21f8c3f385150fe102065a4859d104217041a5857d038100760c580090b822b2c207859d09ba2c34208839f08d6)))) (q (q (q (ReplayFast.packedGroup 6 0x249c41080111236106c34189150a221434285892301ee172c07f891f055e077c33a864b0c6e01e416289191252113404840ff855a2b74492891d065215aa07bc1f5040607ec48f893307e2247206dc1650022246c20d8683122a0464288850f0a1a142c15482ab124a247c02981df0cea19dc32586370c8a01e45f4835312320014028819b173e2442029c1ef03e6248414c804d8a0e24aa008c41b00221a7c029401188361a0c48a865100aa246402680db031a158c49484470872143c286801106fa2e5202ac00d117d014e008804d885e249a025c8bf12310126287850d08721134494838306d1006e0f981f71242099449940118a1e142c1aa860b07562f64495400d8a221434029800d1236041c087810d020224544968923122e0aac130891f0cda1444285801a801b013402985110a1a0034496810b020a044448a8917124604f406c82ab1232247c0ef86750c76004200dc295054203da008c151029e24bc487806d1752249c21b811a801b012c02480530a22143c286801b122e03fc48a800d123e077c33a813d03210036008801b122e040c49180ff122a013402580490a22143c28582a7124a054409e814f125e2464487817d01ae01b430d800d0c72197c5d480870252249c24c849508621f3c2e287cc8023006c48b81031246015448f82090021015607f89150096012402985110a1e14340ef86750cee191402a8911031e064648c80d70bee01b4084c14f121d015607f891500aa01bc07ec13d123103de0e5891c80ab0594026804b009214442878b9f0bee249406b81911231006e02680530a22143400d8165031a065c0ca8919124a24440378055123e077c22c8b9e80ab006c07c82ab1246042448a82610b9e2f0200dc04b0092014c288850f0a1a006c488805501a2036c06c8919122a01bc08485f7124619d415580f583be247a02ac05500a61444287850d1462158c21c892910420da4359867303be03d200dc05500a6143c28680bf003628c42b18439125220841b486b30ce60adc07ac91f0556248c13081091229006e02a805301fa1444287850d0042006c07b80f501b2027c12a891507aa042449182ab123e077433e86a506ce24a413e81ec856f144428681de856b107c46d42b186220e6426781270cb216d42d785b710e1019603281a4851717ac15b427f801a193211ec4cb08f9071620a821d051e071416586990d361ba43128519084611ea0ebc6190b7a1854447407780ee18642d9407780ee21720dcc4130a1a175431441698c2a20ea021c1b90b8e16f40ae8169111e18540214169808618540b44177898608f20b4c4b10b7a057443f84ab091a16f402185c51136101c45184a709e605da075c45307ce1152021c15d02d203ac60180eb02d2010c58681d7113208d61918b0e8087171c02141d782d216f42e3846904fe03ac4f3840910fa16f407481d7119e12dc22f85c511a9075e247846503ae12e41fe89350b921714427886f11d60a3c2e8823482d316f40d240eb81d606e4255815d113103ae2de824904fe123c2de80e908ca12f4075828b0562049c5aa815d082a1b5c36384250b8e17140b442b188ca1ed443284bd0cf2171443740eb87da03ac0928b1081d709fc1cd84650b8e0bfc57b85c505f20c5c075427f8b8e22340aec5bd0569010e58680431216171404784b10b0a0572021c08f09620bfc57d804313522d72050c33b04fd0096050802484a30284128411f8142047a0e9c0a103a5086e050821a854b0284233429981421482132c0a107e508c605082fc843302842314011814200420f3c0a1172d020e050808283c702843f441bf814214ca0c1c0a115b5019e050806682ef15e40f340a18142155c30c86150b7a1dba050c76b0c260ad42de8792806f0e7c2c3856c801308c400c82df058e1dcc004803703d21374050400983d200241d284dd091608c416382990012137c44882a503c6230c0df845d000613744f9812f08f2060c10c8177157e00720f1c00903d2230c1188299001207a426f84dd058e224415282b1037e0b5c26081e3030500261188299054a0ac4163840903d2002413284d9000606fc01985c11122127c22e8aa884cb00240f484830ace17ea004c40903d208c414c82a50012163415882c71102123425282cf0306130c01982d305a20d241328abf15e90b464488a9f069a0b4216bc003155606fa169c231058e07a42528891001200cc44084d9037e1684168c5bf11490b3e5e681e8858f08c414c8619054902862548beb006e128c1d3859d01420d72159c9d106221af4560870c85631cfc1708746854b215417088ae853308c437288748463184c1184297894a0a62118c23105d20a5c42e429989c22cea14bc23105d201da146c4a5094108c641e860f10aa08c441c4161843e0582145c4b10371079e20a83950d9100de59e808f1352242c23a803683430e2c088862a82570a845b7407b96b2037202ec1010da5011e03d83e900ba2ae412d8b2f034204ac0f3804685030f9c597427d842e08e20dec1bd05a225fa139c127099e0e64346426f81a6108c06f41618baa05820c4c21f0622062434a88e084bf087414782e70c0905861b1850d0bda105c1cc87050a5218b435e81610a9d089e22c8490804b089c012423d812a263a118c2e505de209a112c0950d021b045a185ab04bd) (ReplayFast.packedGroup 6 0x29c06580bf018a01644908911121e006c0ff81f9011201ac48f8923123a08cc30d812b01a62452029c04912560484354867300961a8c356802f0002245c0278929175624c40058bb4809f1a7c3548001122e00ec006850d047207bc02c80bb12420114106891f009e2472024c1210d5219cc025803508361a8c35686850a1a142c066806708e22f040f785d7087214fc0a58933009224a2025c50d070e0e141c4837d125a24ac499892902420334024c5e701c200f648f80bd123900d634f86510002245c01a88db122900d6351802f004f000448b803b0a22143c0a7813d121e246403680d70c35002e00089170076144428781930332246448880d70015005e0a8892e802313d4498400b80de186a002c21300690006008892d0002247c00281170016249c00b81ef03ee07cc499892103c6020c0134017809224540158005022e000448f803d002224b400685110a1e14340ef867d0c6a19cc3528017041e012c490803512560e2c5af862b121e029c05c80af0472246c4888929032a200c1ea8366806b033c01a404b800a005c10785110a1a000448f81df0c6a1994024891500560aa4492803d002224b40068be31256159401a891b0192030c196890f122205d411640178a221434000891f03be19d4337800b124e001408b8011125a142c48e80a30466012c1c5838f125624cc04182171242005c11b890e809714442868001123e077c2858005009219f435a8673122a00ac0058927022e00f4008892d001a18ac05382a51266176429f40498016249c0028001123e1444286850b01b210dc56f8b5b052a24740f88848801700141548925022e000448f8011125a1444287850d0a160e1c024891501b2002c0f881f703e62474499892116b6106c1a986a90ce6078412e871f12210126008892d070e001415489250002247c00685110a1a108402986a90d3e19cc32881df03c207cc12a825d12422444060837300950016000891f002224b4288850d124607d40ef86750c6e012448a8005124e01e61c38052800b248c000891f03ea144428681df0cea19bc0248915012224744108011125a19f435a80791266192c31d800d0c1214741a7823300460d741ad841b0756023c06f890f000a022a048c5110a160a6c0e54049802224b449185110a1a000448f81f503be19f435a8079126619d431d81130016249c4108adf086a24bc27c891b027a053c48c890f0052012410a82111242100448e40498a221434000891f03ea077c339803d002224b40338565014e0684495400b8a221434000891f03be19d431b8635007a0044496800d0a1e142c01783870c420d4c20e892f02a2055c48d80b1121d0006008892d0a1e142c15589230092106c0058437124e0e1c1a986a90d0a01e449983f10001015627c891a8003004449682ab1246012420d850b0a1e002c21b8927070e0d4c354868500f224cc31b86670d3e00bc08982ad124a003448e81fb0002246c19485e7014e01640da803f02f203fc494844f126100060068151029e24bc4878001014e179a005c049055a24941558923002224b400689151042015434486f10016249c03c89330416302448e829b05721bf4194892112360454065806680f3143428585dd04060e3c29f400b80220aac0248821122a106c491892d0a1e142c1c383530d521a7c33886510015015648a841b1246142c325866f0017002c19b891c80930ab449282ab12460044496800d0a1a142c02489330bba080c1c7853f0d6a1a4415d8329064e246c490811501960112029c50f0a1610841a9404980920ab449282ab12461444285882107e22b7c48e89150536072c337868906560ae2013c92b0196140c48d40118022009c48f8049855603dc4914027802207d40f881f71246247449985e10581004601380110ec5009e01385110a1a012448f81df0cfa1a94341850f0872112c07c844d126224a41b2836d12560f541ee8911100609a40ad40278a221434024891f03be19f4352850f004e10e4225844d126224a41b2836d12560f541ee8bad1221009e288850d0092247c0ef86750c9600f40088683122a00ac08c850f088e246406a85f700d201bc0368911121e02fc0ca809d02a62a1c49780550042108c493835908da1c4c013825680930044029891b1782014c48d82ad124a0aac49180110d06245408c807912420c9c02489330bbe11c203cc207037d01260158119009201e435980a70d1e019c15c8205123901e62268929007e0034024838304a5014e15689250d060aac41089230022245408c832901c602444938079089624c40bc809b0cca19a4356868b05722474024805280f30ca408c80ff00f211b2048c11901c603441558923055a249419480110d0624540158423125e036c07f872f0122175c01f8b73125103fe0b2816b08f22462048c0e3001a024431883891265038e05c80b712562484103829881b71a0c48a802b001a112c2268931125205e401f837d0c6202e4058892b0da2243a068c2ab12460ab449283290d06208400889150232142c07f80e3053624742df83f10a3e2dcc499892712520b1435186ad009211b2048c5e708da029c03cc5d70e5d0046217801080a7302449940118022246c20d8683122a0464288850d0a16249c03c82ab01b6247c02981df0cea192c31b8be9058a03442b1892880f3)) (q (ReplayFast.packedGroup 6 0x143c090804b1232035c005890f005202d403685f70c36192431c8023122202fc03381ef0072188c48a837f177e22fc34389288047000448b80d702f6008a01cc50f0a22000448b804b1232035c005890f005200ec03685f70cea24ac05a8035125a003403181ef0c46014c1c689328017002c0a78914801700d44968153125e000448b804b1232035c495803b001a1444287802b0072106c06f827f0c9201bc488805900162eda03cc001122e00ec006851101ae00ac287827f00de244406f86490d5a01a4286844310d205944988bfb07de013e1ea836d125100e600b892702a624bc0258039068e0d7c2e28489117900e60158017124e00d44968153125e079c0f780c500962464090892b0002245c01d800d0a1a142c1dc804f00f22f042388ac50892175c2de8419166607940e9853104e200e4499892104f6166203cc92b00b313b4498404f802e249c1e380c5009e000448b803b001a144406b802b0a1e09fc037891100d2110c434816502fa24c45fd809d048e2492027c4391781012e0a1892b09f624ba01ac5011255008e0578017124e000448b803b001a144428785f7003e19541ea83d901de24a421c8b2e803f144428780988037143c286843d06d1005e287850b0036005c496838700f20d4448a804f002e24b4285850f00360e1c1a9841d125e01e448a8001122e14340a3891901ae054448d80110046007c4944023971e2d64044401f8046006c00b892d00f22454287850b070e0d441d58353083a24bc0a8891b0022000448b81471232035c017803b001a14440e381ad1222102c487801f00de033c2fb861b1242190c3118639010a09dc24840238036005c4968079122a143c285838706a20eac1a9841d125e054448d80110002245c0a3891901ae14341ea82631252071c1f38911126210ec40040178036143c2858023125600d448d801706a20eac5ec4017804624ac01a891b0242033403381ef002e24541c4837d009624cc4948675023e038433789230122247201ac023125600d4008c0010022245a01ac017122a008c495802f0002245c01d800d0a1600d4491812304a21a7449085d70bc602dc49985a70712074201ac017122a000448b803503b624ba01ac0231256006c287850b00b2243c01a83ab077e0ed41a883891266020c19d8329124224940aa821a8107143c285801b00b2243c01a83ab06a20df449480231256005c48a8001122e034c11686670546090448840358162008c4958001122e005c48a80d3005e00d41be89290d76071c490891106760a8c099405980461b4449540358002245c01d800d01421aec4904023802e245400d850f0a160e14305835108460ebc497890f02a6141c48d4017803600bc287850b004624cc1c48351002e246c01a8923009e000448b803b001a143428582511242080405b80590d6a01762d3853c806b005c48d850f0a16006c011893307120d441a9811d005e143410180a3124200d449580cf05320114106891f123a176c05e853f0d6a19f200bc50b0a1e006c011893307120d440a7890f0762005a011c11d003600bc287850b00460d441a983ab00ba24ac04189210116248c0518bd91235028e0ff8001122e02dc19d849b076e24bc04dc1471231022e02e892b0a1e142c00d802306a204742f18231085a032449783b1121d0176285850f0036008c01a8350809f24ac01ac3af075a243c0ab892e80470474288850b00ae0e141be892b1252020c49080071236012c066867501c219bc48e81c9046e0422003c001122e001c008c16702de05cc48c891117ba24c2003c0071222030c56a8010800f047404189210002245c01182190bce248c003891e8047144428680c9121e008c48f8259044e0772011c0c9121e000448b800d00460f9c00840238a562f7c1bd80230872090c12a814d01e5006e0178001122e1aa435186730c82006c48d803500ae0e1c1c2838906fa24b449589331252013c490805d122a014c06180c91222243c0b784911762095412c83d5035e247a02ec6530002245c01d85110a1e034c051861b02ca05bc034825b1221014e288850d023a179c07a404f806a0df4494838912660e144958387125a006c34f86510d4619040008917001a033c041811d122a09bc497890b0da2090456a83d5121e244407d8bb0806b006c48d86a30ca61a7c0178001122e022c0538915006a014c02e4035814e2454017869f006a24b400089170076003402c81ef009e24840ff820103f2248c499891d0bc60a845bb404f8002245c01d800d0d3e00bc02c81ef006a24b40538915023a006c48d808b0d46194c356850f0a1a0a64495804f1222030411c892917560d9c49883d50346017602e8918809f00d449680a7122a0474350863d0d461ab4017809b1252013c0638509121d026e287850d0135029e017869f0036246c04586a30ca6028e0008b83122d026e1ec83668117000448b803b001a059c0b781711232244449283e5124202dc02c81ff03e6248c153891e806b006c48d869f0ca2000448b8035122a034c2108be8811310f40a540538162051448740358d46006c48d80351232006c48d8147009313e449740358ca6000448b800d02ce1b4a00dc6a3005e00d400d892d0842009c48a401b8d5219cc02586a10c7a1a7c351802f0002245c01d800d0a22143c024892b00a6) (ReplayFast.packedGroup 6 0x10c30a87ec802b175c01685c7008a22c42eb8617002a223444c804309560fdc23287ed10ba0b9c2f6828f002e22542e884c10826012440483211726225444181b9114e17140114049862202b4023c50b1809005e57f88c309b212145fc887d110604941598808802b185c00a8465111900560218617008a22c42eb8295111a1fb4247825f10ba0bec02380150e8a27945b78adf0d9e01c400b89be808f0bec5bd837716260c4c18b89e505b201c40ec40458c2e008201ec02d01d100e62ea800b09ee06da01ac5d1082e156411e402d8c2a1b3430c802d00861fba016c02d104220ea016c6190d9a00f4022889b006a133c01c802d10bd00e630c86cd007a011444d80350732011c43f8127043a0b9c14789b50071011e2e38af90b922bdc2e2888f10be20ec16f88a3024e0712022c619006a163436683f70956217c2e485c50bda08745a3883b11460a3c0228391072621fc2c187df091204940a482cb07a21a641a48162808b142c2ba823b0abe169c3558292807b0694366861904920a14454803d046a226a01ec50d0c321b3402187ef0aea00d42c684b9005a217c10e828b007100d60d280350c3209245868884806b069401a8619110a2fc444d4035897a186401a885f0d9a010c3f785c91076097c01cc5c7111d00d63668619005b2be42e3887f0b8a075c38d88a2805300a434c86d904e500a610f8224804f02fc571875280470c840f583c3055d00863dd801d803a1b6a00fc58d051500762de82488037104c37a836308ba1c2200bc2bd149e0a7453f40118db21b74582826a801b0e4c2f6821f13a2165437c400b8972073a003c8f510ea02ac46c40018016001c48a801b125a00b400e80111236005c497841f0002243c09f80791231000600d892d000e245400b892f083e002c00e80111236033400f802d0002245c069802900760034288850f0a1a0ad413f864900d201ac356891104b6013c04f40178016005c493801d0022246c1dd80cd08160f5400d892d005a000448b8007122a034c014803b0a22143c2868153121e0084494836d0d5e17dc03681431231008600583e7004624c200fc165003b000448b8007122a034c00d892d005a016c32a8017124e002c286801d07aa098c49483e71262008c5a6890e803b143c2888001122e001c48a80d3005200ec2fb864b003624b400b892700162f0c48782b500d624bc48883bb1635006e00d801f12222eb4005401b8016007c48880c3004e24a400d890f0002245c003891501a600a401d85110a1e14341ea83eb126210fc1b686af0d661a942fb86730cba01b43738657123205940c3891b003a2494090825504da019c606891e803f009c494801b121e000448b8007122a034c014800b00761444287850d015201ac30f85f70ce61abc01a83d5003e00841b380111266015c48d81df024203342f3891e806b143c2888001122e001c48a80d3005200ec00d890f00d617dc32a8b830016000448b8029000e2454069801b121e00ec287851100d6187431e801112361bfc37540278036243c0008917000e245406980290016005c493803b0a22143c1a28ba51262008c1ba8439004e244403581851489009e01a8017124e0d1400d890f00162e94498802306ea10e45ed892f0002245c061840b0756009c0b2817f04d2246201ac01b121e002c00b8927068a2e94498802301622c2c48d4027800e245400089170dce1954278863b12362efc57189188047000448b8007122a034c014800b00760f541f48911015201ac0c2801e8043143c286838306cd006e0058017169a249a003c017124e002c00d8431000e243c1de80ed06be00842e68370800f005c493801b086204740058001122e003428580071242033c14c8045041a00f448f891d0cea19cc337865b170e11ac14a843901e20392003c00700a2005c493801b086200a40058275004624cc1c1892917b60d145e2892f174a0eac49880350c72009c278891a806b002c00b8927010e2f240368911008e2462011c01b002e249c2ef816c800f00d400d8029002e249c0058001122e00ec006850f0a1a00e43568635007a2484059862b0d0a01244998053019a246c003892900460da2024c0350a1a142c02e403d80360474005850d019e0a64022820d007900e601a801b0052005c4938001122e00ec006850d0a161bbc31080b10166246c490826502da24cc2eb853e806b005c493801b0862047400581ef053224840ff820103f2248c499891d0a3a0afa00dc00b002e249c0008917125a00b401a890f007224bc5c289290702006c0a886a51236197406e809a806b00d4016800b002e249c0008917048a053c0a28929123624641c0807b003500e627c8039123500d600b8927086a24bc02a8035121e00e607e802d0052002c00089170076144428780d700da17dc32a805b02fe05ec4988baf122100d600b8927086a24bc27c814f123500b621c800b002e249c000804b122d00a60058017124e00ac0168029122a2474487814f123600d44968039086a0122025c43b087a24c414089288073005c493800b00562454016891d0052243c01a892d01920ef40008917048a07341af87e11252060c22a8933087a248c2df85dd0ef900d6064811d086207340334023887215ea005c00b009a246a005c017124e00d4496892b0002245c01d800d0a22))) (q (q (ReplayFast.packedGroup 6 0x2c04d80530736018c014806903620082014c3210009009e002832300c90016005800500c9006e0098059003601e405184b900c62c34035401b8026016400584cf09a200840314013804e018c00d801300f2002c2618020804f006c00983b280370194005801b0043230c035401b8016136400d8b6b0099006e1ea805d002601e40d9800b09b20eac1fe84091476009c4c78095157e01a2009c00b025e2fdc032400b8026002c02c801b025e01e200dc00b00b2008400d806f09ae2fc4031400b8042006c03784c90996002c0314021803a016c00d8013024a0174037802100b20e6c0318b0d00f20c1c4108087051e0b8437084770d2e1a6c312802901d217040554029851e17b401a402180ca2fc400d401d801e019200dc013024a0174037806b0036007403185d309a6008402c841703520c3c020855d00f1008600d813700250076007801b80d6004c092805d00de016c00d801d00b2131c1cc8b6d0dba189458287210042018c410808717220c9403440218ba6164c18485e8803b04bc009401b803601a40c580648037017402d807900d601bc26a8013024a06cc16488210159004e1cd806300ba004c02c802900aa2084043802100d6006c02586170039006e0378363097e175402e841308ba006c574804d0d96003c58c805b0ab601e2014c39b00c6004c02c8bf1104201ac043805d0736018c00980590b2e180403c818b052201a402d8b910d321b044e88b37009900861cd806300262fc402c40138736018c019800706460a4402d8079031601a42e0812700de12dc239805d009602ac5aa86dd160a004a00ec5c101d1004e5c88821010d002e5868078800f08fc03080070c1e00c2003c0050bfa1674005800700e21864017400b80d6186403d40079612001c2ea823f008a018416180050bfa16742c585ff06c6007427d85070806002c015805d09c20284009809506f628bc1ce8982803b2c24003836300c208fc022821f058617f42c585ff096a007401084e100260c4404a83e310421afc35e86c300121bb456086270a4e1bcc5a285a7010d008602b861900b100761b18038800f021430c8054800b001403b85ff09ce08fc00e80070042004a003c01d000a2fcc2fe859d047e00ec00a805d0366001a00ec23f0bfe17f42ce84e717e60074014860f0c32022a030c00500ed00a61888028808b011404540298c32183c045807b0052015a02fc2b10115001611f8004808f029c02d40458c3200ea020c06300ba0c34034403b969601a2018c613002a2022017c8950c2601ba009c01d00f1003e0c5800580660c5c33d8287001e0bd41ab87fd052217f42ff8b09005e04e40a48141026204dc0cf859d0b82004c2df803f000a0764054809f00fe09e40d58a1a800b0a1c0dd840913522b240ea82d50bca0aac01880a9000a017c11487da80630a1c27b86190c26017c0344013862e0dcc0098061012d003e18b85ff062e19ec143802f001e2ef426c801306ae1ff414882df028200ec018803f803a02ba01dc24b013a088c2498044805f0c5c14885fd025a04dc5ff401380262b9416e402b902e005402c4021802a1e92009c22b00f9001628285bf104217042f285d7156628fc0098aa316e211545538adf007e0e0c4df82ab0056041c52e8525004229dc002822e804302dc2d38046802728fc55985bf104217042f285d70076004c4f88073137e041c0108a770682169c017803f154e113c0d3402f816e0e2401780b1016500862f28117147e0aa41098a97065e008402081d8807720842df8ab3147e17942eb80e7007629dc0dd80eb121500ee080803b071200bc05880b70682169c059c1c10e1e29541198b68816307f40fb8a5515ba2972009c0f908a6139c03240078026001a057c013072d01de00980768013004c00440ad80260b1a019c013006502ae009815e8033004c00c40a98026067203fc01300fd029e00986e48147004c25d40a180260c1204fc01304e10276009833e8137004c3c6409980261fc2048c0131101022e009880a8113004c468408780262152042c0131155020e009886080f7004c443407980261f5a038c013112d01be00988ee80db004c47e406b80262362034c013103d019e00988b680c7004c486405d802622ba02dc01310e9016600988f480af004c44e405580262412029c0130f2101460098300809f004c41e404d80262322025c01311cd01260098890808f08042a04045837a0602021c4fb0a022a3a01ec5c301d100de181823e804b167401b402386de0092009c5c902ba004c2de81691071005e25f863e802b183c30985ef03d2208441c828f05d2005444c8159072e2c3419181c317ca300c4418b09096a162c44a8161114d0056309860f104220e414785ef03d2087c5e68bf10042220c18885950986025414186990d82274443e80150a2a09342a987ed063e0f8200ac6130c1e0c4414186990d82274443e83a30986127427f888d051a0622009c5bd007a005400986170bae0a24016885c8027175c01680230c2e22c400a8017161a0a3c2f68883112a010c2708899008a229c02384170ba20a3c2f685bb160a004c3fb4045882e17442868633049d010e30b88b1002a005c58688830046225425f846105ce0a3c59a88a700862afc40440438b2a17b40b081b911320a5c44640239162300c00a40178c2e) (ReplayFast.packedGroup 4 0x12414a800900ae003c041809900a200642ba821d0002097c01f8b0d003e01ea008c295001e006402880010106026410e8575088a0124004805704be00fc5158b0d011601ec2c7828a801300b42e080490012062c0454009805a2fc403d80070606003c0068b19007e12a45e880710982020c2f6821f0b86013c004828f053e005c34c8021010900360328047002200ac0138007003a005401f8003002615cc190808b17e2102403d8095001a244c49a80a500ea00a41d48bb8802300ac00a803f004e004c2b980310642022c02b802f0106163c0084031804e00ac600402f80e21b8c02b402b8646001a014c07108ba012200dc4b7097212f400d8088804f009c5fc88c30812009c26c8135003a300c01f8619014a01ec0bb808a804f230c00985730c32300c01f818b010601ec02f80568027004c00a8090803b0074591800500060fec00e800f167a12a459b80270282010c4108018804f0074254800500060fec0dd401d97e20072010c5971661007609d800480372c3401f40158c320012009c60f0009002e02b807b0d720122002c065000e001418b8076800b01940028015031600ea002c00b0b96004c02c801d00b6009c03c8127000a0c0c00d804b01562d5436e805d160a1fec30b803d010d002e036802700f2007402d801300b2)) (q (ReplayFast.packedGroup 3 0x46018002800f000400180111042013a000c02d0002170c0274001801e003400080070026138c012826700461142009c0070002003c041828f088a0124004805700f616341cc84b90e22100c36c86c107be0d8400584e708ad002e004805700f612e42c684030732111402487110db21b041ef83610dba2c1436a80a9001e00340478415010600fc00581270116088401b80810df60b3416f8555095e09d42d685350a462a1404240078002003c041828f088a01240048057001a02a400d8007161a023401f808b024e2c5c049400780f601c40078083051e111402480090bda005c0038085166a0c8c2754001888a) (ReplayFast.packedGroup 1 0x286190c1e000430380668003003c041800d0012015c22280490152001c000803f024e12f44108b55009e1b741478b050016024c046808a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16443 : (runProg 6 (evenMask 217) (s16443,get4 s16443 0) p16443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h112 h120 h122 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16443 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5188 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z7339,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 Z2035 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z218 65),(R Z5596 u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1197,Z7699,Z1197,Z1197⟩,Z2336,Z3540⟩,⟨⟨(R u4 Z551 4),Z5860,(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1548 u96 96),(R u64 (R u48 Z2471 48) 64),Z3829⟩,⟨⟨Z720,Z6998,Z720,Z720⟩,(R u4 Z1827 4),(R u117 Z2786 117),Z4626⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5327 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z7432,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2151,Z3323⟩,⟨⟨Z330,(R (R Z5639 u96 96) u120 120),Z330,Z330⟩,⟨Z1328,Z7806,Z1328,Z1328⟩,Z2365,Z3620⟩,⟨⟨(R u68 Z590 68),Z6453,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u91 Z1597 91),Z2613,Z3885⟩,⟨⟨Z745,Z7068,Z745,Z745⟩,(R u117 Z1903 117),(R u117 Z2848 117),Z4925⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5352,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z7480,Z1114,Z1114⟩,Z2210,Z3382⟩,⟨⟨(R u68 Z366 68),Z5670,(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1446 u96 96),(R u48 Z2408 48),Z3684⟩,⟨⟨(R u78 Z681 78),Z6823,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u64 Z1626 64),Z2691,(R Z4202 u96 96)⟩,⟨⟨(R u65 Z843 65),Z7168,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1965,(R u122 (R u121 Z2975 121) 122),Z4991⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5519 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,Z7633,Z1155,Z1155⟩,(R u48 Z2248 48),Z3462⟩,⟨⟨Z464,Z5766,Z464,Z464⟩,Z1501,Z2443,Z3758⟩,⟨⟨(R u78 Z703 78),Z6934,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1765,(R u117 Z2737 117),(R Z4438 u96 96)⟩,⟨⟨(R Z943 u27 27),Z7235,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2001,(R u122 Z3094 122),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5243 u96 96) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z7384,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),(R u64 Z3273 64)⟩,⟨⟨Z251,(R Z5607 u96 96),Z251,Z251⟩,⟨(R (R Z1232 u96 96) u120 120),Z7716,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2346 u105 105) u125 125),Z3582⟩,⟨⟨(R u4 Z560 4),(R Z5869 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1557,(R u48 Z2476 48),Z3839⟩,⟨⟨Z729,Z7010,Z729,Z729⟩,(R u4 Z1834 4),(R Z2805 u120 120),(R Z4709 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5338,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z7449,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2173,Z3341⟩,⟨⟨(R u4 Z335 4),(R Z5644 u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1373 91),Z7833,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u78 Z2383 78),Z3639⟩,⟨⟨(R Z621 u14 14),Z6541,(R Z621 u14 14),(R Z621 u14 14)⟩,Z1612,Z2639,Z4058⟩,⟨⟨Z753,Z7087,Z753,Z753⟩,(R u117 Z1917 117),Z2878,Z4938⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5378 u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1122,Z7502,Z1122,Z1122⟩,Z2220,Z3412⟩,⟨⟨(R u68 Z373 68),(R Z5703 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1471,Z2413,Z3712⟩,⟨⟨(R u78 Z686 78),Z6886,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1712,(R (R Z2715 u100 100) u120 120),Z4230⟩,⟨⟨Z887,Z7184,Z887,Z887⟩,Z1971,(R u122 (R u121 Z2979 121) 122),Z5010⟩⟩,⟨⟨⟨Z175,(R Z5547 u120 120),Z175,Z175⟩,⟨Z1164,Z7654,Z1164,Z1164⟩,(R (R Z2289 u100 100) u112 112),Z3471⟩,⟨⟨Z500,(R Z5785 u120 120),Z500,Z500⟩,Z1507,Z2447,Z3780⟩,⟨⟨Z707,Z6941,Z707,Z707⟩,Z1789,(R u117 Z2745 117),(R (R Z4455 u96 96) u120 120)⟩,⟨⟨(R u91 Z958 91),Z7261,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2010,(R u57 (R u53 Z3116 53) 57),Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5269,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z7401,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),(R u64 Z3279 64)⟩,⟨⟨Z277,(R Z5615 u96 96),Z277,Z277⟩,⟨(R u57 Z1253 57),Z7763,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u48 Z2350 48),Z3587⟩,⟨⟨(R u4 Z566 4),Z6061,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1567,(R u57 (R u53 Z2525 53) 57),Z3861⟩,⟨⟨Z734,Z7025,Z734,Z734⟩,Z1871,(R u53 Z2818 53),(R Z4715 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5343 u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z7455,Z1070,Z1070⟩,Z2177,Z3355⟩,⟨⟨(R u4 Z345 4),(R (R Z5649 u96 96) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z7843,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,(R u78 Z2394 78),Z3647⟩,⟨⟨(R u78 Z631 78),Z6557,(R u78 Z631 78),(R u78 Z631 78)⟩,Z1617,(R (R Z2663 u113 113) u123 123),Z4098⟩,⟨⟨(R u48 Z765 48),Z7112,(R u48 Z765 48),(R u48 Z765 48)⟩,Z1942,(R u57 Z2921 57),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5410,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1126,Z7525,Z1126,Z1126⟩,(R (R Z2236 u105 105) u123 123),Z3420⟩,⟨⟨Z387,Z5723,Z387,Z387⟩,Z1476,Z2417,Z3729⟩,⟨⟨(R u78 Z691 78),Z6911,(R u78 Z691 78),(R u78 Z691 78)⟩,Z1735,(R u53 Z2723 53),(R Z4298 u120 120)⟩,⟨⟨Z913,Z7194,Z913,Z913⟩,Z1975,(R u57 Z3002 57),Z5034⟩⟩,⟨⟨⟨Z199,(R Z5577 u120 120),Z199,Z199⟩,⟨Z1177,Z7663,Z1177,Z1177⟩,(R (R Z2294 u100 100) u112 112),Z3495⟩,⟨⟨(R Z517 u27 27),Z5830,(R Z517 u27 27),(R Z517 u27 27)⟩,Z1515,(R u48 Z2458 48),Z3794⟩,⟨⟨Z711,Z6967,Z711,Z711⟩,Z1805,(R u53 Z2755 53),(R Z4462 u96 96)⟩,⟨⟨(R u4 Z973 4),Z7283,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2023,(R Z3183 u58 58),(R Z5125 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z7428,Z1023,Z1023⟩,(R u57 Z2099 57),(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨Z303,(R (R Z5628 u96 96) u120 120),Z303,Z303⟩,⟨Z1300,Z7797,Z1300,Z1300⟩,Z2356,Z3594⟩,⟨⟨(R u68 Z581 68),Z6253,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1593,(R Z2585 u58 58),Z3875⟩,⟨⟨Z740,Z7037,Z740,Z740⟩,(R u53 Z1885 53),(R u117 Z2844 117),Z4730⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5348 u96 96) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z7475,Z1090,Z1090⟩,Z2189,Z3372⟩,⟨⟨(R u4 Z352 4),Z5657,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1415 u27 27),(R u48 Z2403 48),Z3675⟩,⟨⟨Z641,Z6781,Z641,Z641⟩,(R u64 Z1622 64),Z2671,Z4178⟩,⟨⟨(R u78 Z786 78),Z7123,(R u78 Z786 78),(R u78 Z786 78)⟩,Z1957,(R u57 Z2928 57),(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5512 u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,Z7574,Z1135,Z1135⟩,(R (R Z2241 u105 105) u123 123),Z3427⟩,⟨⟨(R u65 Z415 65),(R Z5748 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1497 u125 125),Z2439,Z3738⟩,⟨⟨(R u78 Z698 78),Z6920,(R u78 Z698 78),(R u78 Z698 78)⟩,(R Z1760 u100 100),(R u53 Z2731 53),Z4410⟩,⟨⟨Z930,Z7200,Z930,Z930⟩,Z1984,(R u64 Z3069 64),Z5054⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5588 u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1184,Z7682,Z1184,Z1184⟩,Z2319,Z3503⟩,⟨⟨(R u91 Z538 91),Z5855,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1535,(R u48 Z2467 48),Z3803⟩,⟨⟨Z715,Z6979,Z715,Z715⟩,(R Z1815 u100 100),(R u53 Z2759 53),Z4530⟩,⟨⟨(R u4 Z982 4),Z7299,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2029,Z3257,(R Z5168 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5231 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z7341,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u48 Z2038 48),(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z5604 u96 96) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1208,Z7703,Z1208,Z1208⟩,(R (R Z2342 u105 105) u125 125),Z3543⟩,⟨⟨(R u4 Z554 4),(R Z5863 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1553,(R u48 Z2472 48),Z3830⟩,⟨⟨Z722,Z7002,Z722,Z722⟩,(R u4 Z1828 4),(R u117 Z2787 117),Z4638⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z7434,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2154,Z3325⟩,⟨⟨Z332,(R Z5640 u96 96),Z332,Z332⟩,⟨(R u122 Z1330 122),Z7808,(R u122 Z1330 122),(R u122 Z1330 122)⟩,Z2379,Z3632⟩,⟨⟨(R u68 Z592 68),Z6493,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u91 Z1598 91),Z2621,Z3886⟩,⟨⟨Z746,Z7071,Z746,Z746⟩,(R u117 Z1905 117),(R u64 Z2874 64),Z4926⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5359 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,Z7483,Z1116,Z1116⟩,Z2212,Z3384⟩,⟨⟨(R u68 Z367 68),Z5685,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1447,(R u48 Z2410 48),Z3688⟩,⟨⟨(R u78 Z682 78),Z6842,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u1 Z1663 1),Z2692,Z4206⟩,⟨⟨(R u65 Z849 65),Z7176,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1966,(R u122 (R u121 Z2976 121) 122),Z4992⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5521,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z7637,Z1157,Z1157⟩,(R u48 Z2249 48),Z3467⟩,⟨⟨(R Z466 u14 14),Z5781,(R Z466 u14 14),(R Z466 u14 14)⟩,Z1502,Z2444,Z3763⟩,⟨⟨(R u78 Z704 78),Z6936,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1782,(R u117 Z2740 117),(R Z4446 u96 96)⟩,⟨⟨(R u91 Z948 91),Z7236,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2002,Z3098,(R Z5075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5245 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z7386,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2078 u100 100) u112 112),(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R Z253 u14 14),(R Z5609 u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7723,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R (R Z2347 u105 105) u125 125),Z3583⟩,⟨⟨(R u4 Z561 4),(R Z5870 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1561,(R u57 (R u53 Z2512 53) 57),Z3840⟩,⟨⟨Z731,Z7013,Z731,Z731⟩,(R u4 Z1836 4),Z2806,(R Z4711 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5340 u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),Z7450,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u122 Z2174 122),Z3351⟩,⟨⟨(R u4 Z339 4),(R Z5645 u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1375 91),Z7834,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u78 Z2384 78),Z3641⟩,⟨⟨(R u78 Z626 78),Z6545,(R u78 Z626 78),(R u78 Z626 78)⟩,(R u64 Z1613 64),Z2649,(R Z4070 u96 96)⟩,⟨⟨Z754,Z7089,Z754,Z754⟩,Z1924,(R u64 Z2879 64),(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z5388,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1123,Z7506,Z1123,Z1123⟩,Z2222,Z3413⟩,⟨⟨(R u68 Z377 68),(R Z5704 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1472,Z2414,Z3718⟩,⟨⟨(R u78 Z687 78),Z6905,(R u78 Z687 78),(R u78 Z687 78)⟩,Z1723,(R (R Z2717 u100 100) u120 120),(R Z4238 u120 120)⟩,⟨⟨Z888,Z7190,Z888,Z888⟩,Z1972,(R u122 (R u121 Z2980 121) 122),Z5013⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5557,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,Z7655,Z1169,Z1169⟩,(R (R Z2290 u100 100) u112 112),Z3472⟩,⟨⟨Z506,(R Z5803 u120 120),Z506,Z506⟩,Z1509,(R Z2449 u112 112),Z3786⟩,⟨⟨Z708,Z6942,Z708,Z708⟩,Z1790,(R u117 Z2751 117),(R (R Z4456 u96 96) u120 120)⟩,⟨⟨(R u91 Z961 91),Z7279,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2012,(R u57 (R u53 Z3122 53) 57),(R Z5119 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z7407,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 Z2086 57),(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨Z295,(R Z5616 u96 96),Z295,Z295⟩,⟨(R u57 Z1254 57),Z7764,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u48 Z2351 48),Z3589⟩,⟨⟨(R u68 Z574 68),Z6077,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u91 Z1590 91),Z2576,Z3866⟩,⟨⟨Z735,Z7027,Z735,Z735⟩,(R u53 Z1874 53),(R u53 Z2820 53),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5344 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z7457,Z1076,Z1076⟩,(R u122 Z2178 122),Z3357⟩,⟨⟨(R u4 Z346 4),(R Z5650 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z7844,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,(R Z2395 u112 112),Z3649⟩,⟨⟨(R u78 Z632 78),Z6561,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1618,(R (R Z2665 u113 113) u123 123),Z4110⟩,⟨⟨(R u48 Z768 48),Z7114,(R u48 Z768 48),(R u48 Z768 48)⟩,Z1945,(R u57 Z2922 57),Z4968⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5412 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,Z7527,Z1128,Z1128⟩,(R (R Z2238 u105 105) u123 123),Z3422⟩,⟨⟨(R u1 Z389 1),Z5730,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1487,Z2418,Z3733⟩,⟨⟨(R u78 Z693 78),Z6912,(R u78 Z693 78),(R u78 Z693 78)⟩,Z1736,(R u53 Z2724 53),Z4302⟩,⟨⟨Z914,Z7196,Z914,Z914⟩,Z1976,(R u57 Z3011 57),Z5045⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5581 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,Z7669,Z1179,Z1179⟩,Z2295,Z3498⟩,⟨⟨(R Z518 u27 27),(R Z5832 u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,Z1518,(R u64 (R u48 Z2460 48) 64),Z3799⟩,⟨⟨Z712,Z6973,Z712,Z712⟩,Z1808,(R u53 Z2756 53),(R Z4464 u96 96)⟩,⟨⟨(R u4 Z976 4),Z7284,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2024,Z3204,(R Z5126 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5305,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z7429,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2136,Z3317⟩,⟨⟨Z327,(R Z5629 u96 96),Z327,Z327⟩,⟨Z1302,Z7800,Z1302,Z1302⟩,(R u48 Z2359 48),Z3595⟩,⟨⟨(R u68 Z586 68),Z6309,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1594,(R u122 Z2601 122),Z3876⟩,⟨⟨Z742,Z7038,Z742,Z742⟩,(R u53 Z1887 53),(R u117 Z2845 117),(R Z4908 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5349 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z7476,Z1098,Z1098⟩,Z2196,Z3373⟩,⟨⟨(R u4 Z353 4),Z5661,(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1419 u27 27),(R u48 Z2404 48),Z3680⟩,⟨⟨Z651,Z6787,Z651,Z651⟩,Z1623,Z2677,Z4186⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7124,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1961,(R (R u57 Z2929 57) u58 58),(R (R Z4987 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5516 u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z7601,Z1137,Z1137⟩,Z2242,Z3428⟩,⟨⟨(R u65 Z424 65),(R Z5757 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1498 u89 89) u125 125),Z2440,Z3739⟩,⟨⟨(R u78 Z699 78),Z6924,(R u78 Z699 78),(R u78 Z699 78)⟩,(R Z1761 u100 100),(R u53 Z2732 53),(R Z4422 u96 96)⟩,⟨⟨(R Z938 u27 27),Z7229,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1986,(R u64 Z3070 64),(R Z5060 u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5590 u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1185,Z7683,Z1185,Z1185⟩,Z2320,Z3505⟩,⟨⟨Z541,(R Z5857 u120 120),Z541,Z541⟩,(R u78 Z1536 78),(R u64 (R u48 Z2468 48) 64),Z3805⟩,⟨⟨Z716,Z6980,Z716,Z716⟩,(R Z1816 u100 100),(R u53 Z2760 53),Z4542⟩,⟨⟨(R u4 Z984 4),Z7301,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2030,(R (R (R Z3258 u123 123) u125 125) u128 128),Z5170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5233,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z7351,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u48 Z2039 48),(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R Z249 u14 14),(R Z5605 u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1229 u96 96),Z7707,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2344 u105 105) u125 125),Z3550⟩,⟨⟨(R u4 Z555 4),(R Z5864 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1555,(R u64 (R u48 Z2473 48) 64),Z3835⟩,⟨⟨Z723,Z7005,Z723,Z723⟩,(R u4 Z1831 4),(R u117 Z2788 117),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5329,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z7438,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2157 u58 58),Z3337⟩,⟨⟨Z333,(R Z5641 u96 96),Z333,Z333⟩,⟨(R Z1335 u89 89),Z7819,(R Z1335 u89 89),(R Z1335 u89 89)⟩,(R u78 Z2381 78),Z3633⟩,⟨⟨Z599,Z6533,Z599,Z599⟩,Z1599,Z2623,(R Z3923 u96 96)⟩,⟨⟨Z747,Z7072,Z747,Z747⟩,(R u117 Z1911 117),(R u64 Z2876 64),(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5361,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,Z7486,Z1117,Z1117⟩,Z2214,Z3385⟩,⟨⟨(R u68 Z371 68),Z5696,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1469,(R u48 Z2411 48),Z3707⟩,⟨⟨(R u78 Z683 78),Z6884,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u65 Z1689 65),Z2701,Z4218⟩,⟨⟨Z882,Z7180,Z882,Z882⟩,Z1968,(R u122 (R u121 Z2977 121) 122),Z4994⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5528 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z7641,Z1160,Z1160⟩,(R u48 Z2254 48),Z3469⟩,⟨⟨Z490,(R Z5783 u120 120),Z490,Z490⟩,Z1504,Z2445,Z3775⟩,⟨⟨Z705,Z6938,Z705,Z705⟩,Z1787,(R u117 Z2741 117),(R (R Z4453 u96 96) u120 120)⟩,⟨⟨Z950,Z7253,Z950,Z950⟩,Z2003,(R (R Z3103 u123 123) u128 128),Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z7393,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2079 u100 100) u120 120),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R Z254 u14 14),(R (R Z5613 u96 96) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7728,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2348,Z3585⟩,⟨⟨(R u4 Z563 4),(R Z5871 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1562,(R u57 (R u53 Z2518 53) 57),Z3841⟩,⟨⟨Z732,Z7023,Z732,Z732⟩,(R u4 Z1837 4),(R u53 Z2809 53),(R Z4713 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5341 u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z7451,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2175,Z3352⟩,⟨⟨(R u4 Z340 4),(R (R Z5647 u96 96) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1384 91),Z7837,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u78 Z2392 78),Z3642⟩,⟨⟨(R u78 Z628 78),Z6549,(R u78 Z628 78),(R u78 Z628 78)⟩,Z1614,(R (R Z2660 u113 113) u123 123),Z4078⟩,⟨⟨Z756,Z7107,Z756,Z756⟩,Z1935,Z2882,Z4941⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5395,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1124,Z7516,Z1124,Z1124⟩,Z2224,Z3417⟩,⟨⟨(R u68 Z378 68),Z5715,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1473,Z2415,Z3719⟩,⟨⟨(R u78 Z688 78),Z6907,(R u78 Z688 78),(R u78 Z688 78)⟩,Z1729,(R (R Z2718 u100 100) u120 120),Z4242⟩,⟨⟨Z903,Z7191,Z903,Z903⟩,Z1973,(R u122 (R u121 Z2981 121) 122),Z5015⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5564,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z7656,Z1172,Z1172⟩,(R Z2292 u100 100),Z3488⟩,⟨⟨(R Z514 u27 27),(R Z5811 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1511,(R u48 Z2456 48),Z3787⟩,⟨⟨Z709,Z6944,Z709,Z709⟩,Z1791,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4458 u96 96)⟩,⟨⟨Z966,Z7280,Z966,Z966⟩,Z2018,(R u57 (R u53 Z3123 53) 57),(R (R Z5123 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z7424,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u57 Z2089 57),(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨Z301,(R (R Z5621 u96 96) u120 120),Z301,Z301⟩,⟨Z1288,Z7766,Z1288,Z1288⟩,Z2353,Z3591⟩,⟨⟨(R u68 Z577 68),Z6129,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u91 Z1591 91),(R Z2581 u58 58),Z3868⟩,⟨⟨Z736,Z7028,Z736,Z736⟩,(R u53 Z1879 53),(R u53 Z2822 53),(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5346 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z7472,Z1087,Z1087⟩,Z2180,Z3359⟩,⟨⟨(R u4 Z347 4),(R Z5651 u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2401,Z3651⟩,⟨⟨(R u78 Z634 78),Z6653,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u64 Z1619 64),Z2666,(R Z4138 u96 96)⟩,⟨⟨(R Z779 u14 14),Z7120,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1952,(R u57 Z2926 57),(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5413 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,Z7557,Z1129,Z1129⟩,(R (R Z2239 u105 105) u123 123),Z3424⟩,⟨⟨(R u1 Z392 1),(R Z5739 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1495 u89 89) u125 125),Z2419,Z3735⟩,⟨⟨(R u78 Z694 78),Z6913,(R u78 Z694 78),(R u78 Z694 78)⟩,Z1737,(R u53 Z2725 53),(R Z4370 u96 96)⟩,⟨⟨Z916,Z7197,Z916,Z916⟩,Z1977,(R u57 Z3013 57),(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5582 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z7674,Z1182,Z1182⟩,Z2316,Z3500⟩,⟨⟨(R u91 Z531 91),(R Z5833 u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u78 Z1532 78),(R u64 (R u48 Z2464 48) 64),Z3800⟩,⟨⟨Z713,Z6976,Z713,Z713⟩,(R Z1813 u100 100),(R u53 Z2757 53),(R Z4466 u96 96)⟩,⟨⟨(R u4 Z978 4),Z7290,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2026,(R (R Z3208 u125 125) u128 128),Z5149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5307 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z7430,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2147,Z3319⟩,⟨⟨Z328,(R Z5630 u96 96),Z328,Z328⟩,⟨Z1305,Z7801,Z1305,Z1305⟩,(R u48 Z2360 48),Z3596⟩,⟨⟨(R u68 Z587 68),Z6361,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1595,Z2602,Z3881⟩,⟨⟨Z743,Z7042,Z743,Z743⟩,(R u53 Z1891 53),(R u117 Z2846 117),(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5350 u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,Z7477,Z1104,Z1104⟩,Z2198,Z3375⟩,⟨⟨(R u68 Z361 68),Z5664,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u91 Z1424 91),(R u48 Z2405 48),Z3682⟩,⟨⟨(R u78 Z679 78),Z6789,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u64 Z1624 64),Z2689,Z4190⟩,⟨⟨(R u1 Z814 1),Z7131,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1963,(R u122 (R u121 Z2973 121) 122),(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5517 u96 96) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,Z7623,Z1146,Z1146⟩,(R u48 Z2243 48),Z3430⟩,⟨⟨(R Z461 u14 14),Z5763,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1499 u89 89) u125 125),Z2441,Z3741⟩,⟨⟨(R u78 Z700 78),Z6926,(R u78 Z700 78),(R u78 Z700 78)⟩,(R Z1762 u100 100),(R u53 Z2735 53),(R Z4426 u96 96)⟩,⟨⟨Z940,Z7232,Z940,Z940⟩,Z1995,Z3072,Z5065⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5594 u96 96) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,Z7691,Z1186,Z1186⟩,Z2321,Z3506⟩,⟨⟨Z546,(R Z5858 u120 120),Z546,Z546⟩,(R u78 Z1545 78),(R u48 Z2469 48),Z3806⟩,⟨⟨Z717,Z6990,Z717,Z717⟩,(R u4 Z1822 4),(R u53 Z2762 53),Z4609⟩,⟨⟨(R u4 Z986 4),Z7303,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u48 Z2032 48),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5179 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5239 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z7360,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u48 Z2044 48),(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R Z250 u14 14),(R Z5606 u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7708,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R Z2345 u125 125),Z3563⟩,⟨⟨(R u4 Z557 4),Z5866,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1556,(R u64 (R u48 Z2474 48) 64),Z3837⟩,⟨⟨Z724,Z7009,Z724,Z724⟩,(R u4 Z1833 4),(R u117 Z2789 117),Z4682⟩⟩,⟨⟨⟨Z35,(R Z5336 u120 120),Z35,Z35⟩,⟨(R u117 Z1059 117),Z7447,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2159 u58 58),Z3339⟩,⟨⟨Z334,(R (R Z5643 u96 96) u120 120),Z334,Z334⟩,⟨(R u91 Z1372 91),Z7823,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2382,Z3635⟩,⟨⟨Z615,Z6537,Z615,Z615⟩,Z1611,Z2634,Z3963⟩,⟨⟨Z752,Z7083,Z752,Z752⟩,(R u117 Z1914 117),(R u64 Z2877 64),Z4935⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5371,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z7501,Z1118,Z1118⟩,Z2215,Z3388⟩,⟨⟨(R u68 Z372 68),(R Z5702 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1470,Z2412,Z3710⟩,⟨⟨(R u78 Z685 78),Z6885,(R u78 Z685 78),(R u78 Z685 78)⟩,(R u65 Z1692 65),(R (R Z2713 u100 100) u120 120),Z4222⟩,⟨⟨Z885,Z7182,Z885,Z885⟩,Z1969,(R u122 (R u121 Z2978 121) 122),Z5000⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z5540,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1163,Z7646,Z1163,Z1163⟩,Z2266,Z3470⟩,⟨⟨Z493,(R Z5784 u120 120),Z493,Z493⟩,Z1505,Z2446,Z3778⟩,⟨⟨Z706,Z6940,Z706,Z706⟩,Z1788,(R u117 Z2744 117),(R (R Z4454 u96 96) u120 120)⟩,⟨⟨Z956,Z7254,Z956,Z956⟩,Z2008,(R u57 (R u53 Z3110 53) 57),(R Z5102 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z7400,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R u78 Z274 78),(R Z5614 u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1242 57),Z7759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u48 Z2349 48),Z3586⟩,⟨⟨(R u4 Z564 4),Z5989,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1563,(R u57 (R u53 Z2524 53) 57),Z3854⟩,⟨⟨Z733,Z7024,Z733,Z733⟩,(R u4 Z1838 4),(R u53 Z2810 53),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5342 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z7454,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u122 Z2176 122),Z3353⟩,⟨⟨(R u4 Z341 4),(R (R Z5648 u96 96) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z7838,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,(R u78 Z2393 78),Z3644⟩,⟨⟨(R u78 Z629 78),Z6553,(R u78 Z629 78),(R u78 Z629 78)⟩,(R u64 Z1616 64),(R (R Z2661 u113 113) u123 123),Z4086⟩,⟨⟨Z757,Z7108,Z757,Z757⟩,Z1937,(R u57 Z2920 57),Z4950⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5404 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,Z7518,Z1125,Z1125⟩,Z2233,Z3418⟩,⟨⟨(R u68 Z379 68),(R Z5721 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1475,Z2416,Z3722⟩,⟨⟨(R u78 Z689 78),Z6909,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1734,(R u53 Z2722 53),Z4258⟩,⟨⟨Z911,Z7192,Z911,Z911⟩,Z1974,(R u122 (R u121 Z2982 121) 122),Z5019⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5573 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,Z7658,Z1175,Z1175⟩,(R (R Z2293 u100 100) u112 112),Z3489⟩,⟨⟨Z515,(R Z5812 u120 120),Z515,Z515⟩,Z1513,(R u64 (R u48 Z2457 48) 64),Z3793⟩,⟨⟨Z710,Z6964,Z710,Z710⟩,Z1802,(R u53 Z2754 53),(R Z4460 u96 96)⟩,⟨⟨Z970,Z7281,Z970,Z970⟩,Z2021,Z3158,(R Z5124 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5288 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z7425,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u57 Z2095 57),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨Z302,(R Z5623 u96 96),Z302,Z302⟩,⟨Z1299,Z7787,Z1299,Z1299⟩,Z2354,Z3593⟩,⟨⟨(R u68 Z580 68),Z6193,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u91 Z1592 91),(R Z2582 u58 58),Z3873⟩,⟨⟨Z737,Z7034,Z737,Z737⟩,(R u53 Z1883 53),(R u117 Z2843 117),Z4726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5347 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z7474,Z1088,Z1088⟩,(R u122 Z2182 122),Z3366⟩,⟨⟨(R u4 Z351 4),(R Z5652 u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1407,(R u48 Z2402 48),Z3671⟩,⟨⟨(R u78 Z635 78),Z6721,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1620,Z2667,(R Z4174 u120 120)⟩,⟨⟨(R u78 Z785 78),Z7122,(R u78 Z785 78),(R u78 Z785 78)⟩,Z1954,(R u57 Z2927 57),Z4977⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5509 u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,Z7562,Z1134,Z1134⟩,(R Z2240 u123 123),Z3425⟩,⟨⟨(R u1 Z398 1),(R Z5747 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1496 u89 89) u125 125),Z2420,Z3737⟩,⟨⟨(R u78 Z696 78),Z6915,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1744,(R u53 Z2728 53),Z4382⟩,⟨⟨Z917,Z7198,Z917,Z917⟩,Z1982,Z3052,(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5587 u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1183,Z7678,Z1183,Z1183⟩,Z2318,Z3501⟩,⟨⟨(R u91 Z535 91),(R Z5834 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u78 Z1534 78),(R u64 (R u48 Z2466 48) 64),Z3801⟩,⟨⟨Z714,Z6978,Z714,Z714⟩,(R Z1814 u100 100),(R u53 Z2758 53),Z4502⟩,⟨⟨(R u4 Z980 4),Z7295,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2027,Z3237,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5308 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z7431,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2149,Z3321⟩,⟨⟨Z329,(R Z5631 u96 96),Z329,Z329⟩,⟨(R Z1313 u58 58),Z7805,(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R u48 Z2362 48),Z3613⟩,⟨⟨(R u68 Z589 68),Z6409,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u91 Z1596 91),(R u122 Z2606 122),Z3882⟩,⟨⟨Z744,Z7053,Z744,Z744⟩,(R u117 Z1900 117),(R u117 Z2847 117),(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5351 u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,Z7479,Z1108,Z1108⟩,Z2207,Z3376⟩,⟨⟨(R u68 Z365 68),(R Z5668 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u91 Z1429 91),(R u48 Z2406 48),Z3683⟩,⟨⟨(R u78 Z680 78),Z6800,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u64 Z1625 64),Z2690,Z4198⟩,⟨⟨(R u65 Z840 65),Z7163,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1964,(R u122 (R u121 Z2974 121) 122),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5518 u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,Z7628,Z1153,Z1153⟩,Z2245,Z3446⟩,⟨⟨(R Z462 u14 14),(R Z5764 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1500,Z2442,Z3756⟩,⟨⟨(R u78 Z701 78),Z6928,(R u78 Z701 78),(R u78 Z701 78)⟩,(R Z1764 u100 100),(R u53 Z2736 53),(R Z4430 u96 96)⟩,⟨⟨(R Z941 u27 27),Z7234,(R Z941 u27 27),(R Z941 u27 27)⟩,Z1998,(R u122 Z3092 122),Z5071⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5595 u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1191,Z7693,Z1191,Z1191⟩,Z2325,Z3527⟩,⟨⟨(R u4 Z548 4),(R Z5859 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u78 Z1546 78),(R u64 (R u48 Z2470 48) 64),Z3823⟩,⟨⟨Z718,Z6997,Z718,Z718⟩,(R u4 Z1825 4),(R u117 Z2785 117),Z4610⟩,⟨⟨(R u4 Z987 4),Z7337,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2033,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5187 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16443 ok16443)
