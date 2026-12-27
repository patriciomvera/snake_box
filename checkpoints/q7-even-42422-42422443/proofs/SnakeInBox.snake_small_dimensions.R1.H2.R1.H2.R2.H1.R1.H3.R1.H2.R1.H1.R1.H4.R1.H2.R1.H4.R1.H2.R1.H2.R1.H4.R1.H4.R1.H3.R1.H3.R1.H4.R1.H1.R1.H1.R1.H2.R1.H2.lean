import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 8191210140627843104910) (lf 112158642667596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421857) (lf 8117261029244364079126) (lf 106115691421857) (lf 106115691421857)) (lf 129757943210148)) (node (node (lf 10403029131) (lf 6641602572536254922782) (lf 10403029131) (lf 10403029131)) (node (lf 11879653541) (lf 891816086956720188) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 8191201130125690634266) (lf 14027399365) (lf 14027399365)) (lf 7584211049)) (node (node (lf 10182981059645083369476) (lf 94565516886060) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 864788446778294416) (lf 6493929531958414721038) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 8191201135623248773156) (lf 113813078204559) (lf 113813078204559)) (lf 3293453)) (node (node (lf 14832328853) (lf 918836583665713206) (lf 14832328853) (lf 14832328853)) (node (lf 35738221977645) (lf 6789095454835348815892) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311240331416) (lf 8560226100085774745656) (lf 119311240331416) (lf 119311240331416)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 14227914836) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 7010510428015306260502) (lf 13356277955) (lf 13356277955)) (lf 15638241481)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 837764100167843978) (lf 7231790286609372577804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698537163) (lf 7010510433512864399392) (lf 14698537163) (lf 14698537163)) (lf 7852564533)) (node (node (lf 86871553228934) (lf 105557411676206) (lf 86871553228934) (lf 86871553228934)) (node (lf 93091568025198314593337380) (lf 6789122473134578204686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226405969936) (lf 7010591501604692099110) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3277079)) (node (node (lf 990895282450497676) (lf 1032246) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139101174472885) (lf 8191093040436098662420) (lf 139101174472885) (lf 139101174472885)) (node (lf 120960977551514) (lf 8191291220809935880252) (lf 120960977551514) (lf 120960977551514)) (lf 3342661))) (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 125906229502117) (lf 14630764634) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 7305757412386998288406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941675)) (node (node (lf 3288473615) (lf 119857371365406) (lf 3288473615) (lf 3288473615)) (node (lf 130304007577741) (lf 8191093036038052151308) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 8191201133424225517600) (lf 121509793849541) (lf 121509793849541)) (lf 139104127525053)) (node (node (lf 10805780629) (lf 917550) (lf 10805780629) (lf 10805780629)) (node (lf 11437260579116744491030) (lf 8191147080333092323342) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51132995510293) (lf 6936804530807277813808) (lf 51132995510293) (lf 51132995510293)) (lf 3195173)) (node (node (lf 34636696870927) (lf 12483280954) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148527) (lf 7969822183543728963604) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135028616763703500) (lf 8191291225207982391364) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3342673))) (node (node (node (lf 1187973) (lf 13691297868) (lf 1187973) (lf 1187973)) (node (lf 11208507526) (lf 846753702403866636) (lf 11208507526) (lf 11208507526)) (node (lf 113263053914246) (lf 8560226081394077073430) (lf 113263053914246) (lf 113263053914246)) (lf 16980484325)) (node (node (lf 14027071633) (lf 918828887084285996) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 8191237151226128269324) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232238784583) (lf 7010510435711887654948) (lf 52232238784583) (lf 52232238784583)) (lf 3260675)) (node (node (lf 14698143899) (lf 927840486801653812) (lf 14698143899) (lf 14698143899)) (node (lf 33539064487963) (lf 8117459183229922230286) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106587159) (lf 8560289146082511536176) (lf 48934106587159) (lf 48934106587159)) (lf 3211569)) (node (node (lf 105014166282383) (lf 105561572819008) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260913) (lf 8191210134026410508308) (lf 35738356260913) (lf 35738356260913)) (lf 14967062686) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3211625) (lf 286731) (lf 286731)) (node (lf 1297054836638023696) (lf 981897975981359182) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115557171377) (lf 6125039690877872898070) (lf 106115557171377) (lf 106115557171377)) (lf 57731273252903)) (node (node (lf 7453250302387237781643) (lf 810734797835321374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 999902478013808700) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 8117459189826991996954) (lf 15638077641) (lf 15638077641)) (lf 62129454063665)) (node (node (lf 12147957909) (lf 125355869110316) (lf 12147957909) (lf 12147957909)) (node (lf 3959873587) (lf 7305586271203111387150) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 8191210142822503530532) (lf 131405532684431) (lf 131405532684431)) (lf 3260687)) (node (node (lf 10805747853) (lf 105561572507702) (lf 10805747853) (lf 10805747853)) (node (lf 11658900736126696767532) (lf 6789122476433113088020) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 52232909905947) (lf 7969849227131725791292) (lf 52232909905947) (lf 52232909905947)) (lf 3195197))) (node (node (node (lf 106501) (lf 3473779) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 116556689178708) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 8191102048734865047574) (lf 46734412161093) (lf 46734412161093)) (lf 893003)) (node (node (lf 81605370723237347941498886) (lf 102265185058846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538124898317) (lf 6936651388628737638412) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 7674638256163890004000) (lf 1679437) (lf 1679437)) (lf 1777849)) (node (node (lf 3825410071) (lf 12482723886) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 7969714093854136991758) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 7010609516003201613862) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195163)) (node (node (lf 18144022454287) (lf 112162668904506) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058221) (lf 8117315071340380995604) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605909) (lf 8560262131081817030716) (lf 68725718605909) (lf 68725718605909)) (lf 3293511))) (node (node (node (lf 204807) (lf 3441023) (lf 204807) (lf 204807)) (node (lf 8412526040113556504708) (lf 15301738596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 8191201127926667378710) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857723052202)) (node (node (lf 5435957261) (lf 10604232734) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 7674638245168773726220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 7969876233336327274528) (lf 114912724033677) (lf 114912724033677)) (lf 139104060407996)) (node (node (lf 14563942553) (lf 138546787516462) (lf 14563942553) (lf 14563942553)) (node (lf 94298575369917379513745432) (lf 8191183109130111352846) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974708232082422267924) (lf 8560118009296671146032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211559)) (node (node (lf 52228882882575) (lf 112163071557696) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705583) (lf 7010609506107596963860) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938719) (lf 8560280156475442823248) (lf 52232909938719) (lf 52232909938719)) (lf 3490133))) (node (node (node (lf 1384593) (lf 835589) (lf 1384593) (lf 1384593)) (node (lf 3825541159) (lf 855766399216762902) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 6789122479731647971354) (lf 5973286983) (lf 5973286983)) (lf 16980484269)) (node (node (lf 1812111379) (lf 837764097147093036) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 5534689832924518449166) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232238784527) (lf 7231916400593078714404) (lf 52232238784527) (lf 52232238784527)) (lf 3547567)) (node (node (lf 14698111115) (lf 98963563397172) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8191345238716696985614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 47834326425623) (lf 8117414170323392626744) (lf 47834326425623) (lf 47834326425623)) (lf 3522869)) (node (node (lf 105014032031895) (lf 116561923440716) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356162593) (lf 8560181044298291658772) (lf 35738356162593) (lf 35738356162593)) (lf 843875) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 1297071879269580816) (lf 138552290541646) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 869299194305118384) (lf 7010483406417541988374) (lf 869299194305118384) (lf 869299194305118384)) (lf 1908841)) (node (node (lf 81000834017446539126980612) (lf 954849988058660894) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251171) (lf 5903597691702104670220) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 8117540254620284813338) (lf 6107537483) (lf 6107537483)) (lf 811091)) (node (node (lf 1237015) (lf 94565517017132) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 5903651735997144842254) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781587041621250719886) (lf 8560226089090658467876) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3195157)) (node (node (lf 14832377997) (lf 112157031759926) (lf 14832377997) (lf 14832377997)) (node (lf 12953559227) (lf 7969714097152671875092) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357895706) (lf 8117450201319434911804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 917590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8191147084731138834454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 909387)) (node (node (lf 711647915559436422) (lf 105563719991326) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538124849165) (lf 6493974566855176880140) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 6936804522011184791584) (lf 51132727140421) (lf 51132727140421)) (lf 1040507)) (node (node (lf 5972893717) (lf 1135012667535654958) (lf 5972893717) (lf 5972893717)) (node (lf 103366241058964) (lf 6936714440123032567822) (lf 103366241058964) (lf 103366241058964)) (node (lf 5839167571) (lf 7674701309857208188966) (lf 5839167571) (lf 5839167571)) (lf 3522847)) (node (node (lf 34636831121431) (lf 116560715481146) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356244535) (lf 7674638249566820237332) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733455565) (lf 8191237178713918963774) (lf 121510733455565) (lf 121510733455565)) (lf 3457357))) (node (node (node (lf 598021) (lf 3309953) (lf 598021) (lf 598021)) (node (lf 56628540203047) (lf 16912449638) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 8117423158830949711894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584194637)) (node (node (lf 9731956877) (lf 11543101484) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 8191183108030599725068) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8191246169420499304480) (lf 130305886822541) (lf 130305886822541)) (lf 8523849793)) (node (node (lf 50031738740763) (lf 1135006070465806388) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703145) (lf 7969840194643703595022) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311307415701) (lf 7969840213335401267248) (lf 119311307415701) (lf 119311307415701)) (lf 3326247)) (node (node (lf 86441664369572064459407374) (lf 12885606464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 8117414150532183326740) (lf 69823216672799) (lf 69823216672799)) (lf 69825364418639) (lf 3178841))) (node (node (node (lf 1646761) (lf 1106032) (lf 1646761) (lf 1646761)) (node (lf 7046766629) (lf 846764697520144416) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 8191075029336124031002) (lf 7047028805) (lf 7047028805)) (lf 7584211023)) (node (node (lf 10403094675) (lf 864785694911365164) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 7010429358823966933006) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858300559) (lf 7231952429390097743908) (lf 114912858300559) (lf 114912858300559)) (lf 3227913)) (node (node (lf 120409073901723) (lf 12080431156) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 6124994653782087483412) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 8117423177522647384120) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 122608365592731) (lf 119860458373196) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575929) (lf 8191345242015231868948) (lf 4362575929) (lf 4362575929)) (lf 59930430971941) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 119860995244116) (lf 12953329817) (lf 12953329817)) (node (lf 869298094524989600) (lf 8560009908611962896406) (lf 869298094524989600) (lf 869298094524989600)) (lf 108807456308923179341512744)) (node (node (lf 11611021453) (lf 1134993975837835294) (lf 11611021453) (lf 11611021453)) (node (lf 12550774955) (lf 7674485122781442850828) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 6936714450018637217824) (lf 13758980291) (lf 13758980291)) (lf 8389566565)) (node (node (lf 84023517546408279848181766) (lf 98959670804526) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538930286613) (lf 8117261024846317568014) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 8117360117232259432486) (lf 1712209) (lf 1712209)) (lf 3326229)) (node (node (lf 846764701211852940) (lf 704566) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100906021045) (lf 7010501419716539875348) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245001371) (lf 7969885255928744820796) (lf 122610245001371) (lf 122610245001371)) (lf 3178821))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8191183113528157863958) (lf 125908377182403) (lf 125908377182403)) (lf 614443)) (node (node (lf 927828394254614662) (lf 918821192918990878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390292621) (lf 8191075021639542636556) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 7010609512704666730528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389501021)) (node (node (lf 10268893333) (lf 13825065006) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 7010555459613533536270) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076869) (lf 8191291208715307974694) (lf 51133264076869) (lf 51133264076869)) (lf 3277089)) (node (node (lf 52231030448159) (lf 125356808634426) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738356211759) (lf 6936804515414115024916) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353243) (lf 8191291221909447508030) (lf 16980353243) (lf 16980353243)) (lf 3490127))) (node (node (node (lf 335897) (lf 12080685108) (lf 335897) (lf 335897)) (node (lf 92370185240710) (lf 16912466044) (lf 92370185240710) (lf 92370185240710)) (node (lf 927851487757353094) (lf 8117450180428713984022) (lf 927851487757353094) (lf 927851487757353094)) (lf 7315693613)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943850287122169870) (lf 8191201122429109239820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 8117540257918819696672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 211114689167424)) (node (node (lf 10404369013426501148682) (lf 105565196386356) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953526425) (lf 8117423154432903200782) (lf 12953526425) (lf 12953526425)) (node (lf 118761551593620) (lf 8117504237917893689392) (lf 118761551593620) (lf 118761551593620)) (lf 3522861)) (node (node (lf 122606352326811) (lf 12885737536) (lf 122606352326811) (lf 122606352326811)) (node (lf 12886466746) (lf 7305766418486741418004) (lf 12886466746) (lf 12886466746)) (lf 12913288357382309134366) (lf 3293529))) (node (node (node (lf 1812045835) (lf 1032199) (lf 1812045835) (lf 1812045835)) (node (lf 11342766245) (lf 846773493613166640) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8560081968405024210970) (lf 13490512069) (lf 13490512069)) (lf 7449927727)) (node (node (lf 46732801122323) (lf 113261241024556) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995944616) (lf 5682272792713718054926) (lf 105564995944616) (lf 105564995944616)) (node (lf 131406606508239) (lf 7231970443788607258660) (lf 131406606508239) (lf 131406606508239)) (lf 3178765)) (node (node (lf 12684894363) (lf 1026919679543509044) (lf 12684894363) (lf 12684894363)) (node (lf 35738222026805) (lf 7231799298206673846292) (lf 35738222026805) (lf 35738222026805)) (node (lf 1549287205854838808) (lf 8117450199120411656248) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3309881)) (node (node (lf 122608365592719) (lf 13691125836) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362543137) (lf 6051225692985136201750) (lf 4362543137) (lf 4362543137)) (lf 107598678076771388835266596) (lf 3506533))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 1135019264740130892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691389105) (lf 8191048005539336503318) (lf 106115691389105) (lf 106115691389105)) (lf 1062977070777794724)) (node (node (lf 10403045515) (lf 6862963501421172195358) (lf 10403045515) (lf 10403045515)) (node (lf 12416524453) (lf 936852083230507068) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 8117423161029972967450) (lf 14564270277) (lf 14564270277)) (lf 62129856913457)) (node (node (lf 10182981059645284720644) (lf 1135001672419557420) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3691421747) (lf 6789077437138304417806) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 8560136017098110894116) (lf 122609439694991) (lf 122609439694991)) (lf 3162383)) (node (node (lf 12684845197) (lf 12482723894) (lf 12684845197) (lf 12684845197)) (node (lf 68723839311925) (lf 6936669407425293664276) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 8117540271112959230008) (lf 1794139) (lf 1794139)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 14227996756) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 7305658333195195957270) (lf 13624729795) (lf 13624729795)) (lf 15638241449)) (node (node (lf 43433863667727) (lf 810734801861902366) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417261) (lf 8191020978444014092300) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8191102054232423186464) (lf 13893197963) (lf 13893197963)) (lf 7852433461)) (node (node (lf 1253401) (lf 442414) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 6936696425724523053070) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858317001) (lf 7674674288259443916838) (lf 114912858317001) (lf 114912858317001)) (lf 3293463)) (node (node (lf 990895282853150860) (lf 8456634422) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559213) (lf 8560027921910960783380) (lf 12953559213) (lf 12953559213)) (node (lf 122060489179290) (lf 8560226102284798001212) (lf 122060489179290) (lf 122060489179290)) (lf 3162439))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 1026940570264436826) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 7674692293861860409366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958091)) (node (node (lf 5435957263) (lf 125354929586206) (lf 5435957263) (lf 5435957263)) (node (lf 130303739076749) (lf 7010510422517748121612) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8560136014899087638560) (lf 112713566560397) (lf 112713566560397)) (lf 16980476124)) (node (node (lf 12416393365) (lf 16912449582) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 8560081961807954444302) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 7010591507102250238000) (lf 64327672045589) (lf 64327672045589)) (lf 3227941)) (node (node (lf 52228882915343) (lf 1026922978078392378) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576148511) (lf 8117396136133673811988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 8191345268403510935620) (lf 1826911) (lf 1826911)) (lf 3375445))) (node (node (node (lf 1384581) (lf 112158642372613) (lf 1384581) (lf 1384581)) (node (lf 1384489) (lf 846754801915494414) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8117540252421261557782) (lf 1646665) (lf 1646665)) (lf 15906676941)) (node (node (lf 14027202705) (lf 11543167020) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 8191291194421656813580) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806791) (lf 6789194542823244169252) (lf 61028331806791) (lf 61028331806791)) (lf 3293443)) (node (node (lf 12550627475) (lf 116560312827956) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 8117504219226196017166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775721031) (lf 7010609525898806263864) (lf 52232775721031) (lf 52232775721031)) (lf 3375413)) (node (node (lf 122606352326799) (lf 1135012667536048192) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356228145) (lf 8560145015501272629268) (lf 35738356228145) (lf 35738356228145)) (lf 122610177917086) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 1297071879269629976) (lf 125358150811726) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115557105825) (lf 6493974572352735019030) (lf 106115557105825) (lf 106115557105825)) (lf 13208364209916567371846)) (node (node (lf 1155085) (lf 837756396002197534) (lf 1155085) (lf 1155085)) (node (lf 15637881001) (lf 1044938474623098940) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 8117504225823265783834) (lf 15638143177) (lf 15638143177)) (lf 7583965233)) (node (node (lf 14295441557) (lf 11543642156) (lf 14295441557) (lf 14295441557)) (node (lf 1482805) (lf 8117243010447808053262) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 8560145024297365651492) (lf 131406606491791) (lf 131406606491791)) (lf 3293455)) (node (node (lf 12684894357) (lf 954875276826345526) (lf 12684894357) (lf 12684894357)) (node (lf 11658900736126696718380) (lf 6936696429023057936404) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 52232909840411) (lf 8117423179721670639676) (lf 52232909840411) (lf 52232909840411)) (lf 3244349))) (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 1135023662786642004) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 6936768487716607623190) (lf 55531042086981) (lf 55531042086981)) (lf 892971)) (node (node (lf 81605370723245044590043142) (lf 837756399626174494) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538393350181) (lf 7010438364923710062604) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 7969786161343779700768) (lf 51132458688581) (lf 51132458688581)) (lf 15638143161)) (node (node (lf 5972893719) (lf 1135009369000722478) (lf 5972893719) (lf 5972893719)) (node (lf 103366442524836) (lf 8117288046444081840142) (lf 103366442524836) (lf 103366442524836)) (node (lf 114912791199888) (lf 7969840207837843128358) (lf 114912791199888) (lf 114912791199888)) (lf 3244315)) (node (node (lf 34636831121435) (lf 918836586081779770) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091061) (lf 8560036929110215540756) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605901) (lf 8191345264005464424508) (lf 68725718605901) (lf 68725718605901)) (lf 3342663))) (node (node (node (lf 598023) (lf 3473791) (lf 598023) (lf 598023)) (node (lf 8412526040113757855876) (lf 138553766936676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834058006599) (lf 8560136009401529499670) (lf 47834058006599) (lf 47834058006599)) (lf 1941613)) (node (node (lf 3288604689) (lf 1134993975838375966) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 8191147079233580695564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 8117450185926272122912) (lf 121510062301325) (lf 121510062301325)) (lf 139104060407996)) (node (node (lf 14564139161) (lf 8456634414) (lf 14564139161) (lf 14564139161)) (node (lf 11511056563710617616408) (lf 8560117990604973473806) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762974726246480931749908) (lf 7010609521500759752752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227943)) (node (node (lf 52231030431767) (lf 918839885556187200) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705567) (lf 7231970434992514236436) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 8560289163674697580624) (lf 69825364451407) (lf 69825364451407)) (lf 3424599))) (node (node (node (lf 1646737) (lf 917509) (lf 1646737) (lf 1646737)) (node (lf 7046766631) (lf 936831192509579286) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 6936696432321592819738) (lf 7047028807) (lf 7047028807)) (lf 15906480301)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 5903624714399380570126) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929465414) (lf 7674638258362913259556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3383707)) (node (node (lf 14698373275) (lf 119858847760436) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 8560289127390813863950) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 8191201146618365050936) (lf 52232641372183) (lf 52232641372183)) (lf 3408183)) (node (node (lf 122606218076311) (lf 954875279644983372) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592305) (lf 8191291198819703324692) (lf 4362592305) (lf 4362592305)) (lf 811075) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 13825458254) (lf 10805829785) (lf 10805829785)) (node (lf 869299194305118368) (lf 7969714098252183502870) (lf 869299194305118368) (lf 869299194305118368)) (lf 62129454243941)) (node (node (lf 9887797121270329483268) (lf 981871586225537054) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959791659) (lf 6493893502061884063756) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 8191345245313766752282) (lf 6107553867) (lf 6107553867)) (lf 811059)) (node (node (lf 47832447049751) (lf 1135001672419770412) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 6789095451536813932558) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 8117540260117842952228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3227925)) (node (node (lf 14832607393) (lf 112157702848566) (lf 14832607393) (lf 14832607393)) (node (lf 139101174472891) (lf 8191075026037589147668) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584816600607743361050) (lf 8191237177614407335996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522881))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 16912449622) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681115943859833552900) (lf 6936804516513626652694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 909355)) (node (node (lf 7600770206283894702214) (lf 864777998329970718) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307651620) (lf 6936696424625011425292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 7010591498306157215776) (lf 44535388872717) (lf 44535388872717)) (lf 1007707)) (node (node (lf 3825475609) (lf 105561572507694) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163456660) (lf 8191093037137563779086) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 8117423167627042734118) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 52229017165847) (lf 12482953274) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738356244527) (lf 7969786154746709934100) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 8117459209618201296958) (lf 14832853205) (lf 14832853205)) (lf 3490125))) (node (node (node (lf 204817) (lf 11543814188) (lf 204817) (lf 204817)) (node (lf 88858040197222780681601030) (lf 1032294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 8191210135125922136086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605)) (node (node (lf 10805715087) (lf 1135001672419229740) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 8560117989505461846028) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 8117504229121800667168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523751489)) (node (node (lf 10404224882845061103626) (lf 102266661453876) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526453) (lf 8117414147233648443406) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 8117414165925346115632) (lf 121510330671253) (lf 121510330671253)) (lf 3375405)) (node (node (lf 88521357615255) (lf 119859653066816) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216607263) (lf 8191201126827155750932) (lf 69823216607263) (lf 69823216607263)) (lf 52232641437727) (lf 3211609))) (node (node (node (lf 7379454317793767374980) (lf 16912523388) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 990879885596262432) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 8560009910810986151962) (lf 5973352521) (lf 5973352521)) (lf 7584210991)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645356941328) (lf 7231790287708884205582) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609573945543) (lf 7674674287159932289060) (lf 122609573945543) (lf 122609573945543)) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 12080513076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103366643761306) (lf 6789077440436839301140) (lf 103366643761306) (lf 103366643761306)) (node (lf 1549287205854937160) (lf 8191210153817619808312) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211577)) (node (node (lf 105014031999119) (lf 981896877409255500) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575921) (lf 8560280123490093989908) (lf 4362575921) (lf 4362575921)) (lf 57731139018789) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 981901274516242516) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 6789140491931134230550) (lf 1597507) (lf 1597507)) (lf 13282128667113555558440)) (node (node (lf 13758505101) (lf 86869874688030) (lf 13758505101) (lf 13758505101)) (node (lf 11611234443) (lf 8117206980551277395980) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 7010501426313609642016) (lf 14698520779) (lf 14698520779)) (lf 8389566549)) (node (node (lf 711652314142883974) (lf 837768490630152238) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 64325524332597) (lf 8191048001141289992206) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434573) (lf 8191147093527231856678) (lf 62127843434573) (lf 62127843434573)) (lf 3162391)) (node (node (lf 990879889287708812) (lf 14630469686) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107373) (lf 7231862348601457147924) (lf 12685107373) (lf 12685107373)) (node (lf 122060556427466) (lf 8117459208518689669180) (lf 122060556427466) (lf 122060556427466)) (lf 3195205))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 14630568026) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 8560117995003019984918) (lf 117111747322053) (lf 117111747322053)) (lf 109412288176133264657432618)) (node (node (lf 1187857) (lf 113260301500446) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 8560009903114404757516) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 7231970441589584003104) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389500989)) (node (node (lf 10805780631) (lf 14227767342) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 7674638246268285353998) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672078421) (lf 8560226090190170095654) (lf 64327672078421) (lf 64327672078421)) (lf 3293473)) (node (node (lf 17044242358287) (lf 12483084346) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356146207) (lf 7010591491709087449108) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 8117540274411494113342) (lf 14832804045) (lf 14832804045)) (lf 3211601))) (node (node (node (lf 598041) (lf 12885991488) (lf 598041) (lf 598041)) (node (lf 92370185240710) (lf 125352782200932) (lf 92370185240710) (lf 92370185240710)) (node (lf 927851487757353094) (lf 8117459187627968741398) (lf 927851487757353094) (lf 927851487757353094)) (lf 8389501005)) (node (node (lf 11879456909) (lf 810742498443296812) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943849737030778894) (lf 8117423153333391573004) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 8560262115688654241824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162371)) (node (node (lf 10671579283) (lf 864790092018352180) (lf 10671579283) (lf 10671579283)) (node (lf 864792845361676440) (lf 8191210130727875624974) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 120960574849172) (lf 8191291214212866113584) (lf 120960574849172) (lf 120960574849172)) (lf 3408175)) (node (node (lf 88521357582479) (lf 12885819456) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565935583390) (lf 7674701299961603538964) (lf 105565935583390) (lf 105565935583390)) (lf 122610245034143) (lf 3342681))) (node (node (node (lf 2885787659) (lf 1106046) (lf 2885787659) (lf 2885787659)) (node (lf 11879653543) (lf 846777891659677752) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 6936804518712649908250) (lf 14027399367) (lf 14027399367)) (lf 8523735119)) (node (node (lf 46732801155093) (lf 927836088755142700) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318323159184) (lf 5903633721598635327502) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945487) (lf 7674692301558441803812) (lf 122609573945487) (lf 122609573945487)) (lf 3195149)) (node (node (lf 14832378011) (lf 98963563528244) (lf 14832378011) (lf 14832378011)) (node (lf 33539064504365) (lf 7969669061156398088212) (lf 33539064504365) (lf 33539064504365)) (node (lf 1549287205720621080) (lf 8560172056890246201400) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3326265)) (node (node (lf 7010483411371519295630) (lf 138552156323916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362477601) (lf 6789095455934860443670) (lf 4362477601) (lf 4362477601)) (lf 130307766132933) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3539303) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 13825130574) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8559982887014198624278) (lf 106115691389089) (lf 106115691389089)) (lf 127558718357668)) (node (node (lf 11476787339) (lf 94568603549726) (lf 11476787339) (lf 11476787339)) (node (lf 15637749925) (lf 972880880249536572) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 8191210137324945391642) (lf 15638012101) (lf 15638012101)) (lf 7584161873)) (node (node (lf 12147925139) (lf 119858310889516) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 6936651389728249266190) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491847) (lf 7231979450987862016036) (lf 131406606491847) (lf 131406606491847)) (lf 3211535)) (node (node (lf 14832328845) (lf 102263037575222) (lf 14832328845) (lf 14832328845)) (node (lf 68723570810925) (lf 8559982885914686996500) (lf 68723570810925) (lf 68723570810925)) (node (lf 52233044189211) (lf 8191345261806441168952) (lf 52233044189211) (lf 52233044189211)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (node (lf 111063963566275) (lf 7674593214670058078230) (lf 111063963566275) (lf 111063963566275)) (lf 128108407095464)) (node (node (lf 81604190059559036492267526) (lf 10603642910) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055131661) (lf 8559955859918876213260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 6789194540624220913696) (lf 14698504387) (lf 14698504387)) (lf 1908953)) (node (node (lf 1677910037) (lf 8456159278) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593222676) (lf 7010483402019495477262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 8117396146029278461990) (lf 114912858316945) (lf 114912858316945)) (lf 3326231)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 6789149498030877360148) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 8117540273311982485564) (lf 1810525) (lf 1810525)) (lf 3211591))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1135026961321525338) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 7969840199041750106134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958059)) (node (node (lf 2214731789) (lf 10604118046) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 8191102043237306908684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 8117423164328507850784) (lf 121510062301381) (lf 121510062301381)) (lf 16980476092)) (node (node (lf 14563877013) (lf 1032238) (lf 14563877013) (lf 14563877013)) (node (lf 35737953558581) (lf 6936804512115580141582) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 8117396151526836600880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3309861)) (node (node (lf 52231030431771) (lf 102263038017594) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705591) (lf 8191183112428646236180) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 8191345269503022563398) (lf 52232909938767) (lf 52232909938767)) (lf 3424597))) (node (node (node (lf 1646725) (lf 112158642372615) (lf 1646725) (lf 1646725)) (node (lf 2751782949) (lf 846758100450377748) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 8191345243114743496726) (lf 4899528773) (lf 4899528773)) (lf 15906676909)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 8560226075896518934540) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523106831) (lf 6936768495413189017636) (lf 44535523106831) (lf 44535523106831)) (lf 3416479)) (node (node (lf 14698111123) (lf 8412670159695316156468) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 8560226076996030562318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 7674692312553558081592) (lf 52232775720983) (lf 52232775720983)) (lf 3424565)) (node (node (lf 122608365609119) (lf 105561572900928) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738356228129) (lf 7305793440084505690132) (lf 35738356228129) (lf 35738356228129)) (lf 14966964382) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3260777) (lf 286739) (lf 286739)) (node (lf 1297071879269629968) (lf 13825261646) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115288670369) (lf 6789122477532624715798) (lf 106115288670369) (lf 106115288670369)) (lf 13208364209916567371814)) (node (node (lf 9887652990688889487364) (lf 864777994169073694) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8560118009301034123428) (lf 972891875365814352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 8191291202118238208026) (lf 1663051) (lf 1663051)) (lf 111225344864161882050265136)) (node (node (lf 14295670933) (lf 138550008840236) (lf 14295670933) (lf 14295670933)) (node (lf 33538930286643) (lf 8191029986742780477454) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125297862) (lf 8560172045895129923620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326223)) (node (node (lf 14832378005) (lf 13690830902) (lf 14832378005) (lf 14832378005)) (node (lf 106115557187765) (lf 7010483405318030360596) (lf 106115557187765) (lf 106115557187765)) (node (lf 104576584825608357357961290) (lf 8191210156016643063868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277117))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 14630469718) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 7674638250666331865110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 909411)) (node (node (lf 113810124972175) (lf 9297996769550045495326) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055082509) (lf 8117243009348296425484) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8191147090228696973344) (lf 42336231399437) (lf 42336231399437)) (lf 15571026104)) (node (node (lf 2214797333) (lf 102263037575214) (lf 2214797333) (lf 2214797333)) (node (lf 103366442524820) (lf 8191075022739054264334) (lf 103366442524820) (lf 103366442524820)) (node (lf 114912791167120) (lf 8117414160427787976742) (lf 114912791167120) (lf 114912791167120)) (lf 3277083)) (node (node (lf 52229017165851) (lf 918836587021303866) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980091053) (lf 6789194534027151147028) (lf 16980091053) (lf 16980091053)) (node (lf 68725718556749) (lf 7969876249829001691198) (lf 68725718556749) (lf 68725718556749)) (lf 3375437))) (node (node (node (lf 204805) (lf 3506559) (lf 204805) (lf 204805)) (node (lf 1368103) (lf 15301853284) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 7305766419586253045782) (lf 56630687948871) (lf 56630687948871)) (lf 7584194661)) (node (node (lf 5436088337) (lf 86869875228702) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 8560081960708442816524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 8191237162221244547104) (lf 130306155323533) (lf 130306155323533)) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576596) (lf 138546921832494) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511056563710617518104) (lf 7010609502809062080526) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510599237829) (lf 7305757426680649449520) (lf 121510599237829) (lf 121510599237829)) (lf 3260711)) (node (node (lf 52231030431759) (lf 116561118134336) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638307647519) (lf 7674692292762348781588) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232909873183) (lf 8191345279398627213400) (lf 52232909873183) (lf 52232909873183)) (lf 3473751))) (node (node (node (lf 1384601) (lf 1089648) (lf 1384601) (lf 1384601)) (node (lf 3288670245) (lf 999881587292880918) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 7010483408616565243930) (lf 5436416069) (lf 5436416069)) (lf 7584211047)) (node (node (lf 1812127763) (lf 864785693971841068) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 6789068429939049660430) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 8191147092427720228900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3178761)) (node (node (lf 102815008776339) (lf 981883682330198068) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222637226) (lf 5903633724897170210836) (lf 104466222637226) (lf 104466222637226)) (node (lf 12617996333166656897046) (lf 8560136028093227171896) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3424567)) (node (node (lf 105014032031887) (lf 13690912844) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592289) (lf 8560226080294565445652) (lf 4362592289) (lf 4362592289)) (lf 811043) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (node (lf 10805829777) (lf 1135020364117442638) (lf 10805829777) (lf 10805829777)) (node (lf 869299194305052832) (lf 8117288050842128351254) (lf 869299194305052832) (lf 869299194305052832)) (lf 62129454227529)) (node (node (lf 11610988683) (lf 10603577374) (lf 11610988683) (lf 11610988683)) (node (lf 3959808043) (lf 6936615359831718608908) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 8560289133987883630618) (lf 6107521035) (lf 6107521035)) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 94566456623148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 6936669404126758780942) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 8191345250811324891172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3277077)) (node (node (lf 14832279693) (lf 13825065014) (lf 14832279693) (lf 14832279693)) (node (lf 103916399665325) (lf 8560009907512451268628) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 8560172059089269456956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 1032278) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289283) (lf 7674674279463350894614) (lf 117111747289283) (lf 117111747289283)) (lf 811083)) (node (node (lf 927820697673220230) (lf 7822338308443889827870) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 90673421238059478307651596) (lf 7674566187574735667212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 8191183119025716002848) (lf 51132727140365) (lf 51132727140365)) (lf 1007675)) (node (node (lf 5972959257) (lf 13690830894) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 7305658328797149446158) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 8191210143922015158310) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 34636831121423) (lf 119859250413626) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244511) (lf 8191147083631627206676) (lf 35738356244511) (lf 35738356244511)) (node (lf 139103053766861) (lf 8191246185913173721150) (lf 139103053766861) (lf 139103053766861)) (lf 3408207))) (node (node (node (lf 335889) (lf 1089582) (lf 335889) (lf 335889)) (node (lf 88859811084653856798556166) (lf 16912449648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 8560145016600784257046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8389501029)) (node (node (lf 11879456911) (lf 94566456082476) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 7010609501709550452748) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 8191291205416773091360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389533761)) (node (node (lf 10404368998033136959498) (lf 837768494254080052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416622761) (lf 8191201123528620867598) (lf 12416622761) (lf 12416622761)) (node (lf 120960776315076) (lf 8191201142220318539824) (lf 120960776315076) (lf 120960776315076)) (lf 3440941)) (node (node (lf 88521357615247) (lf 981890280339488832) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405471) (lf 8560136008302017871892) (lf 106115691405471) (lf 106115691405471)) (lf 69825364418591) (lf 3227993))) (node (node (node (lf 1138699) (lf 16912539772) (lf 1138699) (lf 1138699)) (node (lf 7046832169) (lf 846766896543399972) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 6936714446720102334490) (lf 7047094345) (lf 7047094345)) (lf 8523735143)) (node (node (lf 84672462880915) (lf 918828889500385324) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751766697) (lf 8191020979543525720078) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967751) (lf 8117396144929766834212) (lf 131405666967751) (lf 131405666967751)) (lf 3293449)) (node (node (lf 10805797013) (lf 138550545711156) (lf 10805797013) (lf 10805797013)) (node (lf 104466155389082) (lf 6936651393026784149524) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691760790363645214744) (lf 8560145035292481929272) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227961)) (node (node (lf 122606218043535) (lf 125358016593996) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953509409) (lf 8560289130689348747284) (lf 35737953509409) (lf 35737953509409)) (lf 107598678076773038304280644) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 9298140914424935563348) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4765294659) (lf 6936714444521079078934) (lf 4765294659) (lf 4765294659)) (lf 13282160193960348811304)) (node (node (lf 13758734477) (lf 810734797969588254) (lf 13758734477) (lf 13758734477)) (node (lf 12550758563) (lf 8190993956846249820172) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8191093047033168429088) (lf 13758980235) (lf 13758980235)) (lf 8389566517)) (node (node (lf 83573018345606) (lf 12080021550) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339638464533) (lf 6051252710184853962766) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396576851988690042896) (lf 8560081975002093977638) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211543)) (node (node (lf 990895282853200020) (lf 917558) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980091067) (lf 7674584206371291693076) (lf 16980091067) (lf 16980091067)) (node (lf 122060556427418) (lf 8191246184813662093372) (lf 122060556427418) (lf 122060556427418)) (lf 3227973))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 14630649946) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 7010609507207108591638) (lf 125907840344261) (lf 125907840344261)) (lf 1958125)) (node (node (lf 1140973581) (lf 116558836432926) (lf 1140973581) (lf 1140973581)) (node (lf 97318390243469) (lf 6493992581253686394892) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 7969840204539308245024) (lf 121510062301387) (lf 121510062301387)) (lf 8389369917)) (node (node (lf 12416393367) (lf 704558) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 7969786151448175050766) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076821) (lf 8117540261217354580006) (lf 51133264076821) (lf 51133264076821)) (lf 3326241)) (node (node (lf 34636696870935) (lf 12483166266) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956079) (lf 7231952420594004721684) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 8191327250706466537534) (lf 16980353237) (lf 16980353237)) (lf 3244369))) (node (node (node (lf 598057) (lf 12885426183) (lf 598057) (lf 598057)) (node (lf 92370185240710) (lf 138546787516518) (lf 92370185240710) (lf 92370185240710)) (node (lf 109964519030918) (lf 8117504223624242528278) (lf 109964519030918) (lf 109964519030918)) (lf 8389500973)) (node (node (lf 14026940557) (lf 9297969755648862617644) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8191210129628363997196) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 8191345248612301635616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195139)) (node (node (lf 10671579275) (lf 112162266251316) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 8560145012202737745934) (lf 1531963) (lf 1531963)) (node (lf 990910679573102740) (lf 8191345257408394657840) (lf 990910679573102740) (lf 990910679573102740)) (lf 3440943)) (node (node (lf 105014166282391) (lf 138551351017536) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819316894) (lf 7969849205141493235732) (lf 12819316894) (lf 12819316894)) (lf 14967062734) (lf 3359067))) (node (node (node (lf 1812062219) (lf 138546921832455) (lf 1812062219) (lf 1812062219)) (node (lf 12416524455) (lf 855787289937690684) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 8560117997202043240474) (lf 14564270279) (lf 14564270279)) (lf 8523735087)) (node (node (lf 10182836929063844724740) (lf 116559775957036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105564995944592) (lf 6051207674188580175886) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 7969840206738331500580) (lf 131405666967695) (lf 131405666967695)) (lf 3244301)) (node (node (lf 10403094669) (lf 98964503134260) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860085) (lf 8191029990041315360788) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 8117504242315940200504) (lf 14564368585) (lf 14564368585)) (lf 3359035)) (node (node (lf 8191075032088930599054) (lf 13691240524) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96716463925156082222497824) (lf 6936669408524805292054) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 128108474179749) (lf 3408231))))) (node (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 10625612834976808763408) (lf 119860592590926) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691323553) (lf 6051252714582900473878) (lf 106115691323553) (lf 106115691323553)) (lf 129757741613220)) (node (node (lf 13624270987) (lf 774706004842872862) (lf 13624270987) (lf 13624270987)) (node (lf 12416589993) (lf 990895278759051324) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 8560145018799807512602) (lf 14564335817) (lf 14564335817)) (lf 7584161841)) (node (node (lf 14295408787) (lf 981879284283686956) (lf 14295408787) (lf 14295408787)) (node (lf 3557187619) (lf 7010438366023221690382) (lf 3557187619) (lf 3557187619)) (node (lf 122609439662223) (lf 8117423166527531106340) (lf 122609439662223) (lf 122609439662223)) (lf 3244303)) (node (node (lf 14832607387) (lf 12885426230) (lf 14832607387) (lf 14832607387)) (node (lf 11658630518499585720364) (lf 6051252713483388846100) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 51133398212635) (lf 8560280143281303289912) (lf 51133398212635) (lf 51133398212635)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 14228111444) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8117315072439892623382) (lf 1613893) (lf 1613893)) (lf 893027)) (node (node (lf 81605370651179753903570950) (lf 7084387480700872769566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 24741897609229) (lf 5903633720499123699724) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 7010555469509138186272) (lf 14698504331) (lf 14698504331)) (lf 1908921)) (node (node (lf 2214797335) (lf 864793387331960878) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 7674566188674247294990) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912791199944) (lf 8560118003799113007142) (lf 114912791199944) (lf 114912791199944)) (lf 3162395)) (node (node (lf 18144022454295) (lf 864793391492759610) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980123837) (lf 7010510426915794632724) (lf 16980123837) (lf 16980123837)) (node (lf 51133398294605) (lf 8191327249606954909756) (lf 51133398294605) (lf 51133398294605)) (lf 3227975))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 15301656676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 8117414151631694954518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1663147)) (node (node (lf 3288473613) (lf 138549069316126) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 7010555458514021908492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 8191210140623480274976) (lf 130306155323589) (lf 130306155323589)) (lf 16980345020)) (node (node (lf 12416458905) (lf 7517028398) (lf 12416458905) (lf 12416458905)) (node (lf 31339772813353) (lf 8117396132835138928654) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 8191183127821809025072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162407)) (node (node (lf 34636696838159) (lf 1135009369135480890) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 8560117993903508357140) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364451415) (lf 8191345275000580702288) (lf 69825364451415) (lf 69825364451415)) (lf 3473749))) (node (node (node (lf 1253521) (lf 15301910628) (lf 1253521) (lf 1253521)) (node (lf 3288670247) (lf 846759199962005526) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 8560289131788860375062) (lf 5436416071) (lf 5436416071)) (lf 16980484301)) (node (node (lf 1543675923) (lf 837764096207568940) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 8191345237617185357836) (lf 62126769446959) (lf 62126769446959)) (node (lf 61029271347279) (lf 7010555471708161441828) (lf 61029271347279) (lf 61029271347279)) (lf 3514795)) (node (node (lf 12550627467) (lf 12080300084) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 8117540248023215046670) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106488855) (lf 7969840217733447778360) (lf 48934106488855) (lf 48934106488855)) (lf 3473717)) (node (node (lf 87421577519247) (lf 954875276960628812) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592313) (lf 8560172037099036901396) (lf 4362592313) (lf 4362592313)) (lf 827491) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 13825343566) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7121298999747529801888) (lf 6936696430122569564182) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13208364209366475784230)) (node (node (lf 9887797105876965343236) (lf 918821190502826014) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 999920070199853148) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 8560226083593100328986) (lf 5302231115) (lf 5302231115)) (lf 958563)) (node (node (lf 7822230218758660702340) (lf 11543756844) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 8559964868217642598414) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 8191291207615796346916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3178773)) (node (node (lf 12684894349) (lf 1026932871938015286) (lf 12684894349) (lf 12684894349)) (node (lf 106115557187757) (lf 7231844334202947633172) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608357357961242) (lf 7969876248729490063420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309885))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 15301640278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8117360108436166410262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1007727)) (node (node (lf 113810124955787) (lf 837756400565698590) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538393350157) (lf 8191029985643268849676) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 8560081971703559094304) (lf 51132458688525) (lf 51132458688525)) (lf 1024123)) (node (node (lf 3825410069) (lf 12885426222) (lf 3825410069) (lf 3825410069)) (node (lf 101167217803412) (lf 8560009904213916385294) (lf 101167217803412) (lf 101167217803412)) (node (lf 114912656949392) (lf 8191201136722760400934) (lf 114912656949392) (lf 114912656949392)) (lf 3490079)) (node (node (lf 18144022421519) (lf 113262180548666) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 6936768486617095995412) (lf 1564735) (lf 1564735)) (node (lf 1567303803656110156) (lf 8117450202418946539582) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3440973))) (node (node (node (lf 335877) (lf 3539327) (lf 335877) (lf 335877)) (node (lf 30239724216359) (lf 917606) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 7674701301061115166742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389533805)) (node (node (lf 5436219409) (lf 837764092583591980) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994343) (lf 8117396131735627300876) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 8117459193125526880288) (lf 121509793800333) (lf 121509793800333)) (lf 8523849841)) (node (node (lf 1269787) (lf 12080037940) (lf 1269787) (lf 1269787)) (node (lf 11511056563710483300376) (lf 7674692289463813898254) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 121510599237781) (lf 7674692308155511570480) (lf 121510599237781) (lf 121510599237781)) (lf 3309863)) (node (node (lf 86441664369572614550798358) (lf 954868681635692608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216672815) (lf 7969840197942238478356) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451359) (lf 8560289170271767347292) (lf 69825364451359) (lf 69825364451359)) (lf 3490135))) (node (node (node (lf 1646745) (lf 917511) (lf 1646745) (lf 1646745)) (node (lf 3825541157) (lf 846761398985261082) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8117288053041151606810) (lf 5973286981) (lf 5973286981)) (lf 8523751535)) (node (node (lf 10134659219) (lf 9298023798844391161900) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 6936642382528994508814) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858300615) (lf 7010591500505180471332) (lf 114912858300615) (lf 114912858300615)) (lf 3211529)) (node (node (lf 102815008776331) (lf 125356405981236) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222637210) (lf 6051207677487115059220) (lf 104466222637210) (lf 104466222637210)) (node (lf 12617996332616565440534) (lf 7674701319752812838968) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3473719)) (node (node (lf 122606218076303) (lf 112157702930508) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222010401) (lf 8560262109091584475156) (lf 35738222010401) (lf 35738222010401)) (lf 1876069) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 12953329823) (lf 14227783764) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 8191075027137100775446) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129454227497)) (node (node (lf 13758472331) (lf 1026907583170330654) (lf 13758472331) (lf 13758472331)) (node (lf 11611234467) (lf 7010402336126691033100) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 6789140497428692369440) (lf 13893214411) (lf 13893214411)) (lf 13651140117477859147826)) (node (node (lf 84023517438318590189256710) (lf 1135001672554086444) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 7010456380421731205134) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 6789194543922755797030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293461)) (node (node (lf 14832607381) (lf 14227767350) (lf 14832607381) (lf 14832607381)) (node (lf 12685107381) (lf 6493992585651732906004) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350171) (lf 7674737350748855124028) (lf 122610379350171) (lf 122610379350171)) (lf 3490115))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 138546787516502) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 8117396137233185439766) (lf 125907840311491) (lf 125907840311491)) (lf 811051)) (node (node (lf 927828394321764486) (lf 112160789856286) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 90673421238057828838834188) (lf 7969714092754625363980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 8560118000500578123808) (lf 51132458639373) (lf 51132458639373)) (lf 8389566557)) (node (node (lf 5973155865) (lf 112157702848558) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 6936768483318561112078) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 8117504232420335550502) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 52229017165839) (lf 981886981804605498) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823350956091) (lf 8560081965106489327636) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 8117504245614475083838) (lf 14832853197) (lf 14832853197)) (lf 3457359))) (node (node (node (lf 598033) (lf 8456093703) (lf 598033) (lf 598033)) (node (lf 88859811120682653817520134) (lf 1032304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 7969876227838769135638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315693645)) (node (node (lf 14026940559) (lf 7527082324569524437036) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 8117414146134136815628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 8560226086891635212320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 211114689265728)) (node (node (lf 10404369013426501148690) (lf 837768495193604148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526441) (lf 7674701296663068655630) (lf 12953526441) (lf 12953526441)) (node (lf 120960776315028) (lf 8191210149419573297200) (lf 120960776315028) (lf 120960776315028)) (lf 3457325)) (node (node (lf 105014166282395) (lf 125357211287616) (lf 105014166282395) (lf 105014166282395)) (node (lf 105565935583390) (lf 7231979442191768993812) (lf 105565935583390) (lf 105565935583390)) (lf 69825364353055) (lf 3277145))) (node (node (node (lf 1006739467) (lf 1089662) (lf 1006739467) (lf 1006739467)) (node (lf 7046897705) (lf 846767996055027750) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 7674638252865355120666) (lf 7047159881) (lf 7047159881)) (lf 7449927759)) (node (node (lf 1220629) (lf 918828890439909420) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 8559955861018387841038) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858267791) (lf 7010609514903689986084) (lf 114912858267791) (lf 114912858267791)) (lf 3326217)) (node (node (lf 10805797005) (lf 12080627764) (lf 10805797005) (lf 10805797005)) (node (lf 1548349) (lf 7010438369321756573716) (lf 1548349) (lf 1548349)) (node (lf 1549287205854937112) (lf 7969876246530466807864) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3277113)) (node (node (lf 122608365592727) (lf 13691043916) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362543153) (lf 5903651740395191353366) (lf 4362543153) (lf 4362543153)) (lf 107598678076773038304280612) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 6936723451720333836310) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 13282160193960214593576)) (node (node (lf 7527046280383705464964) (lf 6862999530218191224862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550758539) (lf 5903624713299868942348) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 6789149504627947126816) (lf 13893198019) (lf 13893198019)) (lf 7852564565)) (node (node (lf 86871620378758) (lf 98963563118638) (lf 86871620378758) (lf 86871620378758)) (node (lf 33538661720085) (lf 6493974567954688507918) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226540187664) (lf 6936804525309719674918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227927)) (node (node (lf 990895282853200012) (lf 16912449590) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953559221) (lf 8117306064141126238228) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253801626) (lf 8117504244514963456060) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293509))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 138553095848026) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 7231970436092025864214) (lf 125908377247941) (lf 125908377247941)) (lf 1941707)) (node (node (lf 2214731791) (lf 10603905054) (lf 2214731791) (lf 2214731791)) (node (lf 130304007577765) (lf 7010501415318493364236) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 8117414157129253093408) (lf 114912724082829) (lf 114912724082829)) (lf 114852565098911132447113276)) (node (node (lf 14563877015) (lf 14630469678) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579666835947558) (lf 8117360104038119899150) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 48933972254741) (lf 8191345251910836518950) (lf 48933972254741) (lf 48933972254741)) (lf 3178789)) (node (node (lf 52228882915351) (lf 138550948364346) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823350956063) (lf 7674674278363839266836) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 8191345265104976052286) (lf 16980353229) (lf 16980353229)) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 12886007872) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11275657350) (lf 138546921832560) (lf 11275657350) (lf 11275657350)) (node (lf 113263121064070) (lf 8191291199919214952470) (lf 113263121064070) (lf 113263121064070)) (lf 7315497005)) (node (node (lf 11879587985) (lf 810742499382820908) (lf 11879587985) (lf 11879587985)) (node (lf 26941189365801) (lf 8560145011103226118156) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 8560289137286418513952) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 12550660251) (lf 113261777895476) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399003) (lf 7969876223440722624526) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775721043) (lf 8560280138883256778800) (lf 52232775721043) (lf 52232775721043)) (lf 3457327)) (node (node (lf 122606352326807) (lf 12885934144) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 8117423157731438084116) (lf 1581121) (lf 1581121)) (lf 122610177917086) (lf 3391835))) (node (node (node (lf 9597722763) (lf 774706000413687838) (lf 9597722763) (lf 9597722763)) (node (lf 15637749927) (lf 882808887701962812) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 8117414153830718210074) (lf 15638012103) (lf 15638012103)) (lf 7449731119)) (node (node (lf 10182981044251920580612) (lf 11543429164) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105564995911824) (lf 6124994650483552600078) (lf 105564995911824) (lf 105564995911824)) (node (lf 122609439695047) (lf 8117414159328276348964) (lf 122609439695047) (lf 122609439695047)) (lf 3260685)) (node (node (lf 12684845205) (lf 1135006070600597556) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860077) (lf 8559964871516177481748) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 8191291218610912624696) (lf 14564368537) (lf 14564368537)) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 112157703061580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 7010456384819777716246) (lf 106115691421873) (lf 106115691421873)) (lf 129757943210180) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p24585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5e4168696902f20ac34b479790521a5a37bc8230d2d18ee40d863a8deb205c31d441f8f2e107a02fc6f700bd1bbe37a805e8ddb1bbc02f46e18dda017a007c6e1001d1b8e371800e8dbf1b7c00746dd8dba003a3c3c7870f2a213c36643638d6a0d8a1b4c6b506d10d9635a836486cf1ad41b346bf8d5e1afa366c6b10d99164635985908b2b1acc2ca458d8d6616322c7c6b30b1d164e35985928bef179c2fb45f98bce17e2211c047084538ae0218e9a948b010473349318cd6395a489c0331c55116e023845a85fb010c17e44ff808e13fa12ec27f04b90986022826088bb011c22e4461808e118222cc04708b1117e023845e84bf011412f4245806a091205ac041016902e602080b8823b010c08e41218086048208fc043023d02de02080b68163010405840b3808202ca04fc031013d043e019810e8237010c08d4243806a090a125c0350495091e01a8246849300d41244443806e110a220c0370881111e01b8446888b00dc2224449806e1122477c6af14891b6e36d800e810f02c404280870c91234e02f80fd0e221bba277c4ef11a624c417188ee91a70b9c17588d289df278c4a482e11225108e27784229db3196411682b29daf28fc2e788c6948b1acc3588a449dab28442e88a329da711f42418424993b32745c9831d19693b465ad8db909ca36d2767c35306653b362f4867904a218323bec12f1c4d1bae375877c9d9738f416b4ec98d3219542f386af0fe21d8c41b85f90646150435f4ec78ece1d5e41087569bc70a546f14ec58a6a171c2c747b790421eda761c6b5052a0f041b14ec186421fde3fb88210ecd3afe3fa88310ea93af63af87829d772c8418e8aea9bf337e434b4ea980be3aa40494eb990421fda75bc51f041e1efc40e87388de320bc378805e9d6b1f0410487910e79229e44683c9114d3ace3fa883110753ac609e80729d5f1f4438dc8330e35209641c88250d2d3a2e1048e8b0e3d3ab606582109c271f4c388c8350e211f5652085ab13f91bee3ea882f1d4d0bce37d8e1305e523a61be88e491bf237c1be88e89d5711bc2bd4ea99d0e1bba753c73704213a9650c85ad13e127a62d585a913d13a8e07381169d433a8450985c514693a862e385cb14093a7e5208a070ba228b274eca3f13f6169c5124e9b827e046a74cca591d2f28fc2e38a3282b3056437d4951860a0c244a8476d90621db274ac5c103453a4e35088279062209c34b4e91905e1f52747c7330e0720cc3814e8d84121f54745c82f0e6d3a2639b82088f771eec743c8350df53a160a480df00e53a0e07080729d030fec107476b8efe1daa3a1c82f0e8539fe0a580729cfb0a5c0134e7b884215526efc15f0736377a73cc6b3061205446f6858f1cef1e1c3ca87e69ceb16f43614e7381be08723e5c8310f951ed6338851b0c761ed427547b98fde1ee2738c0e300e539be3ca87869cdb1dbc400c821100138ce35a83c51c6539ae35a830907860d8a734c6e5106d38de2f48e369ccf03540594e6582260d02305c44d0c15398e24b84d29cc312140394e5f893616c42d04e5b9cb60dca393c8330e4d397639c86f38de6017a72dc6470b41205639b8775905e1dd23dac81510721ed23bcc7ed0ef11bae37587529033206431d4e59887e134a72ac66b1ca9395e14c839b1cab027416447dd908a1f72729c5bd0d8d39461ce8e4f8cce128e2df86c885fb03cc09042f985fa01a417c449f8946127c013460f8bd2183a726c4971c89204e37588130c75374e31d82d7102a20e43ad47e58fca374c6ff46e78dce1f92725c09d05951f7e41c87de9c93127424c80268a5714ac3ef4e478ffe21223d8c8210f6139163358e1a9c8714cc2d3858c9c8319843004e3f8cca386a71ec75d0fff20c43ff4e3b852a0b5a71cc28f05c60b5a6eecddd0c7538de226860e9c5b1b3471682d69c6b18ec3f18821103138ce18483629c630a5418483689ac31a2c3428d609c5f1f7442288368ebf20843af4e2d8ebe20844254e2b81de043a46ec8db11be1b3c46e4e2987c60d22713c34d00be1ddc379c81d0de5116e210845a84b7011412d4e25806a09e4111824684b3011413d82589c471c440acc8350e69055e0ac800702ad38860628206809f015402780790119387e345851e9c3b00cc0a1807284bb11fc12e44ff89fe108e21184589c370a643244e198296122c70a4e17892e192212ec04504b93856022827d00e5384e41a876084bb0974012845c9c2311ec707c4f30a593836023847f00e5335e343868b19ad1d0641a87409c1709e4704c04504460972703c04504f6097a3d1c8330f45381614c82cb030a0dca701c6610d8938061ab835900e537fe35883d10d9937f624480729bf737ec35f88370dd61df441183630c6e1a5a6fdc6270c561a5c1b18df9904e20c43c04df587aa37d26fbc0670b011b96422877c8a571b9442345278a4e01ac2954df585320e3c1b84de18bce1a8432c8de09be70e4c1ea86c50c820db2365c3710c821b2a6f8c49b0b4137be086819c8f270d4c19646e98dd21e4a6f6c15106d1073e08981ce9bd712842cd4de98942168a6f3c43f0c0d3796423877f90721dfa6f1c30506c5378611685f89bbf0a641b84ddd907220526edc30906cd376635985330b521632421c8451085375e1a98dd5821a0cb26e9c6e710993746033806d0601) (q (ReplayFast.packedGroup 6 0x3f5627b85289c2f111422086631c2d3f4e0d280b09fa300a406486e08bf717ec26384429f3b3e743764fcf8c82191c26c4fcd891214ba7e5c329021d14563d587248a1f143c28a498587660ee44c24fb19f621cfa7e4c0e30a5d3f1e265852e9f8b03742964f6380da3d8a006c115001a094a7e1c1610b393b1624d8ec49f8318f432184d89f1f16147c74fbf8f221c627dec07100d214b27ddc28105953ee623586f0899b18fc32382c6897f12fc26686489f6f118c2974fb581a23ece03f80b49f631d1c12a4a3b81a228ea7d7c7130e0d3eb62fe84449f57035c27b80b49f53039c07f4fa7800e02327d2cf6501fd3e8e07480fe9f43208c7cfc71d1f3b1c4407f4f9b8e8a1c5a7ccc3390442095a7c8c0771f213e5e74387049f2b03f47b681169f270ce44c34f91814e3e44382472b81da055408b871f0e553e46743808e9f1f01e404681550e4e1be27c6c07f01a202ca7c5c4a10bb6168a7c4c281048d3e1e086832d06620a0c1224f8586060d141904f83835e049c7bc80ed0e0e1c7c08b4e61806e398251dc07f013d288651085a91475287629a853114393e062e38a389eff37e44144f7d81da04527bdc0c1017e32a27bcc07d014d3dde06680c3163d3dd6015802f005a2e6a7b9c14704393d5e06a80869ea31bbc3f6861e9e6f11e4422456d9ea216e452a8a571ee63d442dc8a550b66288c34d86af14ae26744a08f6b1096212440087cb146214c4089856d0ae23cdc4b983031e66293a79bc3530d5a3cdc52749e39eae278a7b9c6d113b53dc609d811e816f034c05b4f6f81fa3db6388871c9ed70f4c7a74f5d87323d727b4c3031e513d467a88a3c9ecf0e441b74ee38d363b8a7a1c6571e853d9637f87149ec7019c17f4f61892212ea7afc973149208b44854f5d8d8a19041b94f579eae297a7adc6d114ad3d6614c839b06d93d5e3688a54874b19a41d286c4906b19f441a4f55845a1a842fb4f538c720da27a8c1a50b0617827a7c67d0d993d361be8828871f0e3c7864f4b873e3752415c3c7052a20aa7a4c0c501253d1e0a883669e8b08b419048f58cb623d27a1c42b0bf13d061288e649e7f1dc434b4f3d8eea0d3a79dc3911bad3ce631a858c9e571a7432e8f2a9e6f18447664f358cb627e2799c6751e5221246ff49478cfa251a798c3030d3a3ca2418c65b1c5d1f960a888310b1e18cc3f24f2f84821802796c7e10dce209c426862d1bfd23d632e88f49cdb09447668e6d067d3cae1c286be9e5317a441349c587862712793c10d0ab13c9614f83709cbb39741034f238c8e0b22790c13f023d3c7e3b486969e3b09f412f4f1b821a155a78cc0670a5d200e1cd88029e2f090433286069e2b126c7844f1385260c141b34f118cd20eb43644f0f893616dc2d046cb873a1b2a786c29906d93c2e11b82c69e1319ac04e84d89e0f1a8c41347958f2a1ef2782c10d0b013c0e0b58e5a9e0305ac1c88e5a8f8f1ec43e34eff84fe096a216c42d0f22017a77ec6610d853bee0438510887b198c21e85fe9df30e9c77bc5b90d8d3bd635883cb060a1b3441288469de71b9c40b4ef18cc217fa70fc42b1c3d3bbe04180b09ddb03cc775c13d0235200e14c83728f9f0a1c1ad47b9892614d43fe88030fbe1ee43e7859509da06ec2b74ee9810602e26f6c6571bd9387e2d38e1f10193b9e120832a9dcb211c3ef880c9c5f38bc35f4ee38cba1afa770c5b1087e155276fc6dd0e0939663318e58948b020c5224edd810602ca76dc63f0d853b162d8859a9d5317d4751c5450f921fe274dc3a71c0539e6331843f0bfd399e06b80b69caf199c2df86c29c9714d42d58e438922163271cc281049538c614486249c5b124c2c64e2985ee0bd40394e1f8a8a1f143f04dfb81e6046a6f6c42b0be9378e32a86be9bb70a541b4485181aa02da287c6430a1d2116210845c901b1244406483980523aa23dac48f0f6920d63588e2c90671abc6fd40878082021a418c3c31cf120be1398e28905b11cc70f482b8d6a37b2414c6b51bc5208e01d8ea290431ac4762481f8ce638e240ec66b1c9520661e08e30901b1acc72145f58bce17d207ec02b01f908be016822e846300b41184433805e10ca217c02f085d10b6017842c886300bc218409180520242046c0290119023e014808e812700a404941178076045a08cc03b0231045601d8114814b00e405240a9807202a2053c039014d02ae01c80aa84ab00f412a4257807a095a129c03d04a5040e0158102820300ac08040ff805603fa405c6b51bb5114601f845088a700fc229444f807e113a22bc03f08ad115601f84548c1b17a430647f390721fca37bc8450ded003e40e800e8e9b20743a646ff903a1bfa3f7c81d10191c2640e87088f7f20743df46df905e1b7a3d3c82f10151e76417879c8e9720bc3a5471f905e1c7a389c82f0e251e5641787a68ee31e543b847698f2a1da23acc7950eb11cc63ca8730883f1fbc20f47cf8fde1f3a3e4c7ef0f911ece3f787b28e5f1fbc3974811904220623fac821103d1d9641887648f8b20c43e247a190621fd23c8c7910f41203e3c888108fb71e443ed47c18f221f023d5c7910f551fb63f6880e8f1f1fb43c7474f8fda1d3a3a2c7ed0e89206e3f688508dbb20d436e479b906a1e6a3c4c8350f111ca641a87288db720cc36d47eb90661faa3a3c8330e8d) (ReplayFast.packedGroup 6 0x30aa054cfb9187e1194620846d1886015c27b908b00fa2c12028c04b181e3ee461f846d1886118c8428541188e01447e38aa880a33ee461f80e900b61194620846d1886015c231807908521c14879404b9f7230fc2378c4508ca31042368c4308c6052487a8c4700962c1427b8fb30a521c5487180511839012e7dc8c3f08de31140a484651882011c2388c4b08da310c02b846300fa012c03982cd006a2aa460e80510e1e1c5438186ff2116023c254852880a33ee461f846f188a11c4625805b20f21aac619404b81d23ee461f8465188211c4625805b050a0a2c13f8289183a30cc60f8c2b063a0884863807d00a2012c384800f083602a287acfb9187e03a42328c4108da310c02d805708c6150407f870f0e2a1c0c7d98b0500fa43ce845852c9f671bfc7dc8c3f08ca31042368c4300ae118c27b85290952429c7d98aa8a1e313ec73350ef87f60842876c1a920cd3ee67dc8c4108d6312c23486a51889422e26f84f309ee31248458b049bfb0a246fe50eb85120bea874c0e10a5d439e27a84588153015c23182d100fa02a426f8458a137426c582508b8386029a7dcc42108c611722efc7351d0e1ccc38184a900ae118c03b808d0546439c15680a5183a177c8458c0e8bbf069425481b7035231245fe8fb9187e12dc62385970bbd3ee602d805700a2017423190e918823ee462590830bfa0a140128244a1d3118c21090872106311423b8c4aa1cf0b4460f82ad1c1630722a9c4210aa5439606b8528a1c700d426280e1187e11c42328c4b21263102870c65b092216ac25c4e8382763a0a3b5c30906821dac1b150df874e394a16cc67305b1436e2f4866d10251b2633086c8839f436c0e750dd871a1e4a86dc731109e37fa86cc0d31db91cbe397884c9f3f039c7cf50d7960a307c168893ea1ab11b420e84e121293ea60928fa8a1a71f5c2bc50d19e6e143a70bc45b0842385a867d03f0c35433625a90cb80ee432a6f3c6631bcd432e05e808ea193198c30042bb85761922863c71501f94316017846d0de5430e23e8072a10301f484050c18382420285fc47b09ee116285ec50703c63e3285dc0f3033142e637990b78e7208227eccfd9069d42d618e834e859b122c82442c5858a190416650b380ee10a602b8e870e22023c21480fea16314542295049829213f2811d0230411005e82482068027005c00984811d0542be2108479088142b62648528a1570524854c4830b01429e03c808ea14b049c0d38e8b022d428e1458072a0bb16cc2d047238ef21c8a7cfc1251f3e4172850c4870a5d427e0e98dfaa13b01dc05e80a6a137035c296509988fa116284bc0e720d542562b5844ea1270a147064fb9807e3ee200ac013002e01ca008c011002a01ca848c1eb20e1423e25b808ea11b121c845c0e10a514226243852ca10f121c2798458885b00fc20e842ca10b04b47d140058056084439a87370e221bc400280fea10717f42214fad890a3eb280fc279203d420627280a69f3b06ec16880a49d4b00ac7ce4e9d83da3bba048c0770966024227ec03101b201ca278c4f109fa19224f4c9e91d4a3a724f4c9e91d39061e2e081871c0541fe28085090c9141f60f58dfaa0f7159c08b507981d20c7407e5077855a024282dc26920b5182601e846b0c121bbc3a78256a0eb0094010844500de043a839c06b00d2111401282469c27049c07681a71d1604522bac0e9026214f407f8e130ae941c60798e2a9bef01ac6fb506f8bc2179425085a0a0db0a2c14186009f43049407381bf1f4141ae1048e2301fd41a623c850708b537f60718dfc8aa7120426285530881419e03e80a4a0cb19a41d686c4869704cc1a54f83817e3e0a4c3c9a5078a0edc4c350638f461142830c319025e03f282fc12520bb039c08a505b866a0d2282cc6ff0f19415e2438fc8a0ab1c5407f505381a201fc0585051806a00c4165504f80f20232826c8110f060d9a825c1171d5e15d2824c733208f1c6c08a50458dca1d8a821c6390b25410614282469d53195c2158ea8a07f1fb4377503d8902110a81dc481088940e6240903781ba13242974fc781ba3f1a81ac0dd0a5140ce2e888baa063175c502502f8d4217cc190502d891240ae071852ca05305a40b28026a04f171c4d95025827e0472811c7350e2203f2810c737041d244e09c8912a03f088c121501d853a0db280dc607050a17fa80cc663086e181a80bc66b0595405607080e30829404e56c8d01055a3552808c0db01c6135a807c16b0b6e396a1bac0d31ddd05c60b883750b47191c2d14ff988563fe2806c49b0b35402e0108246a0130e6436248319c9616ac4185007845a3ff2305c5e90c15401609e811e9d4f1bc475347618cca0b22178c0c705e202347438760a0070bac159500190221e5a7ffc66f1bfd3ff67c283031e3d3fee75c87e29ff317d425c87b38f661fe27fbc28504953fd624284489fe70c0c37b4ff185260d8a0e7c3d1039d3cbe2dd8f2e9fdf05247f6c0e104393fae082832c9fd3198c26984db0bfe0374311862100e53f9e2d98f1a9e5f10fc2ad48058cca3cba3b8cecd04a220143b883409fcb23f448285a912193f8e293852f01ae145a386c7ab0e193f860ed80b089bb18f432184d689ab137431f84d49d6b033475a851c9fbf0a741b94fdd81fa3f6e1a48fd98ef21c5a7ebc6650c01))) (q (ReplayFast.packedGroup 6 0x128a70dc637104908de1d482991c36207411b8c42a2ab10ac4dc42e785d60b9c4684f6f81ce04947b751538676209a8a8c2cb09b511262418448a29f00dc01a8606a29b057c1b74e1f8a66387a8a5c3b31135452624d84d8a28f050c08747bd8e261ef24f9c5ad0b5227ca8a2c6210881450e34d86af228314c479446378c6e1a4c1b1513f8942167a881c5a92205385e70b850ca27b11d428e513b83762da289cc67f10211d363a687388e43094c3a68720903f094440f47bb8f76147289bcd79035a2032301c6650c0544d605391339d1e08227b7cf6f0229408e074812d204544c6015802f0a9544be3a786e2a25b129c2528027225708dc1955129813a3f3c72a47b38f663d8240bc7c9102d3d862d38f60a24f18e41b35125888a1352615cc2b1af138f63c085930c6a209a306c2d71c7a183271ac5330ce60a5435a86511af238d4349910b8d6a1f843f388271cde18dc1b44d798b4e442a3dcc44d0f72182a6bbc095033d2ef66bb8bbd1af138d62d384911c69448e66f8b2f03923062165c63f0c8e0b2a890c03500620b1288fc17301e2068a88ecf17100a1214220511b892e136288cc02302e5441e2d39106a22f036c04f4e359c6a442a88acb23181e07246604d779af214f42a08d7696572cac60a81c919b9444e1f79111a22231240db8b04a22306cc0d78b54988b2e4c6224bbd977a14e45e04c45996a30340e48b209727311461c81b716052bae5b68b9303922baa553cab9152207245534395872a3c32887c5330b9a124c2ca4b01836e2c022d1c5a306e513462a08bdc8987130c2688648a1ff022c87f51078d3e10ac883910b8a66442a886c3031de5442e2488592a2131bdc3f851079ff617e2269c63d0c86134a880c483088943e65a98cbf035e311a4a5d0f92202110246ac94b11aa2452867c475219d44160a2810e9df719143238efa92970bac170894a9af3360c5e1853f1af1440e299859291ab0b9c46a5101a1f201c424282430c0143fe32982b4a1fb135426c80371c9143ee3598533104943e6303901b048543de400860ea1eb0a541848251067e0b5c879c75f0edd3c2e14b8f0aa1cf03bc08d45f78caa1a642fb50e38936167a86bd0c720521672863c4a50b35430624d809d216719ac26d50a5894a129c8148027020a0672765c2511d96426a826cfdf1006091280bc6b52099400e1bc864d20061bac7f85003845a0a4c8014f898cd6405c7c482c8a12f0dec84b509b8c263b327f8c30506f63fc284bc30505260d8c3c187810eae1d94350822d1db20c8416e8343082100160968004a11704b48595083824e425a70bc4791c2d10b6232842c8c1309ac304506b825a41aa840c47b0a593f760978fdca0f7120429747b98b9a1ee2796c6b11e593cce3588f328f6b19443da424187520902214c469085141e607690a4a0ef030c8604f9d80fa3e720e7c5d5039d409e81389b48fcb173c3f24e1f8d3e387a625c30918951c26234870880a304bc0284e8380863a0a80cc12f20f13f2e06190809f73031c83b4fb3825641ea048c0c301213e4609680fe9ef702f47c8456d8b8615b27adc6d51eb5107e2f5841e905b033c4164f7788fe11622a7c2850a9d17ee24485fa9d0311fc87344a38756128a73fc485210539f60a18fca8c1719dc3054e0f81863dea6fbc0cf1eed23d632788f49047049441148198d6a206222dc47908b5108e23d842298970a4c1e28362988b06bc0d98b48988739240b1837298831b4c5134169813a126c2d084db0c9205940b484371cf9084e10a821300e50906120881d20320a6c14b8027020a0cc261fc49b0b6e167a615ce7706cd2aa629586cc8fd30a1c73f45778502090a2b9c57300b615da384c56309c2113a2efc07100d60bfa2d7c0d709f607bc76e454f8bfa091a214c5630af1106e06a8eee859b1914323851681530fe41034051863a040a025c0511f7230fc2368c4308c6426c0258bfd015206145548fb9187e11c4625846f188a1aac2368c4300a240b40bd8c0f186630ac1fb805b00ae084439a87370bbe3a1c86540a99f7230fc2388c4b08de31143558c3308da310c028902d18560fdc02d805708c6311c7e28aa9096e14b407080d7181e2c148658159042101467dc8c3f08e2312c2378c4500962ff43558c3308ca31042368c4300b6015c26f84f309ee31245828051181e0fe40db820f0e661c0c053800700ee2aa40c28c4702fa2dd42a0906a80a3012c5fe805102f6311a028cfb9187e11b462184651882012c5fe84f7160a13cc62484df00ae01440548177155212dc7c840a98b9e172451a40519f7230fc2368c4308ca31040258bfd02ea2dd42a084f7160a05dc55484b70b5e432c37f87e880973ee461f846f188a11946208471189611b46218463029e012c5ba8033028a0144706827f051230ac7078c49015214b4211818d09ee311c2cf858521ad02a660784631f7230fc2368c4308e2312c2328c4108de31140258b75028a01447078c49035a00cc706828918560a2c61983f5029e106429684f703fa22c2028c04b16ea053c7dc8c3f08de31142368c4301c203746fb854f033d012e02580e91f7230fc2368c4300b6015c07180e101ba035c6158c0f15522c140d490b30e6a3a02025cfb9187e11c4625846d1886016c02b804b181e014438787110e061cd4054902d21de) (q (ReplayFast.packedGroup 6 0x40fa52dca5b245e25f291dc9a70782262291ccf5b14b145fe3ac82b692af3d548bf8ff091bf237c1c2837f12ad40fe32a903e8fab1f5452c522d81be48b24a6c2e3129948de016826f1d4d48d6142848b0c4948ce18286f6a46324cc17188f0a45f08b448a522d83ba0872190c3050d420a4c1168ed91d8e0c82915c319063a33fa914c0c5244f04b410349dd93b61b3c4ee4ddd8cba3772849c0352125489623e902500461162911c27d04b5488651885c7147905c64de817114aa0e740b585c30b4505c60b88a5714621754462417194ae26f42e186d102e20f544ed4edf9dbe029a2cbc5970bc1487e1e58f6b1bca376a89ac0772269487619c8256a187011c86150f38722403a16dce6521e60b6a838c1e920e1486e09e907ca43336445e8853f1b49483e33c920ea42f0a1c17d4fb183522d6a7a9c5c70a6a3ec47a983690c67211c31986cca42b0c1434e8e688ed7044c3b5459f8b72167a909cff11bca46ea783c5331e0d45c62f39170902b2054108521186fe312a16bc6731d9a094434382d6a41f0f0476182511d7a0b5a8dfc3051e9a0df434e91bea41b382c12d827d06552d160d48b44a4172dd40d78aeea4132d3465c9207835e30f26e9cb45035e30ca170c28f05c2374a71bc6771c6d377e1ea8ddea40b05842d052038d2a0f24900c7871bb547465e785411b1d20ae35a882aa2a30ea48e8510b8cd64542398c7310b2920ae2e681510926442c3c187e310561a542ca47318fce1cc40e851ff82f6106286cc1d521b122661e48898a3fb0adc06382b29d6f04d40668eb6869304cc1088815069147ee6df81b516d1354e6a98b5305a234b2153c639054d37761478ddca2170a5489c4f0fa2161652719c1611e1d1876299842b0b4e152a25dc4910b4e14cc32b842b0d62179c8fa880d1c3e1f8c3f08eb90f6220443e28ded097612e433a854b04e211d406481310c391ece21587b31e851f363e6856e9bf31ac41848df91c650b6617182d8a3f3172472551f78c2637b281fc5ad1bda3acc35f4aa9871a0dba410c5c715522082153c2a70975187681f861ca3eb20347fd8f428603037c18051f39eca3ea28f8c0f323df020c0b951ed82161572851c489214547ae0518b0c9f1705847c54fe389023f8a8f4c3030d4620928f3c14900e611f4243850e8e3f09ec113825a89db1edc276400d8e3e1d2c00651e580ee02928f1c39d1ca547866f6842b0f65401e1c09006a3bf003c3968152a3bb19ac14c839b103a027421f82391886136a8d5cf2b070a08b48d5883aa3b70e5c6ea51d9884e03dc2ad51d78756394a752c0e71d49467e2de86c884430994110507780fa41da7cec0c11f393c562db8f149e871a7c7a1514d87aa45326f6c69f1bd93d5632c8f549d8319647aa822d1d813c462de8f109bb30c248cf8ec291373ca437a488d8eba0b5a314c3c31135189e1e0888c841714cc2d4820b0d7e189c31488270fc2376271ec5330b5238f28eac37b122d1f1e3e384baa29f19848a75175a24216dc8ba51d3874608e426651d1813a0b1271ec3c31c793b0e1848ec29f2b039c7ca51cf852a0d8a8e6c42108853d4e3bf87df1ea5472e0868f2ea09704ac8254f539ea616528e4c21702c206728e3c5e70cae47028e2c4430ab5470e32184daa3831ad433e8295102146fe8d58780a37b1ad4149865310213b96241855a8b973b94366452b9db6172c2954fb19cde213c3c286e70a6a171c36686310b2908861108fb104613b6e33d85cb0d99167e76d859ea37719ec2e886cc8dd71bac15a51b984b210628dbc0f1220946d64008ecca367025c24e84d88ec30a643b051b1827204728d7c2951cd1410e3728828a0131b3c51e4e3d86121acc0a890091c7a410a734c3631cd21afa8d6c63f0b4145d68ba81688a9f0a5c2a751ab8eca0c828abc5b722ad46a631e8fc109b6120429651a7850e38728d2c06705f5468e796858ea3430e9c7274dafa15e36ba8cfc2510f021db419f519d8a6614c45164f399fe223ca106c983079e24a2105c83b106e209c3ee8f3880a7082c029820ca1ef0f044a247cda1ee1f328b1c16122c5466e31686cca087410c1b45199873a057c1b8519784fe097a804c3c306120544885439987320db43209008a32b3afc76c519385ba0d0c20b519188f614ba8c7c7f7064541161828293045a0d9c8228322a31b0f2c7f8494b804600844a5518b8796462c7f8862d1bf1462e1e585d51c36211c366518993a6269477bc39d1ded461e2dc8efca30b194c32888f2a307209c3f0858ca3031ac42f48675200145fe37287f0a2fb16e48bdc3ab0d8d451e8a38412a273124c89c5179921e0e144bb51778c8a0b22806c5b7201945d63228e54a29b0e448a651738b8e22fa860c5b7218145c632688109e8f1b947a3516f833a068c0408172a2db034c059516b84f60bea8b4c9fb1422146c52a5165a2ca25728b3c16b1005414632384a5094e4144013516592e6146c4af51638942176c2cf51618dca3fc2873c13921cd374e2f4867904a2374a8aec5d51459183e128860ea0671f7c79c4e1b8d6a1dfc70d5031a06217548195031a06222fa716c67d22b914ae2958e2ca2bf0ef4494515ba2b6457c2eb85cf140d457e52085cd1425457633d8938a2b7232446085cb117545667da81fc87670edc1d98944a2af02740cf44a38cce) (ReplayFast.packedGroup 6 0x251e27985dc8ceb19d43378946a51f0a1c14182c4a0c3039c830528d89921102945c029018e1bca944c12b08d2159c2bc52878d16033c2904eaf825615e4757886c8f6b17a422687b4a307070492a46318c6218b48c1472181da06ec0aa458f8b9e163a006c267001a1c1c052800700121c82854c1450aa242a2942c0ed0aca045a055c4e9015544ce05e913323c93d3e1e48f4ea4f31044933c2810655442656e82b11a113b1e33a86cc8bf3179c18f8313221217e271bcf370a211f2e071902d087a14b23e3c09d05963c222e8c339002d0d6e141835a8adf00a401785a7092219443e38ec68a57036c17d433b8a6a174422686af237638dc29588490d6e1f2c794833b0add35361e78d4ca3cf17546ff518fa31e3782898c02d005e1a842fc4ec78a6644c2417c3231d8e0ada391c1bd02520cdc90a8723105d43b616990eca3bb0ce47b74459827a077408f421384be0984038802508b100c60188212a18700c4861512d8062479a86bc03123b908de0188236a14b00c489650298062435a7f4c03121493a0e0188e82988700c46214241806209023f4c0310fd105a601881689d0b00c48144dfd806237f2724c0311fd138a60188e289c8f00c4742449f8062127a70cc0311c9138560188e149c1b00c470c4e0180623832013c031004d01ce01880729a9f00c47004d4d84a238da59bcd4f1a9a139459b4de38d32378a71bce371c8e46ea738c031090e39c290ac12902293ade2398eb684171abc1054f078d663c1a7a0c3cd1e813ee61368fb8802f03b400b502f8cba40ba255c6af0955019618280649bbb0df490a462b8d5e3772153c62b054d46ae34e91aa9c7b1a6c71e44eb8a3613aa1dfc3d3077d4656149919486430dec19052598cba4962916c4072459480e33e92028c3b1a7c30e47b98cee1ee28f0c65723c11ece32b87b29bb30f046ec504586f64112883c657220d46be09291aea4bb03a48305121828e448254fc0d7153d113e232844e90ab11f442a520f81aa499a876c0bf21d9479605e91e486eb07541ba51b58286051435651758cc645d28d4c64323513bee3208efa9d9719b47654ec18d423b02822c6a12089414631f9050a2731acc89c442d805e10b28d9c03109160a2474251af81ce03f28d0c6cf10e945fe31e863f0a21453e0da81b116193fee4068ffb1bd9140e28585030c9144862068e729d1b3a342bc5103855e494a851c03121453ee61568fb9001208ba87dc5330cde0f1487d86972002211c73786cd0b160da2422c4831089045e0d38116a07702fc92e500b883a119421846ef805203243774f4585060ca48058e7c9d6306dc1044e2f805202f43704a9f89ee02ca054c133015119c60158029153d13ae247867109d53656329828f05c60aca675ccf91fee365255ec12b0252360a43bc1e91dd921ce711821090db04ac08b48678a3626ba430c6131375216e16282c9044a091a42cc03100863ac242ad02500461172429c69b0b5238bc881449d803e12748d98811a076136a375c403065918ee14986eb1d85019634e80648a930df47a680610f061a1c8da406586fa46ba031c11318bd00c6018887680c30a549074037996e0fec6a440358d423d12018c0310da621b2019c65924f100c6436885510e600d4018803310b500d6030806305fe0e9417d40318062214c1d691208063453c0308031006a00dc03282e310b6219c42c822d157a33a48d0852f10c212cc67544af8ae21522255c3850cb6179c11684af1bc212ac795883d0eae4a1440844ab895612dc8bf863a895f0e1432d87f10ff61e84409875910760adc2578f2aa50b12b415b528387923d32940c3031d2549ce21585ad1d65490e14989570d0e3b62817c3c506fe490a759cf2b1d66378225dc69f097521ce939887287430e4420a4033806600d41d0472b80761caa767d02f1bc10e861d08ece9d27179c7494ced855e33b293fc1c30376305a93ecb2d037e2bea93dc4b32195325e64b831f19612f060998bc09cd31974734525580ee02f492a91e4a4f3179c40987531db13aa634f8ea8a4ef195c1169106a32b3d541bd9194a4eb10ac6f052738d9e21b23ddd0cb09ca1eea8b5c0d522d53f5606b8fd4a4e3035417d51cd88f247327eac47b1fa940667cd9018a4df0704833492d877e24cc1da892c877f0f2c1df8926802f069c09380169ff3195c7fc526d8fb615e24f3c4b70a72279a858d0b1104549ae02b80550fda186a934c3091ea5499e0f980b0889f107422747218e420452932c0d51d39498e399820882b3056404952618516398292fc3f51d4d412e0d3904aa4bb06a489990eca4b701fc04181a0a09703b48254e1d851638727eec6cf133d0bc613382af05a20bc27cac1251f293bae07383391fb93a960ee8eea8e570494752470b8e9e1c2a2c2c5850ad61caa92cc37f0d7d495e298854aa13f04ec84f52559f2e0232510ca2114a13f8603f8fe0a4a701e4063808ca1df032c8775251896a024a923c0e9248d493e0ed821ca49b0334104524b807a09ac376524983be047a469c0e711a5491e09680fca48b0f0c1e6892ca4870c24734c2931cd149064e380a4a3ab419c4e3c7030e66081a4bfc8df138e47544bf523f8832104491ec21707b943d633c83c121e948c6037807106b5235646a923113c948e691c89dea45f0bac487503f8d3e)))) (q (q (ReplayFast.packedGroup 6 0x92e8b8884a83e3092c7fb83570d59018e031814f11720dc436385a503e225cc4bb866f1042259a0f8c8d700c71b1c03181811c06393c224814f11720dc41d281f11ca624dc1c9866d0fce28644828a39045a10ac67c8b9b063233c435583108fcf0dc472783931ca6380c1d285c7142e28bc93b88fe83e31b1c03181811c06393c2248571029e22e41b883a51ca60e4c49b891903e226dc3f38a19147208b42158cf917360c6467847e786e2393c1c986c70b4a12442c887e70dce39bc4268ff1132e387c4c8499786e2380c4cb49b783e20e9470180630ae21b1c72983711c9e0e4c48c88b9126e11240a785a50d560c4424885910fce1b9c737884d1fe2264470f899793ee3d744dc49919446265c4d888bd1ffe3d72188ca19147228f4215822d1a1a3414343840319d107c61d28e0300c615c43638e5306e2393c1c989190d8a190445c893702f606140a7919906220d0c4c881f1082a19b416e89b7136a425c51c49b793ee0c8470f89b0923324244828e1f11f90c46362864123320e943638e030c7a22e449b83711c9e0e4c0bd8e530302053c31f8413083207b40f888971f9219b418892990a262464716920110cd24de1258357050247fa336cf5d06e2393c1c98e03144e263c336837b05263fc43c18eb9060a30ac93a8a428cdb270c93b89b680c7437c3368a1900c6170c336893711ad26ee0f885e0926f0dc472783931c060e944828a39147a24dc2158f5d1bc219bc3f888430d99235e45c896a8cdb018c2e1814f11720e9433688d90d8e169446b84910b221f841d28e031212179c47188fd06063c1a336c6c71c9e018c2e1814f11720dc436286410b4a27bc24885910fce1b9c737884d0bc246644ff8ff113763b1c33649ff92ee2134763897093ef287c4c08a4893df22e41b88e4f0726257246bc8b906e2393c1d2839311ad018e1d28e0300c624242f388b9029e393c729898f120a1ac447988fd11b2238c3518d790a6644324c7c3a5121d23862e388fe912307b40ea841480c70dc44708e0311720e941ab824b0d8e06144c88063029e394c0bd8891082a27bc4c789f592d6171c4b3498f93560f548138937131e171c51749ef91720dc47018e4f1eba289c4bc8977072627bc4e08a571c6a25124f7ca43131e26da4bcc69f0d4625e2448c6c50c7a0d5c31f8e4f074a100c93888909357264c8ae88c08cdb294c52b866d13f9264e2e791729323123c20191091b19123e2479012930319bc2e5448f891e0aac1588aca891f33b456040639c9e149c70188b9074a23841ab824b0d8e06040a783710b4a018c64d848f08060f544c0839325320c4449b8867123212442c88e771bb52606293916511b2368468782ab1ab5123e293848e926f241451c898f1369018e8ad8e0311c20d6408f88b9074a0d5c12586c70302053c031448f97c2363468489811b71018e727852711720dc436385a51c06018c1c99299062224dc28d848f1492267451e88c514ae28c42c886a10a6a3cb24c7c37b1d3d260618f916480c7149c8b2894f12ce018c45049379936282c50388bb1426265450286a10a6a468a48cc9410a3624e2470ce030d8e0e94356817b0832225c71848b9a1be0d4c19583530d8e0e941968109031a106445c86ad112e160240ac277026620541a748b986a61b1c1d28e03065a063420c8281112e189244ec51b11f11fde01a87f71bc1225e035807105f5219e4de88671351224e449868b0d0e323a449cc770d0a31e2448c5130a2e40548c8488f8d0e356a1b8c3af1c061b1c1d2837111720d4c209818d065922260f3819890ff21fc4d09245119121fe43f83c507a222a243fc983079622921b8c3a50d8e393c70186c50c82394c77c83af11c208347ae919906e2053c444887f114a0f4c491487f879e0f4443f888f1126225c93b88909113222448c83d3113922261e783d1111123861a98413031a0cca106c20d138243dc4d0420d841a0f241e289228c530f1431448b9849609241ab8281203a48fa1c9c3a51d36211c3bf8f391d36212c45c830311c2260475c83931c06264c4c78613132123861d288e091730e9447989f71d3622e44258eb90c2626a41c98e0313e922e6424876d135627fc4c98df313de22e47a089369d3727f47508ecf06f63fc43c1875713f2490c74d4ecf93f226a433783930d8a19043668ef713e2173c8cc88b69d373a6c4fa4ea1874a23ca74fc30512ae3fc430887830f021ab475c876506863b3a64dcea11d3d2f5e5f185f317ad11262a68448971b32cc64d831d171902d605a81fc9237300c0d78b1a919f01c403685809107220c1e988ce913f246c1e9889ea53712448e3529799ee358c18e8bc8a4bf3ed40fd51f7894a129c01346f584e6497a336c66d0bd2194c7ae89c10d6a0a4c8fb86f509223be452051f7a1be289c3d083a71c0647dc52646138c263d520b6c16d06dd183e33c860e9ebb0e4c94b86c712ee3d740c09292a52f0e4c70192969a032f4c18e8d00a53336845f5831f1a1d4a5e77c8a4121be289c52683930d8a192c72783a5121e1acc2f3822d13fa12447a18a57128a1fc41478673102546661ea91989d4710ac7518f42a52b0e8c0cc4f1980de3c625d0c977062b25141e0806486232e84188831517a52e865d083131a014a4e1cf87929d270c1474952918b8e28fa772cee50aad) (q (ReplayFast.packedGroup 6 0x3e52560c1b7035e319a521c1b7035e2df251cc1af155d0d260658bef15ee2f8c09a8348943f287c08187150de64a2c0608a90943f04c40928c1293ff271c05348d5824e04d45bd452d95ee01dc5524355835e06d462a41e5806e04340f24037801204340e991d7006e0d5478d44ef85060cc21aac0e1090e14b40d082dd0a5e0d4c7b981d9028e07541aa90c3059a395427786cf11a900de086803690e70fcc1fd8cc287c323ac171892e87af04b40818e231d590cbe06b907a84a703cc08e41e181c214bc83d81e080131a1c00441d3821a068c01bd0390ab5002616e800903a632dc06580370a6e04345e3812d06160baa0e9c3f703a604a41398009021a0c2c29b832f04a62e521a4c2d324810cbe09482731d5a3cf439b41d387ee09cc1858537159600246ea839f23b604341858b7f172a032c099832f17560d245c283d717c604340e943d782660f8482d41d383a60f5a1a4c10d1756032c139830b05de2f8c19a8348865f0434705832e87c31dd40d590208763037429741d3819606940f981d315ed0bbe0f482fc85d721cc08141e59f8e40e40f0c4870ab1074e16891d480130434185853700122f1c6ea818f02f2064c5698c7d1b0e031c074807902021c5437f90a7211e12a425a8d7b1b02038483d400987ee0c2c13982ef025214dc08691db001207840e9818f02f2064c17581e504a73f647d441e5954a2e145f980ed04a6031c1eb81a503ca3e3c5fa42eb87c23ea438a86ff05d63ea438a86ff04e6287c19b8adf07620ab47058d0a83a7074c00449278d162b92175c2eb07c60ec2391c10d03223b9449343e197c62e14076872287632b7c9298c8685df09cc00481e123b60bbc1fb8537021a0ec41f041d3821a074a493d0491e350f861f08b7e85df09cc00482ef07ee2c321d8c12f06162b02177c1e1021a2dfc5f18c7915ee0b4c0e9818f02f22a945c2918304a70ab47058ba283c304341cf81d39c160cca004c1d304a6349c29b810d178e3ea4387870306160b744ff80091aea07847a591db07ad07860eb81e118fa3e745a54009867a00247b78d6d037a05e463e425387ee14dc0e982531f521c5c3bc812905ba27fc185834e84a70fdc0868bab1e963e4c0e940099f521c3c3a3833d059e3dbc12981bd001231f40bb8ad3055e031c4c541d3a3b604340e98bc716fe0bbc1fb83b092431a2c5f643b1821a2eac63c8af705a20ec41f08be287630cd449042ef82760e7c10b8feb0235074e16e89ff061614dc0e983df073e085c10c8feb02362b2c61d41d3a3b60c2c29b81d307620bbc52143b187ee074e51c91db061614dc5a78c3b1a4e290c1678c791696030449383c30762074c63e80e920ce3ebc0804c798276034c9274c77930e24ca5a7c2dd13fe2c361858537159704bc560cfd9020528e616e89ff23b60c2c29b8a3914860fdc50f4a439aea30ec1f0c1dd07b50bbe17583e105de35b40c7817915a631f482780e90dfa1c4c0804a3987d626248eb89dc943f04bc7ed810293eb27d44bb4a1b90463db47d44a0b86a249e2503c4a90a6e42ba502c2bd222d27fe4ff8a0504ea099c6934a0593fe345c1358d4893ff09a413b82731a3927de65a826919450fbe18c831f19dd0e1e1f78319070d12fe25f809e93df3efc80549e7826648da4e1c26f216926e62b38fb30a2a11524dbc78f070d26be792802693570c141bd919523263b02313cb2318d606ec60743b18762189a006c2d1001920864cb8821034e06b45864997932e208493e499796222fdc0e48c70932328344d789391bb226524c5d1f3011922d625b853913ce22d4089898a931f10d401342db84a2174c22682da930702fc5a7496f86a6104a49ec0db242d24de70c8e448edf0544934467f828e038485144ed8cca192216dc0a30cfe399416d876f0c7213b248cc4811f912426233909491ff03b42398eae826f04c409a813717111c3627290770e1a114223fc04708fe387247ec0dd090242b2472c0d70082052c85148e18446096246bc1490b0122e625085b30b352186705832a904306a493f481780da4692406c22d1db23afc7a147e78b8e20323d9c8e3022623fa336c8e11209192e49e85c7127d0aa618282a88bfb11cc2bd444981aa01ca1d2c9ab119228d42e48a4086e317f47fb431195462b4418e8ac080c70e9c03142a98606260a13fc04504fe01ca031cef90552380c51c83a505520c444f7806306e21b143208e5308920dcc4da4449845a0dec1498ff112ae1e0c75c87571e863b643438a1a874b0aa41d28904872714c440b92568553018c362864106e60e4c1548e0314990e4e154839306220dc42f38449060a3fc43c08f0721be289a224c9c105530e4c4f784910d660c4445c86c50c961b1c2d28e031c9e0e9422490df0cda179c350822d137a19bc4d8853308563d0c75187b30fe215c440981f110c20aa46818ff519d519b61c984491c0626e2224d0df06e20c447f887850dce1e0c14989ef1c063ae424886b3089220342e39275145d112650f8a230cde45c21c9c31113de263c1c98449060a0e9486f8e031212179c336880d11f919b63f08f0711f911262e383a511fd0e4e1d288e4862322e41d288d9117225ac03186c50c820dcc45c897321be22e4701831112de22e44b185e705261acc45c86c50c961a7c4a78977061243ea188c8b912a5) (ReplayFast.packedGroup 6 0x2a4e5498bad062e2e5a173c0cb05cd2b2e33582c889df18f48e1403789de00da558cd59156203045b14ac986a60caa558cab11ab1177e56485de958309cc72e4abb95761a2c5604ac987460bea560c6851abd2aee6ac86871b912ade03b89fe87db0fb41fc8d42956b324c0d38c6495232b045488b0e956331746be8d3716c60036094800c813f020404f4aa58076316a4d7d01d02da26ba550cc1919be06fc6394a9981de46c2549c921063e0c6467148bb916e146c45d400d867200321a4c03b06912a460d98b6a943f04fc12949dd9e6e156a4c5c289006105660ac8e209307125c859493da18e3b148e242b985720b0432449278c7e3c8a1f0c63d22ed04061f0810088bf11f422f40158526405a008c015002205ca490cce51a820c745d748939866358c19e8d1e85770b0c15d45f58d4217d482187f0912304b472e421d843a2e1c5c48317171521d64488875179a0c7467d489190ea0c6418b8b9c90ef2e3464e81cd1d762c7243accf3177e0c7c6b24873807e00f401c8b348d930074364478f805600bc0148aa0869300fc1a4410182022db40948b8883c308440f08208803f007c88c478d8f1a069c0d68c668f1b30140d98c948f171e2c6b78c4f067234c23c5c78b186a0cd4612478b866e0cf4691472b866e0cf46924713866e0cf464f4017866e005a338c8b70ce22302364c02102e519c62d588c68c1301f44ff4585819a00ec09390c5216d14be19c8608848b00ec122452b836e2be2174c03b05d113be06584ee89fb03344c14449866a302201bc03709dd0fce0d381b1036632121f0c12d09f900de0678036875309bc18e8aca8603059c01342e9807e00f46114245807a00e457f4045808a09ec0394215842a306c18f8c32843b325c18c831d1931085618c831d183907868898b928013043400485bd2526051a0eac4850c4904de09b8bc083a70af42954101825e04b40928c0c808311b4218403180821122004c0090752375c0048f11028d002601881d3042e0024069810d073e496c0584031821a155c0e9800901a601040a480310afa01ca018c72b03a6052400480d3021a08740ea86c9034100660df8584801300241cf8dd68013074c38980091e3603840a484870a5e01cc25181e080133c6c00486a91ba900260e987130602006478d8009042a0eac018400982f20ba400482451ee20eac1748009021a0c2c29b889307e603a408087150dfe19c43c583e1037630b23c5cb3b0d0a2d0a1f0c685219a357a122cacd0d0a2b2200cc10d1dca074c1228219031e03641f082e9003109160e980d9031e0434395878b048a0cc23c5c1d30e56036408685570063052410e81e10afa00c200cc0730022006404f8e791f0d1cae0e9818f07c10c9e1938b1f017a2ac2391c7230e5603240618a908e572ad405e8b268e47031406680bf15311c4e1f086c98756051a338c8b10daa231a0e9c10d03a6068c1d5839f028d14b60d781b3168113f6099812716e5074e0e991d7028d0bae02080d100e5074e086839f033a37540e9893d1122414a0e9c39f05d204340e983df00120c2c29b84fd09de0baa27ec39f127a3752277ce0f1bee2cea175c3f305d632a43428cae85d704b417543f3976e1a145d843e1821a13bc6ea438b963e302c0e48cac864f031405f8a9285db12a486542e98d4a3c6a0f0c85f0daa21d2004c0090d4e0782172c94305c624320f0c2e51ba9051e91c86d313b9010e2338d98806f0304593400985ba043429b8009006e14b444980430d0e0c2c4938921018e03a408087150dfe413c88182ad07c20c9c3458da280871a1c0f0818f032200dc29682dd11260024086830b0a6e248407481010e1e1c5438b87030f1e010c345802b1b92368c63086bd07e604941c582ed028d010e345830b0a6e043401b89210a5a0b7444980e902021c5c3c781e1031e06446e48da30d7a0fcc021838a848b128c78886c9013e00741224047808e11e40394147807603640a382e905561bcc68884630506385427e8d3b00823e745b24043808600dc0f0818f1b4600241558d1105061c8a296c1e1006e04340bd817902ee1a1c1858537124e248434580c71b46372435e83f3055e0e2c3c5878d0e261bfc7d3810083c300dc08685370d0e335c18581e112410f863458d1087af07bc8f74355855a024a1a4c03916110b9e06080c7152100de01b82e587520e7c17383e083cb0b4c92a41e187f60f5a01bc10d006e16ec0f080370b76149c26f85bd00120434185853703ca06641a484870a9a14bc05d80d705ca21dc2968355131514b62968ab685cb0c2c279909115760d54343887316fe2f5457b8aa517d22f9c01d8127035e00a4157925508ca0b9472e434983ca00dc2dd852709be043418585370692287c793907b0176035c56f8671156e1cac5694adf86aa14b634380cb10e62fd45bf852d15ee06cc0538e8f00a5287e08681e5033200dc2de800910ef0b7443b84150d0e21cc4ee9238869304340f28199006e16ec29385b3061614dc27d8a1f06922aee55b898b8d0e30646618b2f157603044c54ab78d0e2e521a4c53706920d56343887307ad0d264dd868710e614b457b83550691287e08681990b763c6483e472b84ea287c5948afb08ee1caa50fc2750072287c23b8ab7197a304c4c5c2af00ee262a569ccdf19b6306459785650392))) (q (q (ReplayFast.packedGroup 6 0x21d410e80cd026e084439c87bf0a3a11cc0214873a43608341ee92088c0725d44bb86cf12e5130e04d816109863cdc77d44bf8c0612fc1c288e88c0725d44a9837f11b11346572842d168512fe486837b137d0ec60b0817d168230cc1d8833386a60ccc1ee82bd081d0ec60b082bb013a2b945a0814f0b862d7c63983b1085b2d7c2d68b6b13f110968e885390a7a2f2a1d8c9bf0693250c44c8a58866316b41be89a8857705f42ab42b99152231c1be88a084cb30cc13285dd1376227c4f48c430825099606e85af02fa020461981610bca2ca4279889f2072109415c809f097e0894113833110e609945af83df0a7214f46218af317362f945c78bbd017e11a44f34265844e089425485e509e616bc15d8cbd16a2366467e8bcf1b1e34ac05f812d0a82099421642bb968231744bf888107ba13446d642b982c2179427985991682227c81c8b2901ba16bc0be8c33013a0ae415d8f1907622b947e68603066241f4231834911aa2b4c5afca2715ef2e1c5114ad38a7214f45798b8f035e2de246acf7507be2b4c5af8cbd1aa236a446a8af696bf31746398b5f172215046644b5f96be2f1c2a0837d17662fbc3438a5496bf315c0d78b5e98e725d42d6895c98bb28944d8837d12c5113e227820798ba081a227cc6f19b230546128ccf199603b4227851510d92d9e63881bd182d2d866498dcd18ca31cc6e24b3f821639842aa4207967e081c39987030e362d844ff8f79000e32446448fb318012d8658c8b6716162d84639c0ed1f6531a60f585e098cf04f41294c638212499c0394c61834a439c5954c5d826a049c6314c5592ca103a625ccdd15ce056606281589537031405f8a9a92cb068c0788964931f0f246ed429b8cd6249c72a84db05360a5c4c74c438a4a148c6a74c3b8cce4522466c48109b522ae45588cc986b10646194b3d8936128429347cb8f96149a594c4f90bc9271620c89559bfa1ab2466c99d138a2332455c99d078a22aa473c8e7070a2552455c3d1115510960b09029084a1792569cad3019602fc59e4ad3995603045944425894240a42128e8492cb068c73e82c4813f037404f492b8d361a6434e8964915b155448c8414913f40e40be855c91330c1490f48838b423c2c7f44443888647340358ad291032264440889f070a220a440c37d06fe0f2c4404899913222b41e9892a91330f2c44c443988721552619c6c713c522d656e8dbd1b6236fc45a8c52985b47347f14c25982a333c2b38cd898471ad47494c1b9716295a60cd0e71759304e20d907d240e2d325a1c9bf14b2250c90f8309133d2af65a18abd1829302e13a8f50981341bc2ce442589e610924f1c14713c5301652085a91e36289a5fdd29114b12fd681389c097e72f846b9831d1a112fb659681c7182d2fa61ea81fe97cf295451e85ab13f12f566f091d906452c9e59389a897a3319489d8c9296272fec58981af18d12f365ef8cc521063142549ca93036206bc5ac4a9398a206d4585488b89062a4a1dec5ad13f10ede1db83bd11152f1e8aa89a88f0f312c1e2878693c7278c7ad89da978725441e491cf178339bc4278f4e8cf719ec3c38ff0977f018c52c44d992760f4c5bd4499893213625dbd0cb1f2e479224cc49922492dfe50986cf14212cae5958b7f18ca06bc5b44bb183862c924cbc46721611c36233870c930f261c91d8c76883b10742328452925b1b4c487491b925a22c2410c7a308a514ae4108997123606cc29547bb8e6a48a208bc0ed022d127605f8eb0812f025c24e46eb87fe1baa2a4c4670f750f061e08548877304b41dc4baf8b76435a5d6d11122290d560649250826f04b409b40c7818e0d52410c14f10411dbe1e2876e975704d42fe49c3825e270a314c3c10c5102ae06180aa974704d49424117824e045a5cfc0391c5d2e761328f98972f079c8f848d5825a23525cac48125192e4e09d922c82d319940b447bb81921eea1dcc0c522690b861dc82e0846f19ac11b4b8d8c8e310a5c5ca130a3627f25c4ca410d9e28fa5c3c6cf14492e167ee89a096ff06cc0db8b0a96fb47ec66e4b7b918e23042d488bc925b1b4c46443bf94b227f42d68a26877724b41df83c70776269a5b6c9430d9e2512552c03f15492dae4fd86cf13f90b965a786cf05c92d967f282e3127724fc49d472180fa1c825b1c337066a309a49fc93f0b52250a5a7c90f05c625125a5d1a110f5223e6b0888f1b952cfe05f80cb167d2b8655190cb15e919b6336890e945f2b846e38ae70966370a4f8ca2f1f0229324f6c9fd13e2171c4f64ae196962b842588ae2969712d425b8dc0968704cc0938c369683057c0b585e0952b02fc0628a9496772f445e18317173d2cd68fb85a0965f177472f85268efb00ac3be4b27936a16ac4df4b1f892e3f0471b84d4956b2c7c55a81ad0366300258fcc6f182a06fc66e4b1d81ae3bba587c48721c92c36354841896130d4c20c4b0189161602550c0e12111181e11c860695232a44891478d8f1a2a82484c4e1121114b60a5858083db07b4774438b898a068a193c52d07150b9e173832680230bdc17a80108a5b14b45808c309527121c26a49219526248249ac943127e16ac49a4aff81c60a2417f4af98746205a57bc2751d4d2b9645e88c70b5a22da56fc81708310b6e1e682da95a73bbc2884acd8746068a105c69b0415) (ReplayFast.packedGroup 6 0x137c2f081a52072251c22740078bba137c2f081a5168226ec63481ef041a36ec6628c5116b204d402980bf13fe1ccc00380770e362b6c7d9817d013a36cc5e68bdf0a6e14fc6d7400b808630cc1ef85831e0205a40ce819f020a2a6417285db00160d4c1958df1034a0f7c51d8e0b064a149c01b8ab110ce45a408a837f18fe32fc62385d11ad10456479889d1215002e0d284bf18fe369465f8c47026a014c07687330e6a1c6c393879b1f6604540ab872102aa366c1848b530016116c0fc8a3b1b22362c254846f078a0cdc2178a59121e46ac4bb425b918e22141bf88a8820b05a40ce8c3304b604141a990a50b41096e17285db02d206748ab819f18663c0402183330bb62a642e18c33041a3ed40fd8439077a0d641ab8403021e0084253825b18fe369465f8b531aa604d481d43bd8b862a6410684391f6a149c61983df08320af42d084cd00de13fc55284a71b4a32fc6b48d9f09fa0ef467f44cd95320f7c087802104b2133463f8cbf188e35a427e85d18ba234b2266c20d094f16644404439894e29621ebcb1918de322464584e5040d0cce0ce8a9922ae30cc78085a102161554293819f013208347da81fb06660d0c2019261099a2aec11489bd14aa25cc8df89408667106417a83d685cb30240b4cc331e02010c0b082e5113221fc25f816885cb0b940b085e509be30cc780804305fa18ec1998353157a21fc1ef83dd0872331456d841b018a2d645498ab6866705f4199463b98663c04172816105fa010c303c87f07ba33146c582b91526414c20d8c548b331b3c35d89bd12e613ae0328940877b11cc4f342e582c217940b2859918660b9404e8f0903460a6c291810b1c510b960b08c331e02010c2ab817d10fe0f7429b83df115a36ec6628adb1b6e04d406282d78df617f20b4c3dd1b15010e61980431e0245342f040438086067c2e1816905ae27a404e84d105ca301452c42e593520834172850b15ed0b9649d829514aa267c5b2883504a2294216bc19f011637bc16184bf05ae270452c8a57121e2684327860712890b5e25f82d70d6e1b3c4de8a31147a2674485853506120f141498e1b1bf2211c8cd42d7921a26fc52a899f0cde1e1a161c09d0faa2c9c10689350cfa0a545f38b850d9e1b34425875f10020b5c5284169808605a40cf85c31866176c17282c309d60ef2303cb4f0c7513ae1928b08877b0b0c0ce8a99033e37c41df8a3b077a07ea161cc33033a067c8ab83bf09d60d4c19582bd0586220a275ca9924be0ef61d784a70d9e0ef451144a7946628448dd884b0f6e211c3588527146628945088a5513f6267c4ba853123d213ac28d8a8d0ace29aa20ac6650c0d0c962d08df1094e445a172c1690bb6010c0ce8a9901ee067c2e18c331fce168472f8107166a042c2538b2f0aaa116c19284bf1476445c20c834313222cdc1728a3114ae25044ce8d4d149d0c9672f809924be3f9c1d7832505ea100c1ebce610d590c9624684cd23a608a420c8343064a270452c8977237e2512192ce2d0d9a212c424876507ae1b3c35b86bd064a25ca1ebc9bf13f6250c8e38a4a82d341bc021c169008630cc5a081a301e210542f085dd13760f5c4b289e9095225bc4ae49a9936a26fc2d489b092bb137c0d284bf12b9259620a85dd09be17840d28043034603c45a083d7137605a40a7810d097e17d4254895d841a2d347bd8ad491d30f1415d4415968230cc0b0841511330f744b74415882a010c0b48c33034603c4087814315bd130e2618a58885b205c207441582d22d047f384bf0086068c085816118660f7c20a83dd0bca137c5a0820d113110566198415168205841ee4169808630cc0d181691e36042421685dd137627a462a8983092e3c242408e28885b05842f28043034605a40848f1b1682053c2e18c33087238a4474842d0a463c52216cf1b085923a65a188c68873259420c41698086068c0788b41029e30cc0b485dd137610e48a3472f937e25d452c830507920aea21cc1a3021610e471485f50876260a2fac7d5164e099449a8be7060a0f241d84439858a0a6c20782290faa2c9c132893506860c141e491bf057505a602181a301e22d040a785c31866058421c810f02860d242168f1521822ca421381690d7a180c20983af236a184435c872f0d9e2db44e085f514991cbe4de89410bea2922198cc5d066231ca21cc1610bca010c0d180f11866042c21c8f150536148c71441d1918e28cc52c8a55133e19bc0898dff0e5e074221cc5c300862d042cc81610bca068c08584df029e30cc1ef834907ba083421c86bd1133106c65c8d89169a2b54062813518262ada288c13502b10d261a488c68873058416283e10aaa110c21c82391d09110e8e688d50a22110c44c8eee91ab40f483d8899804a01a41234349937e0d244ba488193820df44bb44c394662894463897514a2267c29886a306063cca021c14f0b8630cc5a0817d00864a4c261855709a312fc49d8b5f09a2142e2d48505971228f2268c9bf17862962261c09d0faa27a459389351e360f245f38265060a0ec636782bb947e3d4c519426592ea25ac2d5895c808705f461992930762099415d81610bca05f45a0814f0b8630cc26884a9097e2d7c21284c30a16141402188739192231c09bc6cf1189010e25f84250bca137c1ef860310e6010c1b886ac8087)) (q (ReplayFast.packedGroup 6 0x3f944d48b7b06fe28cc52c8a3f0ede267a09bd1ef22de31844394043826e232200fc011002a23bc0a784bf003e2fd44fa866d060a0a4c1b38781008628d452c8a410a6a1a747948a52808748843678e96803f004425f800718660f7c6d58da71982010c0d280530e6e007c74884bf16be14e429e8d9317a6244c62492891e6e367200fcc3307be004425f80071982010c0d280530e6e3a4400f8537000e33046d381351d5615ec6c9846308d210d422e8d9c8087004400384bf0085007e00884bf002a053c0038c33003e2fd44fa866d060a0a4c1b38e6f108208ec7958e988477053c00a85f4803f12fc0a78dab1b4e330400f823b04ca2c9c3ea84bf151224d425f872f052a4a0c901869d1bf21e0c35c899b2272265211dc3df034a014c39b8e9113d214dc09a8265164e1f5425f8a8909be24d439782952506480c34e86cf1bf21e0c75b899b131a1ec475590e0803f36ac4f486710aae0bf407891ef1759004600a8c33003e08ec04e81a302120a5c64d823b013a12a400f8f1b002206941518015000e30cc1ef8169135209046d38cc10a222b62120cc331e36001c0b4893b013a068c084829704821af414a88ef1466296451f8a551422292c1e4867d0926092c8dd42978cd6027488d85230a4a38a4039823d22a108ee00f8f1b002200540a78007186627a40b489ed02e6081e74c8bf5040e1a6c5208a57128a083471a42078d9e48820fccd8302660d3c134826f1a7a382c6894173942e289c2e38a1882d30c2c0d283df19ba373409a80530e6e0d4c3ba8d85012f0d3c134826f1a7e382c68a401f8022056c0d282a3002a053c0038c3307be05cc00f84a9013a068c0878123012e02040b48cbf02b22b5a0b4c93b0e5e2d7c2d48115a012290204bcc4b012e33040ac8ad8812f317449f86bd0e5d007e0b98011034a00540038c3307be27a400f80970102369465f813500a61cdc74884291b3642bc08a8d91122611bc62385650af102064fa8bf5010207e204bc9e902b60694151814f07be025c66e8dcd03f208ec103852702d2371a11dc1351b8614fc5f8810f02fa3c645738a2f02b1081e8578dc50ace31945cb81e918ce143c48c840e82e700440ad8c330a6e007c04e829b0346042c0b2ce2902ab10ec2aa401f8022069400a814f000e30cc1ef801f012e27b40aa8da5197e04d402987371d2215cc2bd8eab175615946c88d9f009624640f48c67081d055649a872f0b56141204bc5f51b55007e0fc801f17ea27d4040c37d17f5007e0d283df003e33746e6813500a61cdc748857b1d5611a46e18f371b89007e593826506fa1cbc49a4011802a001c619801f0d92004478d8081013a19ac12081a3012e03c401340818616007c1d283df13d2447466e83531fd636140b9916f23de02040b28a9b118222dc45e88c3102a3fea008c015074a053c0038c330022055404e81a30692439c43f860707ba1af46c6415593d236ac6e682b918ba07e40b2916f17e203cc29f8c651b86159c8578dc4802300541d2814f000e30cc00881551b562f9c3ea8671164e099418283cb07610046364809d0cd6068c078810b1c320a6c87e88cd0021055615c814f02aa155c0b2c0f123de31820aac7d5164e099418283cb06fa0aea00ac161000e081c00a8c33000e0d4c7f39029065a0cac873817d0476403443f90c7088e0f7445a401598660f7c0038155040e005208ac425243100560a78015097e431c5af8dab1b4e0c9429e8bd302ca043c037900d0881005625f85370b363b1424684a1167a00dc6d08a891b4e33042aa886722ca45a408a8bab08b60c1447a87d91b3a005440d8e2d09c62dfc36c4155800e30cc0aa835302ca42942cd4155800e0554103cdeb006d07e651989b306fa259a0aac00703f20ccc00390c720520a5c0aa8239082a3f5c40e914482ab431c1728447064a0ae462e8155040e0efa0aac5271b86371c0aa8bc6840f317410383310a6228ca199c0071bd50c966c98b5f1b5614e46d342e5813a430483a81a2840f31741988c73149629544df86a30bce19bc77a41f98b3618fc32384a1167a00dc2ab855508b605f416482cb148a382c43f83dd1da234d44ca893904a228320b4c86702ab45941be9168808721fc1ee8d8c806f40c451a88c90ba6284a003c6c7000d002e7478f78800f010c619800b0bc2177401b819d1532001c0b4914d0419001e01b819d1532001c00585dd09be17840d2804318660f7c0fd83d503f205541a984be82ab369465f813502a907e601b819f000e30d406d90eb0d59055665f8b53017e055201bc0070016177426f85e1034a010c61983df168226ec63481ef041a362c6dd8cc518a22d6425f813500a602fc185873513fe1c4403b91af15b605f45ef4007801617742f0804318660f7c003819d033e37d454c820d02d200dc1a98b09057a0caa0b4c1a509f607e42838db7190636ec6288db30ace23fa01bcc33001617742e1804307be17840038df5033e02741068099033a2a6426f81a503f600dc17a8403157a1ab47e68b3f020a129c65f84fd02a9041651f8a2514b229544c089fa806f002c2f08c3307be010c2ee8007033a2a646fa819f041a026426f81a5006e041461a834308fe2aec52789bd14ae29544ce89410b3237620aacc7f16a6182465f410587ae081c6698cd9182a309447f40378bba) (ReplayFast.packedGroup 6 0x25c3d98c61055e106c6ae405395ce0a8c14c808d012601dc5b48ee908363eac284907f0a020b1451786650885007e6e681a31b56057c829801f012e010e59582ef16f9007e66e813507be057c8298b69017e084439a878906ba0a8c1c482fd1656010a00ac01102ce057c0a78c331e02001c00a90e700a604345bd806701722eb435e801e80cf00446198f01002a014c086817d021227a400380671fca057c5bd90e702ce125c04084d51f823f3c70b408182120c2c1ef85230a4a02c40398bad06a2318c1958c4505ce0c9c14282af1522205455c4067926208dc14b82f72351014e619800700223c040af801502fa439c02980b502ce058c439806702ca13547e080811dd2125c79b850c81032eb40828b1f010205a41c2891d129e257c4b38d4d12e1019e0878fe500ce205c0588327175a2d9409b8a5482cb00440af887321ce05f40b380070216059405c8bad02aa40ac1938169055e05ce55c8a39153905a646887b323d623e20b2c5230a4a30cc6a789c4820b45e452c40b5829e0f7c3ea867104ca02d408283851b4e330456c8c49175a04d406281b10422363439c8e9d03da49943df80d709be35544168da0820b28cc4fd8a3f0a6a12442ca86e7109a3dac49a40b5921a24142d588f2813f2d6c62981af198d014e00a817d0022001c61983df0546014c6d38cc115b204d406282110e6a3a1c7a48355095212dc6d0809f1b25014e00a801102be014c05a810480a730cc008801502fa057c780805313d102d60858c33002205944984053829e1f54338893507a6014c05086bd03a1014e3ea867107a6014c0088007016a143c79b8554816b155404fc919058a249c1f08e3f11a90056008816302be30cc780800707be068c05a80151b4e33045e9853d02d205cc6d080dd013e13242ae8b7b142e07e477682ef085a046a0fccc49175a159c76e84f71b3905ce09a80cd05ad05a60d1815f013a0bf43389053175902d63c98c32802b068c008815f18663c0400a85571fca04dc51289750d4629645198a1d147e025c0a788ef000e24ec7b588470fbe165488786351422209405a830d06263bb45e24137870a25ac2d48962803f24ec52c84d9003d041635e84c2816b414c4f480071866125c05a851321a2134a05ad05313d2310c0a689e9012e310c7f28955064e130c5b2838512e5025e4638885070a2282040ca3314b228444cf89431a9a294200ac1a30022057c0a78c331e02027404c89e90ce23c3449a8eef075e0054029c6bd003f284405181d0802b15740d18007113e4342008c0070022007c04b81a518660f7c0ce8081002a37bc05a81051b4a32fc63f80530e661c6c5d18a99188d041609b8e98802b30cc0038011003e025c0ce8095010203dc0cf81a507be16744778bf51d3227d4182869d002a04146d28cbf150e31fc02987330e761c6c40d8ba3188e07cc6c583c9146a157c37b88370d7e193c36c410597ea005414a8e9913ea1a74182808b020a19b451d865d105e08a411689f11bce04da082ce99013a1f543678be6810300440cf819d000e007c04b8c33010237bc05a88ef17ea3a640b9837f0d3619b41a9809d13da27a400a865b040e0a541b0810519b229cc54c8c150aca28b451a899921f628c2082c9ed02e60c2c0d283df00a61ccc39b871b0eea3a440fc8135174610a454c8c5b215e3c5c62c842b13e102d60088007003e041404bc3a5227e00da040c59d0101025654c81fc803f00440038c3307be06740cf801f012a36ac6d38cc1026a025c1858def021202d40d280530e6e1dd408289e901360d4c6b5834f04c609cc03988971aa904160cf819d000e44fc54c9158816b32048738c49034e2dec61f8ae4812f001c04a8cc11b4e04d46d580111902007c0cf819d18660f7c04b81a500a61cdc748859d09a2369c29b85fd1d56368481c8d92812f04d454490e71892069c07688c7119222fc45488851142014c34e856105261ccc6fc9046812b007c008819d000e30cc1ef84bf06160d4c04a8cdd1b9a361409a8097034a014c39987370e361dd41a7826904ee2a6469f8dcf04ba2d8204bd0e7156a096a04ac0070022007c25f8def0b3a3f944d4837f14b228fc52a866f04760d7c2c386cd109646f42f48a20803f0044003859d012e025400f8daa812f30cc00380110b3a067c04e819d1bde27a40b490e7156a21ca04ac011033e026404a819d000e02d4120809718660f7c0088007016a33740ce8241034a014c39b8e910e661c6c6e681350b3a067c04c809d09be092c29b891303fa07fc5b083af09ee04146e388810d9e3ada125c5fd0af63edc6e34241a1ce2ad415c40b5800e00442ce801e812f2a6405a401f8586067a00ac64b1289004600a814f18660f7c008801f0616025c1d28bf50cda06941498f1b02e60d4c74c837f04823b8c65f8d69106e014c372873710161dd41a542419d323c6c09bc50b02e5025e00f830b00220054477814f000e30cc1ef8f1b012e36ac5448da719823f944d4813506a60a4c7f58d6b026e069402987370eea3a441a5834f10160c2402e87810af6467429d8826826f47bc8b78c1916f5025e619814f0022007c1858015000e0f7c1a98137034a08ec66e8dcd1b0a014c09a87370eea025a11dcf1b1fca26a41bf8a59133e0c244744137803e30cc0088f1b06a63fac00a8007026e))))) (q (q (q (ReplayFast.packedGroup 6 0x5320b9c4d91162231c45088c1118619541c1885282b324c414c850b13c505361cd900f02ce004472682991fbe057c335864900ce081404e81a31262106c25e84a90546178c1028723040a04048ad81e10e6a3a1c388809315c22abc568906115b1019e1cd8fdf12620a6440e8239013a17e40c0810f028641d488284d5205a1ab2008c6430736059c7ef815f1262106c80e8299103a088c11c821f004a0a0404e80111e1213742dd8fad20e6440414c82ff0a161ab2008c93107360a6440e828101c60bfc2858407002240b484486ac802324c4071839b05322074140809d0a4613e427a862500e600444c181a302161112008c39b05322074498828101c60bfc0af900f013a12a41518181098a0bf43c780e300e6048c1ef835d029a00441d28158802331145d68067074a05cc0088b2d1946305c66880bd0a5d059e498839b201e027433585f905323e245c689370bea0c0440183df02be059c20d8259004e10dc26d818102f6142c21b878f0cd6135c25482a306ba17fc3e584891bfa13e427a8123074a0bf4174814d02b231145d68173002227dc5968ca319a2333405e84651c4e0ce460b4011818a00440499059070d05660ac8ad9158a2abc5518ad1063247720acc5c502b22cb22fcc16310050c0604e839b05323e2440e8931050219ac5c68f6305fe043c06f9011033210dc18045f585320e6c04e8baf1f11177e2d98f008ba316ec714829a8b97196c49586be8b8b415c81584a909be3dea2dac67904a2183228bcc5f1afe0ce469c40678f1a019c54844e981ce150407f409789d2025a197c517065e1432173c5b505cd136651184d9139a310451145b5944613665138063170d0c3626c830c8b331b4c51e459586f60b94497457b878225121fbc06307ee27222b0c39d1c050fde36989f887d70a54128876a83831c2c8f2407180e207041f383eb194907060388cb307ee329a033c41324ca1062021c0430382019a2afd0e7200a0cb22aecdbd1b6214fc5f045558bd2226a2a7c1510d360c141be86bf10a620dc31c8f468a77194432f89148a430c0c7964435a46210d2288ceb924e9142e201840906d914262f48f3f1e810c361868dfe88831fbc86943f3804601bc22043ed871a0cb2103c6950f9905be80e816e835b0044575416582ca06b40d98bfc80cf010c033820707e62ffa0e0c1b9040d02e61f680b9038a06e40e68b1081730fb405c8c7103822cb21f6c3ed0a122ec46364509835a06dc58b43ed8172331a1dfc475077d019e0d6806680e30fec1f6406b80e201aa280c5b5187513fe35085f889c704d474644d98c5e18c2269c0cd042101ae03585de89a311a44dc44cd90421b82261c0e3090e1fa2253c4871f8d11fe1bf8e6888c30d4c4f1445f850a0caa123c3e1058a249c71f8246889f2c4c2278b2103763032227c1a9034e2c0a224c46708a21e5428f444799660ce4650443988f610e2221cdd3196110f65fe81af162910ee8d686c28873132c81a44359c823bc41218025088110a645d88c485930b142a782c882df26bc0b78026884b1f049434415899242ba1f7c3ef112630f419c8d28881f2d2c43843ef91260cdc19a8c1e87af1cac5b18c3687a72dcc5d2833d17750f2611a90c8877b035c1de43bf8d1214821dec4f721010ece01d803916090ec62248c0c87130fbc5cc831717750d661ac8d6686c30a14121435f88e615e21accbcf063a33f21a8c66b10b50d2e1168659056d092e2ee824a86630cc44ab433388be0cca1a4c62108790cce73d8460864f19bc1934331875e26aa193c5c70b9502a639980a88403080c1298200864b1ad418286a31efd0c4e2988c22861b212442390331e0d0b9e4e686d3144508ee173823a85e30c2441342e7930e0ecc8af42e587922f0441442d78d9e26f2161c43f1c910aee7a78de5131d0ae62e28a0e853f34046b542978b6a438a132cd7318a60ce469a425b96b635cc6ab8c531a6a0036060800c8497326c6d542419b721a2c6ab423b928a26144ef416598d606fc607404382ca010c663420780ce31b40e58bf6802f0f9400b41fda44646e20fcc07705e1022614f808883db3c647f641d1884239fa0b4cd5b191a36845718beb1afe49747b2910282cb010c5b3413796b632140dd8c528213121413f41059aaa2d541688d2e817302e40d58fb0817332140da8b1a8087010c1f98c0303722ffa05ac64f1e69025e0db83b88103038c7e64067837e07146084053940a0af400e8576808706ac0d38c52803f06a40d38b04802b0cdc90a401194862bd2003c6c7000e30cc00880151e020e940af819d15322fa200ac011000e30cc78088ef002a3f7c0ce819f15322fa4829852b118e232445f88c1112a229429a867d079e1b3442488470fbe392c45b809d003e3c6c9068b7b117a34fc5478c650d36454a00fc8c71142025c34e83031512209a00ac0111866001c1ef815f002a36ac66e8dcd026a014c00f84a9008605f48738ae718ca031410887351d0e432c0498b6905460abc04b8d5d036249946df40439b56057c0d1809d012e414c02140539b9a337409a815f07be0c2c3c9817d21ce2b9c63280c506a608441958d850e6e382c3ba8d3f06720d2a00fcdcd19ba04d40b3815f07be007c0be90e715ce319406282110e6a1cdc7438e912512371466e8ae7018a439c6328dab00a6) (q (ReplayFast.packedGroup 6 0x1b9c75c87c5107e3d0c2a5831f0b9503e60e28153140101ee0e280f912ee1a842c182a50be20c1c41b807b13d6419450189f306fa1afa03dc307106e1f0c3d680f9054a17cc4bb822b0be200b418281c505461a842f78491056e289c29985a71ec2187433685450972032418f8477061e1bb4743904f011a01ec615430fa0ca21f2183c977060a1a841838a26801f003c82a43078bce1acc29986f6854b0a9429984d8854b25dc18286a10bce1acc37b81c512ee1fc41528f43144d0ade2d5837d0b950a964f5829120ca280a148c30506fa3b220e2c0f912ee1a842f386b3038a289c299829110ca218c47b89ad0cb208b4182837b05260c1c1528ed923fa09d404780fb1e3e0c8a152c5330549023e149837b045a196429986f10dfa023c15b82a598461d52047c2a5011d0c1e30a8a00854b0dec03c84950b250a460e28a2712ee243c15289c100c60dec33489de838b25dc2f7858313fa07147ae83910cb61704487822d054a28ac1c28290854b49cc52c429199fe09241488fde838b071426c4291829e190a0e2c9df121e25dc350822d24ea0e043fd87691f0a26820a9d06516d503e64fe815312ee1a842f386b30922289c299856f0856169c8f08ffb1bda3aa43f887f90fba1f246bc861d00f203e40e285c90ac6107c37b8305060e21e48ef41c592ee054c51386b30a6647847fd85a71d521a842488ff9019211cc6f687f10fba35e43fc87c90c3a19b4215829101f201e43fd87590a3615bc2f385790fb21f443e9881b0f461fac74385d9011a44dc0e2822d09ce365437b8307061e0a9422a841f10ae1b6a152cded0ff61ba43f8864d21b60a941fe86d689cf193427f42918856193427f903e82a7289c4fe853312ee1a842f386b3092210ac2d3865723c23fec6f68ea91ff21fc43fc84730fba1f246bc861d0cda01e407c887905221f5c39685790b9248cc0a94291819200a43df86ff0a3e023427384e11026107c148800e8cdb14cc2d3842b0c3a04c42a2466985260c142159275101a1fdc3f883e322c1164e2998293060a41141b387830f0a3ae43738de10a82164a332cf2121ce155a32fc39d1ca6136217fc5cf05fd19764c98a3c8cb7169c26c463186ba0eec8a58630876f0eec1db86308c970fdc4fe464389b2293488389fc8c77447c0cf46318776229c459462f8b72458a306c3f714010e5e1cb8f028233049c7458118810f191432080d7010d182609f859e881f0fd45604387881e0e1a1a8c40f06a1004620780108ba3103c2e8416f881e05ba261c40f0985181e207867e8587103c16145fd881e469a2fac40f1885001e20780068537103c14d45c5881e43f22dfc40f24c1167e2078e708b23103c8d9455d881e38722a4c40f225914be2079050846f103c11b4523881e40a228ec40f0fd1144e2078dfc8a17103c7304505881e38a227cc40f1c8d127e207849e89eb103c70c4027881e009a039c40f00e5111e2078d4e87630ec4389844687630ec460844c183662c92207c40f098113760d28bb6898321c442f86d310f5103e031840e897b085c17444998b5a1362246c3a3225110de0fb900487e712842cd817b1bd10fc6203837507c2249c28943ad833e46dc0d1432f9e6e0cba1d3c6a322810e1e00381750aad0e0e04e85bb087e260a1a8cf152182120404e8fbd205645d41a8430d81961bd217fc6a30a660c0c18641979892069c66040b981721b0c17480430b3e16f42df84d9032e0bfc1ce83a510fe047c0908f2107e6157217fc0b90d89065e05c81970d8902e617480b90086199c3348a3b05fe1b04873819885ff0ba405c86670cd228ec330859f0d96066c0cf80f7074e0eac17f88eb13a6275c4d2895902a2411217fc3df05d202e4829807101aa02c404282f905fe19a41d68fba86030e3456442e9918a232417486d311610ba60318872848b0e748cf421f81de40920f0c9ef01fd05ce194901e82cf0c647ec906082b3145408b414b829648c42c0414d8672049c7be401980f20062005c0bf00161272088c48904fd040625a851d0f7a03fa051cfa52199024e25a854880cf044c033401185320e6c04e8931103a0a040b3901d002216ec04982f7080e068c08580731116001a049c0111e22278a033c3030ee100460b3829907363f7c0af866b0022192404e900f1c9a019c80e893101262e4c0d185bf091a21cc4988b93013a0e6c0d185bf0b4a04441d7815f029e456c26c85050a661cc40518a1114261b3c50740a3814625142c886e7109a3b6a049c39b201e059c0088e4d05323f7c0af866b0c92019c498901d103a08e404e814d020207840b985bf02f6178c04e839b02ce3f7c0af893108361c8c25482a306ba2a9c5d68aeb02b2024c622870106320fc44db41e19c9a24c404e839b03c104061cd81670022393414c8fdf02be19ac3248067203a24c404e810103c312f481681a32242101c7f786ac82030e6c0b380111c9a0a647ef815f0cd6019c80e881d047224c404e810102e7068c24c840700de39ca080c14d0cd60e6c0b38fdf02be24c420d8299103a088c122900f002239343248067013a12a4151817b09821c8c0b981010bc6456c66a8ab9199a27dc236883882e719ac1cd81671fbe057c4988299002219242df900f091a053c40e82390a1605ca0a6c39b02ce00447268067013a08140d185bf02b2) (ReplayFast.packedGroup 6 0xb4453e81f314c504ae0d282630196006c23b800114ee09f453d83f502561e9c8104001834a032c00d85ed0bd2000453181f314fa0b3c1f482550e9a083a000c03d0bda17a416882550e8e1d2c370870700020292079c06d023d025e03e86da80b7120474180e11ee2427c5378263027600b453c85ed0bd207740ed8a7d14c60304169926f0e0e1d2c3d3825514ee09f40848a7b02562a2a016c5ed0bd200b424080e3012e29ec02d8a7102763a0c289804504c60a045458a7714ea03cc542812b100e20243a3874104ae04c419a8a6514fa077487340f39d060a0453a8f211532077446b8a6514fa14dc1f383a880b700b404b8a7b153229940798a850c12287c131828114de016c53a40f3805a025c10280f30461014613781311f360142118ca992072068a079c571098a02043564097850e08c203fc01b0af1011e23b8441025500b60168a711506033400d85ed0bd62a64532802b00fe298c01c804701ca03cc537807d03520a22023c07f14c600e454c8a65005600b45388a83012e2a1423980cd008e29ec00d8121034a3a2400d86f1035709bc1348a7502df238453b407f8772298454c8a65005a29c45418097150a11cc066804714f601fc9078a7d035604841948a81084205bc10641ab87ca00ac01080f304b229bc53b81ab007a09a444843b9953200b4541808b0772298c21982fd033110ce54c8888877329c454c8a65064204840d283b906b7137c272845b15010c8604590ba85ab17b42f5811d023e03940d282898db6498a04bc04714f62a0c24180970d4a2a2a04bc13f003617b42f5827708ea025c53a828100e600c406d8a6314c200e40148fd100ee1b6c110c0e50239025e13b8a1f153229bc532805ba03204c2016c04714f617a42f3802d150a120c27c805b050229dc53a8f21153207740ed8a6514fa298c18e82d5044100b606f813b008e29ec541801b08e6025c022807314ee098c1448281007a2a2c53a812b005a203c3f6805f0dde030c5308fe114c5025e09d85eb090a11e45458a810256201c3d1870924922a22023ca830bd617a409e8287012e16fc42c80471516120c540832114e2427c22c8a6f14fa401438681db14c50c860da8a83019a0a1c42c84630bd617a41908a6106b6298c272868508910d6e8298329950a2a0c06681a503ea2a242b184e2864303dc5418205027a022c1908a631112081409e8dfb03310c8627283b9034a06a46fd8a6e843f087c53240979506025c78e8a76812f025c0daca9914c9025e06d8a6101aa298c06f8a710036025c54481b5086e29f20dac1b505aa44ca118c48101c621620f2c7411d0e179c20a90af14c212a47dc413588de049a098c5ed0bce0c74118412d8512142a095c5e90bce09dc23b861a824f17ac2f3853f0861048e243858080b709ec27c4059819a032c5418a7904f6167a026c26704d629e42c88a8a809317ac2f384310866010423184a921d22a0a00dc01b14e2049c533812d14ca04d410f8a848037006c84f8a67024a05d4532401b803629ec09781290652299200dca6f024629940928a6702622a14074804d009217b42f5812b14c2036402c88070db601f453181db003501663558a8b00b601642f485e70c3504ae537812314ca04c454286ab151603a4026804900b601642f685eb0bd2179c03c86dd1012186a091c12306420794533812b0d522a120f2c18914c2439c0778ea5034a076c10b8a7d14c61f3c1ad8a7914ea0ab40f243218312298403c804d009201642f685eb06421cfc36d80ed06532a6453343218bda179c18583290641107e03c83fd831229821f1c07d078f05d45374321846229d200dc0b1003638aa187c0630b3a0e944f48dbe860f2f845bb81c915e10b2e59c81c91aad0ade19c8922826f04dc15b81c3037e2c1a15bcb1703922ffa159c6d31215081e16d81130ba6113410342a58a7a3ea207dc11305fa08545b9831716dd03e6598831d15dd03d61e384930b9a054441586910d1e1a4c787408f81ea009a03dc08f01f2278c72b807a81f3243c03182a501f2253452f40f9921e25dc07d8f2b107a3ae441d8a270a6617bc4bc86b301f2294a152c0fb12ee243c51385330d662efc1c28f2b107a20ec3ab8ed9051e4a0449240fb80c6289c2d48a58811f023c03d8011138103e63098f691345023e4bb80f9144e14cc2f789790bce1acc182808f14b603ec52f81c58dee0a4207dc08f038a018c4f2408f860a03e41ae8a270a6617bc4bc807b0952179c35982a512fe243c37b8293045a193418287f10ea61d8c76491311eaa47f4191887d0c2a185c07d808e854b0714115c06313bd071607c8a2700f608ac917897700f6289c07c81c5054a395c48b42a580f6289c07c822b20060f9c190422b838a395c52f41c586ba17bc4bc86550b52237c35f883d0eae1b544be891514b60c1414991ab08fe0f8c15940f9a0ca29644bb8a57144e1954182837d0bde25e42d486bf106e1b940e2814f10761d943e2883d0fea01ec07c88c9013a4194335853302a60e8c10b819901ee152c19184270be608a416582c516da135c16e86730a321a320e2d12710a5054e83289e281f3289c8328a5920ca16a44bb8a5714b219342a7407b944e071403d906514b101ee0e2807b01f225dc29985a702a635e40a7880280f701ec4e0415388561a842f787e30fc2))) (q (ReplayFast.packedGroup 6 0x144c0a28a6509d22a1c8168fc7077a384426f8a6114c62eb484e4015807e29c43cc871b0f2200bc0008a67009a2a1404b801514ca051401880cb019a01640288a79150629dc53784c3029a29ea018c02f0f220134542800114ce00ec00d805f006229e4139827514f601563558a8a80630004533803b00361e44017805f04c60134542801514ca05143cd859f15060154531803109162a2c9258271014901560268a85002a29940a2879d0dfa1e643d1802f00a62a0402d80db24f62982029c5eb0bd2015200ac02f0f2200fc538804d150a1e6c39a87990e361e8c0008a670076006c2f685eb0bd2039c36d805300be00540488a6314f201dc53080db035629ec261851d150611f4540805589ca1142029c03f14e21e4438c879f0e8a0004533801b00aa032c06280cd14f2298454184c3235e13a453d830b150e04c4265805314e900560008a67012e417c38c803b0036017c0488a79002a29f49328a6f248e4214913830b068e14dc1ef814b14f5005606a800114ce417c0738015067a29ec53b8e0d1c162a2c1388a74814b096453b40978002299c01d801b034e06bc0d88a6f14c629f49328a790196017c048c26704ea09b453b8a8b14ea088c77f404d807e29c43c887190002299c0268a6501ce14fc7c8406d8ace1072028c0c502fa2982026c79b0fa6006c7558799005e0004533803b0bda17ac29c8a87030229bc07686db00f20654530403f8f3200bc01f804d150a14fc01e8a64809b1e7c3a780490f3a1bf43c88799005e0004533803b003617b42f58051150601b405d80df01a6036402f8a7914c62984026827304da024403b8a7714f629d415186db02e6039c532406d80a22a0c0a4879f0e9e01243cc87a3005e000453385eb0bd2016c54090d508a22a2426f84e5005a02dc531405b8f221e7c0008a670076006c2f485e708fa430c131805f0186033c5318a79131649ac5454051807e14dc24388d68093000453385e908de11b42388465150a2a0c5458a81029203840888607212629dc53d8b9d14e900fe3c887190002299c01f8fa914c900fe3cc802f007b0004533803b0bda17ac0c4817514c229bc03c80ed0db500b60008a67007617b42f581d903c629bc53180ed012d000600081b48007063454340018006427c537813b000229fc01785ed0bd603a401681a503b6298c01c807d0db61b743cc8705026a2a14024853711ae048c23e8a831f962a02016cf710005002e03c819114c1000e0da8003005a29bc0f58a8903ce298c0008a7f00162a142378a710036049c3cd8735093900b60008a7f00162a142378a711532299429f81271f7e4212005c00314e2000453f802f003604fc1298a6f00162a240fa8a63007202fc03e82d4801704fc1298a6f14e22a64532811d01ca00840118003034a000453f802f003600b4540922508fa137c0058a6303e642fc0568a7d02da2a0c039823b08da033413190b9007a07f453b402d803617ac2f485e708ca078429b81231506493427090630e65000e53880031e422a12001d0e714ca000453f846f0a7e049c3c88719210a0bf4537400180063dc40168a79003629c4000873921dd00060018f210006439c5328a71005600b453c801b150a00045408289200a29ea000c00115062a143df802d14f2116c26f882c800700b453c80011506033c00d81a50006427c0f381e903d629c45318a7d15120b4c1f489c70155000e0d2802d14f2000454180cf003629bc0018a8903be07d40fb8a7114c629f41f489c721d9000e00180059e6e2a02001c0011506000c5428473003617ac38485630f461f442bc4003943e29bc10f802b000a29c4241813f034a00b453c80011506033c00d803f000601f403c8a6314c207cc1758a7d04c60fa472e846700a100fe074800514e200ac0d280011506006c2f685eb249a1ccc36d803f00a321145404005834a0004541802d14f217b42f5909f03ba077c0ed8a6f14fa2a2453182d3007201f405590250e0a039407786dd00562992000c02d14f212040008a85000a29c4741909f04c629bc79081a503ba076c53e8a6305a6030403e80a50e0e1d0c3a580f314ee09f413c8a7b14ea04c40da400580022a147908001150a087c0028a81007e00b453c80cb00022a1409f801b0056014429b811d04a60b540118a6f172a01e45304051834a04fc110906a800b000442a8a84800312040168a790036016c53880cb00da083c00090e714ca089c09e8a7b04e60fd409084c905122a0420a853700a2001453a847703a22a2a144c0cb007e11a437a412194c2120402d806d041e0004873832102410a1e2f585e908d21332113d0e700e637ec06e8198841f00ac0148a6514c204e406e8072800300045458477005a29e413a81a500b629c406582271502108400d90bf14c600e485c400180b629c40168a79041e000453b812b150208c4113826d04b3382c53a42318bd221a2113c03f034a032c00d85eb0bd21bcc37087390f46114c2b18a99151229940fb8a7d07d2489a095c4211d0217ec095400184ce0002107c1a5005a29e402d8a710196006c02e84691502108474085fb025629dc079874724c504ae77f822708461922079c5ed0bd208c2036c02d14f2016c53880cb003617b42f4806900da098c07981a502562a2c145811114f629dc1fa820f0e661d1c118c255059e) (q (ReplayFast.packedGroup 6 0x2a1c29b800114ce05d453280e71506006c051803c807f17ac2f48996807b0dd45314015800629fc00590ab1509002e0008a67002a29c400580e701da0f1c532400b802a29c40228a8308e60004533803b0bda17ac01f800b14de00f4531807f0fa21b6c03b8048807b2a0c00a8a71007e002c537803d14ca006c0bb90d914c2137c02c817b150d016606484730a7a0402005c03d14ca0114239800b0aea2a1a005c4730002299c01d801b0bda17ac2bc87d100161b6a01ec045003600f43e8835e808b00ac01483fd14c900fe022801514e22a0c0008a67007e298c0dd8a6f02f62a1c00d817514ca14f4051804982ee2982022c01514e22a0c0228a650002299c02480ed078d0126541801514e20114532804914c600fc02c8175083e29ba01fc00114ce159401f8a8880b30004533803b0bda17ac436871d00b21b72024ca83002a29c40228a650092015402cc02907f90156061800314fe0004533803b06b60132024c04507c62992022c00314fe0004533803b0056039c0248a89008a159c01f8a8114c6116c06184df009a01dc03e8a6102ee29ba026c5ed0bd63b7a022c00114ce11cc02240498002299c07384730aca3aba00aca8308e6000453380cd002a29940248a890aca06cc02a40498056000c53f800114ce0124530804d00aa159c54080590a6e14f485784cf150d0166000908314cd01560008a67008b208c0228724809b000453381a5035e025c53187ab1f1a00bc2838a8080930004533802b009201340d78a63007e0112026c00114ce039c015803b003617b42f582090e661c6c36d882300ee00fc531404980361cf404b8208808b006c9364015950611cc0008a67002a069c0d781b114de298c53e818124ca2a1c53c817d14c200a425a8425012d00fe0018a7f0002299c2b390691501005600a8a82805f17ac2f4856708a50056066847309c600360018a7f0002299c2b38004800717ac2f3801500062a142378135085e29940268003150a179c2f5801508de10c429c8a87026a29940008a670bd2060453780ed031a29c4018802f001a2a02017cfb30a2a01b2006c00d002a000c542813514ca17ac2f3846f085e12a42188539150e063453880310002299c0c08a6f01da00bc01d801b0bda3f5423d843914c614a45308a9500fa038c36e86db14f21c1437686f924a60b7c8f2400d802a000c542813514ca17ac2f3846f085e12a42188539150e063453880310002299c0c08a6f01da17a426f84d115023f542798a63151215947c14003802a17ac2f3800d1506121c01f8a71000610bc25490e8800700345418487007e29c40a480e100e6098c0018a6508e211940248a8b15021d2430390930e82010653d813114e900fe0068a83007e00c6000803114cd00fe0068a83005e0004533803b0036179c01f8a7b098629e435580cb15161a1c2388c0a807f000c53280150002299c2f585e7007e2a1c2a0843120163e7c2388a8106722a2c12e8a76807f003454180150bd6179c0208a61007e12a42178471151601141ef83f515fe29e2022c5eb0bce00540208a61007e12a4217846515020034541800314ca000453380e724521cd484583bd14c500fe062800d15060004533800314ca039c017803f08e211945458a8101023f5453c8a6307ea422c3dd4041801a129c541403f8002299c01d801b081e00fc53c827701022a2a01fc00114ce00ec1fc8890801b000c53280150bd6179c2368041085e15042598a8714c2003453d819114e200fc0008a67034e0614537403f819a17ac2f3801508da10bc2598a6100821504543800114ce061453790231c260d1c2c2400d8bd6179c00a846d085e12cc530800314ca01042a08a87001a0644538400d80aa03342f3802f0002299c01d801b0bd2433c131826b04e229dc7048a748007005401785eb0bce00345458471085e000c538803f14f601340008a670076006c2f485e7098629e413a80cb00be203c3438618807f000c53885eb0bce00540068a8b08e210bc0a2802f0002299c2f48277014a29e401f8a83090e038c2cf8045050229dc53a8b9d0c36203c3a840038bce17ac00a800d151611c4217818914c212dc001400d828a005401785eb0bce122c006842f09520164541851314f21aac53d80a521d229c2052c00114ce00ec00d830c80b7060453740598bce17ac00a800d007e10ba026ca83007f12cc2588a61032a2a1a006c1450bda179c02e805708da11945418a810a2629e40068a71009203843a490930e8229d411782ad07f900360008a67001a00c60d381af036629bc53185af15110036245800d14c6239406b8a7b00a21d1c054400d828a144c53c848b0002299c018855d04fe29ec0068a76806317b42f480dd14c200c453b82d103820952018c0dd14c201dc02c84df014e1aac38180a914f50056017800114ce1e7c3cc879b0f221d3c38187350e3200fc538801508c6017402b846f08da11c42328a8515062a2c540803114f20134532805101ae03745318a61035e479484e82d109be29dc02ccf77004a3bfa026c71b0002299c01d85ed0bd6039c02686db034a06bc03a8a9f14c501460008a670bda17a40a2855d04fe29ec90e8a76809b0004533905f235e489c1a286ab14f500c600a8465150211c4545846d150611bc5428463007e1e4438c87990e060004533801b01c6) (ReplayFast.packedGroup 6 0x6c2f685eb0bd20a94007870f00ea01dc3d18a63153e01240594003800a000c53f8481002a00c453884c501c214a426f8013150a00340008a67001629940738231007617b42f585e90322298400b8a8108ae1e9436e807902f629ba00bc00509e6005c5444019834a00560008a67001629940738013150a0034436871d000629fc00284810bd2005426f84d1150213cc5448017206e298200ac5eb0bda0004533800b14ca039c118803b0dba1c440098a85000629fc002848111fa29841528077150e298c26290e48027002c0028019005200545318013000629fc1c58b0e803300a400a8a63005a2a040098a61000629fc002800114ce006c84690d91cce131453781e3150e00645444029800a0054531802d1502004c530800114ce002c53280e7046200ec2f685eb0bd2137c27d8a890ad6115c3d287ab0dba1c9403c882314de069458e4015805a2a040098a610002299c0058a6501ce08c4002800314fe00ec2f685eb0bd202f403b86e30dba1d3c3d2802909be013422b801508a200c40898a8b00ba29c412b814901c2042453b40298bd617b40008a670016299407382310076004c53080770dba1c7438286db005a2a04002801b005200bc411905f23ca112c5cf824f14ee382c53a809104de29e42618a7a805f00140008a670462002c53280e70026298401d85eb0bda01dc36f86fd006229c4176908c80530004533800b14ca039c118803b0026298403b80bd000a01340188028805b004c5308005000629fc21090871512005c84c4029954229c200bc00114ce002c53280e70462001401d84df09ee298c05e80770392013200ac5eb0bd211ac2284013800a000c81c8a7e8017002c002800314fe15440a284810b01002e002800314fe00045338a85001a002c5308013150e154c5408469005e06343d58a710e4a045c02d400b80160034002800314fe00045338415031205f45408a7114de11a40ac802e802716940058005000629fc045801514ea005c1418012802f002c2d2808b002a29d400b800314fe000453385ed0bd229ec0148a8b1f5a10845408469005e382c3d48a770e9e4872014c00d0036011a00bc005000629fc131801314f609cc134816f14f1004e0a18e7d01e2004c0cf4015800629fc0028481002a09b41378a7914f6038c2fe4015801a006c00a8a8b08ee011c53d90d30462000c53f800509020004533803b00361bcc94580bb0bfa29e200ac231000a000c53f800114ce00ec2f685eb0bd2005453d801714e203840a08175021229bc53b80ed00f244bc5ce4017801a08c4002800314fe0004533803b003600c4062828702322a0419c812b14ed0056005800d0462000c53f800509020004533803b0036050c303855d0a2629c405d8a7900620a1c1048a8103ca1cd2005c00d000a006c29b800b14c200545388031018a082439b8e910ae500560058a61078e003411880050002299c01d85ed0bd603b403c86dd0e3a21b40d281bf03762a248788a62801714dc006800114ce05f4537800b031229c2005d07900ae412a002c5e910d22a0c00a8a71019a002c542800314fe0004533801b0bd600b40028a89002e2994073906b041214dc39987350e721e8c3a087bf121200a200bc00314fe002c8548a84800b001400b81ef05d200b60028017002a29c40058a851506000c53f800114ce18b43478691036206cc53e926514f200b4543854d0d160fec26c803d0a8a1cec3e1881b10861b3436c403d802a29c400d90ee805b001400b801514e2000453381b114fa499453c802d14c22a0c00d84b5007a2994877800b150a000c53f8551028a2a0c00a8a71019a1ce43df83bf16022a2a01ec01514e2298454184b5019a000c53f800114ce006c1fd84d30e6a1ce474387110f7e0d5406391af077e0a8c53a830b06e22a2a016c017000a020c0688fd3150600545388017000629fc002800b150a05f4532800114ce039c066801b249a41ac39a87390a6e1d043df803d00532a04210845b215e137c2548eb5227a01745458fad0d560102002c00114ce00545388a63035e2a0c0018a7f0036493439987a3000a119c0294017802a29bc0058a85000629fc016807914c200a43888729002e1694854819c807b2a0c00a8a710036493439987a30bd617a4233804508a1005e00a8a710002299c0d38a83019a000c53f800b150a120c31a868f0d222a1c2a684cf032a42bc5328a81210a00fc2a2856b0f861f74372858d0a5a055c53d80170c6d00b60008a6701da00ec2f685eb0dba00a639a801514e2000453381a71506006c9264015800629fc0058a8509062a0c0008a670076006c2f685eb029200f453780ed002a298401480c900f21b7436d870f0df2014453180d300e6098c01686ed14ca119c8538fa3140e2a02028c00114ce03b40dd8054805b17ac2f6800114ce00f453780ed002a2984014803b00f21b743a48a830192000c53f800b150a120c00d806904c61bb402884751515005600a818914c900560018a7f0002299c01e8a6f01da00ec00d85ed0bd600ac00a853701fe003c387807500fa298c02c802d151215ac002402d81b200b405840598002299c01d801b0bda03b401585eb001e01f453180ff0e1e1e8c03a85e914363e840d28a8922da42f4024c4df08ae2a02022c4df1f6900f6024800b150a000c53f80150a9a)))) (q (q (ReplayFast.packedGroup 6 0xd606d8041045602ac1748035231902ae05580df00c6274c2dc8fc2815702ac115806320ca23ac4e885c70b2902ae8328063015623c44d38ef71ca227544c4865f1266272c4f286b306061a8c299828f0ce614ec248855513c102ae03180ab01ba275a055c0ab01c3018c8c440ab80c602ac2e389d0815717bc03180db045a02ac4d240df845601042e1906500c623ac4eb822d015616544d240ab80c63bdc72880ab0cbd0106020806301bb15844d240418cc208ac03183050082036c14989db13a2276432985351cae0fdc24891810d4639d426c40dba0ca018c4754041a30e033201ac66f20ca018c3c08e6f109e37fc42e88eb13ae00d402040d9860a0f2c1b24035845a1964350829306f60c143c187811d721d5c3b28de11db247f401a832308e209cc3be40d380c6276a068c22d0f421d945ea40cd80c6274a059d18d01661e0a065c1a5074903266fd90e70335031e1d1835080931a8c77a40418f423d52011c3b52005005e335809d0746067c0d082190092086c00b848d124e136c2408073047a08fc0118041021d008e0118107088903162829116818300f42ab40bf8912038403940bb82ba35da05bc1bf03862c2a052c17f014902ce3ab8eb90bce0a4c1bd8de11eaa3b641a58683095a46f2057cb4915ea0c74599400b80163962056c0730aba117a015c125005502ae4eb89c923ea274a054c28f0b69029e1428072814b0604003403b8516117a015c03b0056234a051c0af0541025e58c81c9180102461dd8631115d020e80e8246810348ac67a831f1ad101e6002829902ee0dca02fcc651a7e0ce46c24005853200140a9805f161a05ec1b9405f82a600145868299058a1d840a98079000a48d402f4079880a0db202fc153008a0b143b080791c4a00140a4806d04360a6456590a11bbe17e408d820520ca0dcc0a7837507e2456c02f888f133a145c60d8675039e28c2036c16b0b45001614c9065000a0db4036840513c501b614c8761058a00141b9836d00da2b2c832892707c20ebc0af816b01023d1474a408182d60e9400381810ab21a9c8e6888f0a1a26745278a5514ae28c4507833b14790016786808120ca0012040c06d05322b2c8328761058a1ab4142837303ae278c03c83f102ea07542ac816b02f6456c4f4824b00fe180a036c0810d5a0a64565806d06da0dcc20281d703d901b600382990ec20dcc5659065124e0f84616818100d902063b082c5050a1224312407f97e20c646c2407d94ae05c432e4079961243740ba880280eb09cc1348d1a80db1564003816b0b8101a65758a4315d206cc0d6405f885219c4558405d826e096a02dce79087e198c72c84db09123f1202cc49b058615fc77040578bce1a7418286b50a62071202ac5690c1d014e1c68b0880a30ebc02283910419013e35a82f0809b0f341f54041813a0102024c00f1ce5011e11b8010808b10440078412808316ec14d403f82b6058c1ee403d8afa15fc03940318a560ba2007c00f00c6006e5c2899c801f006c205840702ea0dbc0318407081a085c00d90e7031a00c4703800e8063085c203840d0036439c01f840b1c0e0fbc01886bd02820b7425f82f5007a26fc4a18a550f160a5434285b514a100fe00d814101be00fc039810d031205d40c68217081a101c43f803d0082222c837830e8083037c20684070d5a04b483784d5061d00fe2058407141500f6289859f0d59006e10b8407081a102c00d8063007e40741f6803d06de0db41c7871f0aee0fbc016817b001e1af44ba403fa13e0dba00dc063007a1034203801b0082381c6908251149e00be52986cf14a1006e020803d0816103420382dd005e006c01f8309239e1e0c3af8045049a382c71d802d009900fe0238952805f00bc024803f0632254a024cf711c0e010401f802f063204bc01e80df080e0f7c16e80490672418438a87170dfe1de41a789c304c633840268e3b0eb61dfc40c82fb05460af40278ac2809b19f4339897c80930c2435a8319025e29a46108269069e1dcc388925d01fa040c6ed8bff01d639bc0bd86970a863142020c02f0082012401f83191239012601e840b081a101c00d891d008f00b470580459ee20fba020c063125200f420684070816358c01f891d06fa250a01fc40b081a0cb201ec2e907a20f344a2401b88161034203801b007a0fba018c62912520f34174402f805e085c7b8402f881a101c017803d1c1600fc20580310e3e085c17483c300822dcc5b7831706da254a020c337037a071c5c0837515d900fe13d840b01be103420383df17762ddc0948e0b005a2e64137834f0eee1dec3f787db007e2f743569289043238045ec403f89f205242cf85910906118c5ed8be317ae1a1430f403d88161034430403197722f2419b8b74805f0f4c0178ba706722dda017c337066a2dc2007c3d7001d00b61c4929680532b7454b81c91555006e873832c803318843564017813a0b143e3910b0902141200ac09d0ba1004e48786cf1219003e69983d718a20ce46b8400d891609fa005c4890a4a01ca002c41913c5000e331843f203639e424b85bb09b6398c06e848900e615fc8f64001800a002c5328013150a003400a803114e2000c543853d000229840bb805914dd00060098a85001629940018a870a7a001400a803114e2038400c800d0002299c07382310076) (q (ReplayFast.packedGroup 6 0x64c0c7906f1812050a042c6a90056011203fc2e7145101d65278ec7016500ae10b83dd0802085c10d8005001e1aa41f6806d0056382c130801d1fbe02c40bb817b011202e4705848f01e60a7c47182e901e601fc07d86bd011900ae10b8401043600ac74e80b1010a0dca015c217080201b47b8800f0d52022401581051ad634bc15b8c4880571aa40028401042e3dc4036808907be003c03a8079005605ec00d80af00bd00ae10b86a9000a10047b8806d01120f7c007807505d201e41f6801b025a0c0c047802b012e02be35e80d9005a0b8c077402b8d52100410b800f011201e4036800507da086c1ef81910055023e10b82e90436003c0a480730a92122c243888f028d00ae7ef8263119e16ec2a690a1029605a41b0868b091e02bc01583108113085c7b88401000a17842f285df02d63c0c25088d703223f7c7698089011d01d66a38bb51862355468d807506323baa036c5c300da0e920b6ca350d9e03720b2c9210259058e2d98557181205fc1c3415da382212c7a740a78d5a07c400c80a681eb0a7414c8577001e069432286411eae113c19c80f5062e04b207acbf9180e06a457e401f8c4e007c21e40d3921e293419889c081870ba45248941141e28f406189bc819f16cc6044047808e027427740b782c2455c0cf832b01762812049c16b0125025e5e880b7012d012629885d5009103362f380d281430a4c100804501420ddc16c8ebd1d85030e32a80f481070e6c1ca928f010502e61cd82c4815703344ce80cf0172030c05582510cf2081a0adc623046a18020acca990659046608c84291b6d0016002821b00b103fe07f80e0800b01640c580050d5201120a1c3a50285055e4fe849901c1054e2238044800b062c0024141947a0ae4518400580b242a40a0800f080a085c0c4818d02ea48f472d83a50bc200140a180730b0204340a58285091e0536009890a82973f7c1b982610c820a3480d8248828f283c527894105b628c20a1c4870916222c517888f13f104fe1a98044827b0724260413ba1520292035c06b033d04d60a2859e825704ac507413182ca065c640412f8d5e3cc2011c02308c100be011802e8027008c009401b8046006a096c0230c0504ae0118b7e824f008c5b64125804624ea091c0231709048601187d48233008c33841178046051a088c0232521043e01189e88213008c7f2410380463b5a080c02311dd03fe0118ed481fb008c4a840f380462372078c023149503be0118a5481db008c51f40eb804628aa074c023133d039e011897481cb008c52840e18046296206fc023137d03760118a3281b7008c4fd40d98046250a067c023119503360118a368187008c50a40b980462522059c02314bd02ae0118a5c8127008c2e0408d8046240a016c023121900ae03b80bd05e60232014ce0b026e084c12f91971c0e3c741318029013e314c5ad8db91b6a05d4061846717c22fcc0154029826e00a40e481b305962c945ae8b57019e05d40bc8475060e00b40154029826e313c5838c4d036e30440bd817718a2024c014408181022cea051c02314b2008c2ea8a32812302440518ac705562afa051c2b1055e339a048ccf71a960ab456a4071831a05d42d04063804612fa02cc02313c500d611686a1231d008e011806313a2008c51a86d31461008e01a805909b2024403880a300461b4c4b940238046395c325859920ca1f9c36987e31216144452440a38046290403d8a4c80e3024402c802300c6395c77e8e03030e0e740c980a300e206942f083db017101c602c80911cae4194330894b1dfa380c0c9839d0046061c01a806305d20f6403840a38cc2419403186a720da10d2038c66120ca008c03180ab03fe07ec2ee82f90a0601c43538e41044a028a055d06500c604746e8813d00e1024602c80350946419404891850156128c3258023148212443599065121e25144d082e114a502ae36980918946192c1d584d920ca008c485886f10d628f452b85c70cb61f9c3f187b11c06292421584bb054e47d202cd1d7006a419402c82b3121d0166055805923c626f202cc035012202ac3698381004629044e086b30a6a0e741228001149a01644d040ab80c60d7411d8035012216f477e80ab14921b4c52640ab86f21ad483280230bce1a840558a3d1ebe267429a8ffc81574194801892c812316f40668972806b008c03189d3006a128c4e489db001213644ef8327075e0e644c340598d42401a011c02302c2024201ac0630155008e0318023006a45f44ac4023a2fa008c4b986d312ed008e2dc8ef720ca0ba402c80231dfa036436980b3138103664858a57137a283c2eb867a815700d44ac405980c63bdc02c40238b72018c055802322f62562069c5310d3e013a055c02301560336369917b12ed02ae011917b12e5008e2dc8ef720ca18bc01180351cae3bf4363860d06ee02440a789bd060a0ba452b890b1492036433486a10f02034426c40918b7210ea02cc3b70121008e05585b90c5e419401a806300b2246c77e890f00462932059c90f20062932055cef7138201663698034808316c402c403580c6037c05582e90456010406d80350b06033407089db139202cc4eb40cd8b72431c3338e4f052e126c76281831022140201ace5701b60104115806301560ba406980cd0b9e27244eb822d23ea136401a91e31349) (ReplayFast.packedGroup 6 0x1a6c298803907aa021418480430b4a151c3e186f70bce17a452340439fd644ac2e2806b016e053c02186cf0c86290201cd0a907ba200c0c0839700da011c2f0810f00bd0096074801f07fe100c17b82f5001e218401283dd10060cb487382e9009603bc01782510072001c01480a30226165c6144039a1ce200c01e90a9030200a40518047072e044c08785e118c900961ea808500960a5400f83af05ba03bc07285b51d96184440280f0803f100c1d782dd003e0f54012803905ea0bdc074804b010a0a5402e8061007a01be35686110b6a01a60178a4e80c30b9c075405d805203bc04282950d6a04b41818673005e09441d3888c8073007c1ea802505ba03a40428063009601840724025803e0f54096802506fa0212012c01f07aa0b7401286cf00ba012c00d8061149d009600f83d5025a25144e08a5713420f04017401f80720ffc007801f03320bbc012404b824e2502012c03907fe003c00f819924ca068c03482e90b2e2eb200fc06905d20ffc00790e7003e439c01c806905d20ffc201800f24ca06045d6804b00de0a0401282f700ee1ab401e83ac80ef003c932806905d20ffc8738bad009601bc01280750149009614082fb112e38e42bb80e3004a1174052813b0bca45fc35285fe8097003c201806905d20ffc8739265088609bc1d9803907be01dc54a81330422279c39b8089009501de007840300d20ba41ff90e724ca110c137818121f200e41ef8ab31646303c09480770dfa02263ba834d022600a203bc077017a423c09d8cba80df326459881af1839007e00f813101aa21441ee90f10a0e3bec1b9403980d20ba41ff800f20a600e40be90e7003d00e601c812d00d20ba4019905307fe100c007821d00de41c40498089063a2bbc0d48b8281132cc40d48c7480df0874221920b063a08540d78b30807304b4829806905d20ffc201800f07be0234047806f027200cc044819d1f8e087443a835909fa11cc04980f9007206a44f38c7481272d1463d408f801e0ffc174806920a6047c046c01f01130614003406987fe100c04482f505ee0f7403482bd05820044096829906e6459c702817d01020304087406981120f7403491670bc101a604483dd05320ffc201808d06e64994174800f025a0a641b980a505de01a2046c08907ba0bdc17a83ff001e00f42fc8011075a4414049929480d3311418c80688113018c0478817011a02241748403023e032c09680290bc203bc358866f01d203b41818dff0a6a044c61c884914da0c6c413408f87fe0ba40448097011e00b204bcf0102d615b42d1408f824e0a3c40b808d01120ba41ff8403075e0b74074816b0b46170c41a811f01ea0dca046c0e1011345e4367812d010f0e1448540758916051428240338502074a014c16d1461003600680448027039473680e8801b105c001c0030722270400182dd06ee251452980610035000e001839100b9000e0148003001a170c019801307964634737884f1d8e00bc03a403380520e8c016402980521b3c1d1890a8053000c1e5800d0b861b3c1cf812d231a39bc42780219d8e293a009c39f0259000e1cf83910006004c4de800d0b860ddc09682e51281004e1c8800d06ee0e7c09686cf01be170c172812680070ba4006800f05ba0ddc0708a5707221abc4e083a3121e0e7c14989770d3a0c140018a4d01a63b6434087530eae00cc25586e5107a27f41b392591c66161c5204003921e28d452b80e10c9e170c16e8a53002627f4001866309b2082c8a18a410eaa176c2db82b50f96022c8a4401381c21abc52b85c310621ed452085db0255000e02080030bb9003657c840907fe0ddc014839107460e7c009800d023a2a640108577010a04b4154801b001e0b74043890f01c2295c106869d05263fc423f87830b4a1d5c87f819a810f04b41e2809701121b3c043890a8113037407f8f8b0221021e34e86cf08fe48842d28fc2802700a41cf83a307222be420483ff001e080c8b581ff02c2053c09682a90036010c009820d04ca049c0508bf4808728c451e8a57137a0f147a9402995f210241ff800f05d2047c02183a3073e05fc096808722d6407c622806910ee0c7401481b703662bf2043c00f07fe102457c811f07220ba4021801b10fe0ec413281b70366106c58340859382017616b80de80a3037c07083c501d100360f383ff0746003c006402988120ffc1cf8391041a025a006c817040100160a480890b02021410d802b042e3c840bc8193000a1aa44ee906f001a4284844855b0052021c1664029898e13c4028813705d1003601586a9001a064c022400d805209840068217000a02240a48581043601cc046808f074a00ac3548f2100b9003610b8005011205242c0821b00e6023404783a5001e00ac354811f0162496c1c8839f00a200341208265133900360068279111e22ac04bcbf3025900a610d8217003a02c4354800f0436085c015808902921604039808d000a023c010811b00520e9404b800d13ba143c022888f0722030c055409784360524044807300561aa410b8021023600142c0808d011e0e9402ec00f008a05e4028805c80530074311815b079208d431e863f051a1814058832f00a200a408c408f927a148c2cd863f02b5023601582170d520234837408980561aa4044808d82f20112044c02b0d5201140078483042e))) (q (q (ReplayFast.packedGroup 6 0x85c25e801707b9004e07480d90016038402f803301ca094402c83a3008e039c181866f0686004c343833f21ea1db404288491bbe01b4366405f81b20a3c00582e300b2011c07380e9060603840728251103e20d43ae876d0ffe0d04307856b01b90176174802302a20aea02dc6e50521010607680e901ce03f407880dd0082179c35085351c3618cc6fc404181ba170c08888b901fd00360668780800b010408b80050d520f74006404780960832021c88b11ae0eb201fc651085637b434284b880771abc29a8ef323f100e64fe80db006f1b3c005402f8746007200bc003080a00fc01780030802101410d8219002e437401d8301015a41340028018802f002c308804b002d00ce367802c805f427c0018401080a007c0d2802f02d605ec0ba817700720cb401b8033001500de0018405006e00fe01586ac806f00bc001803f04c2127c2008405034a05d4196817702d60dac00f80470bc200bc0018401080a06940ba832d06c200e40bb817b02d6427c00f8037008500ce2f1915b00f200cc1b08eff0087123c471810900bd00ce3568aa1111d00be0ba802f00061004202832d003e05ac0bd8177017200cc02180810259010e092810900160b8c0b2402f80061004202832d06ea427c00f83df044605ec0bb800b005e00cc10c821b02d6000c202801f021e24c401580a6805f016c0178043159e2d1c69281f91ad100be556802f188d010e139812900862ea40b38d2c80b730bc6a28d1900870ce4091402f961607e46134017805e048c096816d00ce049a001c003001e3d9c025839102d605ec0ba8177203a437401c804506ae020c12180910212362c5ef80171a0d000e1d08f67034a05ac2f08002802f0c7c096400380b6000c7b381a5002e3d64021405b9ece069420d404b87220ebc1b7804b02be0ba2025c00b024e0f3409140439dda10b46fd40238206038200bc023002d00de2e183a507e600da011c04300462c1c0db8c10802f027c8a78bec802b00542dd82170072005a00ac5bb013a2b340858107002a15f40aa404787c20b1427690408087008c0dc81cd15f500f60708977121e3acc526402985d2045c1a9821700510026004800a807305ec0ba8033800a155a011c1cb0279002e52b804300b2002c0d2899d006616ec01185830bc2173c0778a3102261dbc4de83911e7619944b98011010e3122019c00b0046173c0778059146227e429a876f23f226f479d89730d3a1482014c39f003b00e4022401587460052005c2e9001627e4518801d14ad00861cf80330061007607780230b5614d42e38e430dce21344ce8021079e2502005c01d09b2002c5248a31005226f44ce8a570046171c07786990bce14d402788491e9e2502014d14d00b1008e51e8023007a00a402c402380460ba401e801d008e45344e74047807a28f42ef8058808305ac067403d810a295c021803d14620ba42ea899d061228f4067814f0576250201ec01d00fe00f402c8041147900f602c8a3d007a3e2c0428a57133a0f14518812d0256484c485403d842e28f400e83a300fe009e0b091570b66417400391c9033e02ec31f8647094a15fc2be8107013203141638027046600f2011c02314ad010e00e807e80830e7c2d9810d239100e600f84188067007c58440238da203ba00ec05914ae008c4de801d01de1a6c019897306fa0c144ce902f078a242c4198533147a00e44a083dd00ca38cc05a40398a6628f41d18023137a03bc1be801d1b1616dc05a84ea806726741a9839f0062007c20c84bd1fd6008c4de801d01de1a6c8178e3d121628f4012d12b0a5e0092011c01d14ae01648a682e9003600a451e853305fe25cc01190dd229a0ba40148a3d14ae0d7403e839112823dac42387df0b1e053c7ef8aa90abe1784906801f0832063402f40298722025a012c39f00e21e4a00ec5a501de16a451e85ad13f2126c90280ef00b216942d48a3d1e020f7407785a9147a16b44fc849b0b4a1a6c3578025137a1af452b80590052242c5188531006225cc00e920505d100c61cf813e8053126c78483a32182120480a8152804b05ac2d0401d860a462a005cf2f003a125c6f38e79050a16ec085800a803b01040a0801d020e379c11c8024803b01048e58e790c2203bc00e80291eb600c41c2896912da25ec4b0895b0f7245344514031920e244447d890111da1ee48a688868053242c8e58e7900821844077802912d225b44bd8961092617a430586770ffa18ac48f40299bce39e4020822901de1a7407b86110d5e293c2f48a3100360c0c19187670ec620047f9860b0a6a282200ed1cb01de0074473837d06fe236a00ecde71cf20a148e58243003a407c0208349087e12a42dd810b00e6026c26a80bf0a26035c2ee802902fe02540648030805318ec5aa8ad9020a1372012c4f50b760e0c02d401f803e100c1d782dd004a00a41ea8085102e225c025801b052a01bc78286eb003d00a6201801f0096009444b8817075e0b7400d83dd00521ab4308806901520532014d1db0b010096012801f07fe100c1d782dd009600cc35680290656006c7738611045201a433c85b51d9a0a543fe87ff010a1fcc42483d50bee0ba48f38a4c8067007c1ff879305ea0bdc014803d0ae20094357801f07fe100c00780f7028a04d403a8e070a0a20140ac832b045200cc15f801b09b2) (ReplayFast.packedGroup 5 0x1408080010bce1a7c29980070f2e209c3c08849001a036433e82951e9e20642c591710015003601b800780b2001c10b80010a6e008403d40078a6e006c1ae8005000201641ee8007006201ea003c2e90a6614dc18487e51c7a0174092400580360004003800d045a004400784d9000a28d406e805b2421001600784d90002001c006822d00220a4c002835d0616018c35085e70a62015c6fc80e0801f00440068293000a0d74003830b00c60c1400086a100b216cc06887550f0220ec1a58f131fe239ac045814f00a212f40cd8e5f1bc603dc01c84b700690036002814c800f00140058007001e1b3c4874007801a002c00384d90022000407080dd01d219bc066884923ce00a2007c00b0246004402c800d0016000400384d90612003c066816c801f0dfc149878106c60ebc018400d800e136400280110002253c4bb896701ce23640069210800f00240964005800e01640028353005d001e02c83a3000a0d4c7f58024800b002c02c83a300221ad400085e7000a1364013869f0032169400780dd01ce004c298830505d212f437b91c9000e1f0c07b84ae801f000402c800509b21a7c00c85a50746126400780388033000402c800509b2009c00e86390c9a00442f3816d025a14c402381271bba00641924027884e10ac8608038803b016400283a3003a16dc007c66b21823c5404e80c70bea010c003800f05921ab2002c3a3000a085c013401d8072136400886b50002179c0b6812d0a620c1418987970f5e3ae401f401980221ad400085e701ba039c298830509fe0e4a009c0110002179c07080dd01ce19bc0244011810a002c02c914d00b243cc01c85df09b205ac1c885a30b863c042d2804b05d2005c001801f22ce2c24000842b0bde00f4008884b1d721b3c0738de10059004633786cc8003004c00c800b0d9e016401583a30d5e26844bb869d060628d40088a410a6a00744e0837d0002013c3c080471e9a251200ec9a100b2377c4a282e90a12294a008ca3512ee268402c802b0746002c008801d1426149c5c58a53089a459c4e0837d0066365c2d2833302ad007651a89a112ee0c0c34e800b0d5e016400e894514a614241e082e9229a2702008ca3512ee268401580111c662704174894514a60df402640338c9e0c52015c00b0246002c3678a3512ee0c0c487800b00b2294c01589c10096251440f82510eba1db43ff812f00aa0d02015c00b14a615ec4bb401d8a623e2c26c8005800a058a00cc013001600643678a4c8033006402c401381e201640098019873e0d4c018801d0432086c01586ad2526006405640138016038402c805f00660e8c009802f008a)) (q (ReplayFast.packedGroup 3 0x392001c05905d2000c00f8017001200042f386990d9e2684006803900a625dc181803b14690036367805900962684000894505d2000c00f8931121e0a3c5a78ecb14a500260028008800f00140038009822a03b2003c059000e13640078015000200340708655003600140908ba1000e002426c400f801a243c00680e106fe0a4c000869900360c2400281010bce003c1b18781104e14d451a400f808e0162006c03700b2001c26c801b001a005401c84910002002407386a1078a0c2400281010bce002c326866f01b20a5494d815d20021e0c2c48368801b006c00483c506ba001400085ef00c60102003c01b0612) (ReplayFast.packedGroup 1 0x58007010a01648a6805900960014000800301c203a406c80230cde1b3442588012136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24585 : (runProg 6 (evenMask 217) (s24585,get4 s24585 0) p24585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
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
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h112 h120 h122 h123 h124
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z755,(R (R Z5704 u120 120) u127 127),Z755,Z755⟩,⟨Z1635,Z7184,Z1635,Z1635⟩,(R (R Z2608 u113 113) u122 122)⟩,⟨⟨(R u65 Z206 65),Z4905,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1008 68),Z6541,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z7359,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u64 Z2864 64)⟩,⟨⟨(R Z465 u14 14),(R (R Z5161 u107 107) u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1234 u120 120),Z6905,(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z2016,Z7528,Z2016,Z2016⟩,Z3378⟩,⟨⟨(R u78 Z685 78),(R Z5419 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1511,Z7057,Z1511,Z1511⟩,⟨(R (R Z2290 u107 107) u112 112),Z7721,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5769 u48 48) u112 112) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z7218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z2706 124)⟩,⟨⟨Z281,(R (R Z4945 u48 48) u112 112),Z281,Z281⟩,⟨(R Z1070 u87 87),Z6740,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1911 117),Z7414,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5209 u87 87) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1310,Z6935,Z1310,Z1310⟩,⟨(R Z2056 u48 48),Z7579,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3427⟩,⟨⟨(R u78 Z703 78),(R (R (R (R Z5493 u48 48) u91 91) u112 112) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1539,Z7092,Z1539,Z1539⟩,⟨(R (R Z2346 u105 105) u125 125),Z7756,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z908,(R (R (R Z5822 u48 48) u112 112) u127 127),Z908,Z908⟩,⟨Z1760,Z7250,Z1760,Z1760⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z5029 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1118,Z6803,Z1118,Z1118⟩,⟨Z1955,Z7450,Z1955,Z1955⟩,Z3204⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1367 u59 59),Z6979,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2154,Z7633,Z2154,Z2154⟩,Z3489⟩,⟨⟨Z719,(R (R (R Z5571 u48 48) u112 112) u127 127),Z719,Z719⟩,⟨Z1564,Z7123,Z1564,Z1564⟩,⟨(R Z2395 u112 112),Z7805,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4486 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z5989,(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7281,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z378 68),(R Z5090 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1184,Z6860,Z1184,Z1184⟩,⟨Z1982,Z7492,Z1982,Z1982⟩,Z3323⟩,⟨⟨(R u78 Z629 78),(R Z5369 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1453,Z7018,Z1453,Z1453⟩,⟨Z2193,Z7685,Z2193,Z2193⟩,Z3546⟩,⟨⟨Z739,(R (R Z5646 u115 115) u127 127),Z739,Z739⟩,⟨Z1608,Z7142,Z1608,Z1608⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5728 u120 120),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1643,Z7189,Z1643,Z1643⟩,Z2623⟩,⟨⟨Z225,(R Z4921 u87 87),Z225,Z225⟩,⟨(R u68 Z1015 68),Z6557,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z7379,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878⟩,⟨⟨(R u78 Z478 78),(R (R Z5172 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1248 57),Z6910,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2022,Z7536,Z2022,Z2022⟩,Z3386⟩,⟨⟨(R u78 Z689 78),(R (R Z5442 u91 91) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1524 u14 14),Z7071,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2308,Z7736,Z2308,Z2308⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R (R Z5785 u120 120) u127 127),Z864,Z864⟩,⟨Z1723,Z7224,Z1723,Z1723⟩,(R u53 Z2724 53)⟩,⟨⟨Z304,(R (R Z4972 u48 48) u112 112),Z304,Z304⟩,⟨Z1084,Z6754,Z1084,Z1084⟩,⟨Z1924,Z7428,Z1924,Z1924⟩,(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,Z6941,Z1328,Z1328⟩,⟨(R Z2078 u112 112),Z7588,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3443⟩,⟨⟨Z707,(R (R Z5525 u48 48) u112 112),Z707,Z707⟩,⟨(R u78 Z1543 78),Z7103,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2354,Z7761,Z2354,Z2354⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z915,(R (R (R Z5839 u48 48) u112 112) u120 120),Z915,Z915⟩,⟨Z1764,Z7254,Z1764,Z1764⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1126,Z6823,Z1126,Z1126⟩,⟨Z1963,Z7463,Z1963,Z1963⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z5308 u87 87) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1415,Z6989,Z1415,Z1415⟩,⟨Z2160,Z7641,Z2160,Z2160⟩,Z3500⟩,⟨⟨Z723,(R (R Z5591 u48 48) u112 112),Z723,Z723⟩,⟨Z1568,Z7128,Z1568,Z1568⟩,⟨Z2414,Z7838,Z2414,Z2414⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4653 u48 48) u112 112) u115 115),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),Z6197,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z7296,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z392 1),(R Z5114 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z6884,Z1195,Z1195⟩,⟨Z1986,Z7504,Z1986,Z1986⟩,Z3339⟩,⟨⟨(R u78 Z634 78),(R (R Z5386 u107 107) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z7031,Z1473,Z1473⟩,⟨Z2204,Z7693,Z2204,Z2204⟩,Z3570⟩,⟨⟨Z743,(R (R Z5665 u48 48) u112 112),Z743,Z743⟩,⟨Z1614,Z7156,Z1614,Z1614⟩,(R u57 (R u53 Z2518 53) 57),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R Z5736 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1654 u128 128),Z7193,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2666⟩,⟨⟨Z251,(R Z4927 u87 87),Z251,Z251⟩,⟨(R u53 Z1030 53),Z6716,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),Z7388,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2926 57)⟩,⟨⟨Z493,(R (R Z5183 u115 115) u120 120),Z493,Z493⟩,⟨Z1293,Z6917,Z1293,Z1293⟩,⟨Z2026,Z7555,Z2026,Z2026⟩,Z3413⟩,⟨⟨(R u78 Z693 78),(R (R Z5449 u91 91) u115 115),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1529 78),Z7077,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2319,Z7744,Z2319,Z2319⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u120 120),Z888,Z888⟩,⟨Z1736,Z7235,Z1736,Z1736⟩,(R u53 Z2728 53)⟩,⟨⟨(R Z328 u87 87),(R (R Z4984 u48 48) u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1093,Z6781,Z1093,Z1093⟩,⟨Z1935,Z7434,Z1935,Z1935⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z5245 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6949,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u57 Z2086 57),Z7599,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3467⟩,⟨⟨Z711,(R (R Z5544 u48 48) u112 112),Z711,Z711⟩,⟨Z1554,Z7112,Z1554,Z1554⟩,⟨Z2379,Z7773,Z2379,Z2379⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3891,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z935,(R (R (R Z5845 u48 48) u112 112) u115 115),Z935,Z935⟩,⟨Z1788,Z7261,Z1788,Z1788⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,Z6836,Z1135,Z1135⟩,⟨Z1969,Z7471,Z1969,Z1969⟩,(R u64 Z3268 64)⟩,⟨⟨Z615,(R Z5325 u91 91),Z615,Z615⟩,⟨Z1431,Z6996,Z1431,Z1431⟩,⟨Z2177,Z7647,Z2177,Z2177⟩,Z3506⟩,⟨⟨Z731,(R (R (R Z5618 u48 48) u107 107) u112 112),Z731,Z731⟩,⟨Z1572,Z7133,Z1572,Z1572⟩,Z2418,Z3725⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z986 4),Z6309,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z7304,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z418 65),(R Z5126 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,Z6892,Z1203,Z1203⟩,⟨Z2007,Z7514,Z2007,Z2007⟩,Z3353⟩,⟨⟨Z641,(R (R (R Z5398 u48 48) u112 112) u115 115),Z641,Z641⟩,⟨(R Z1497 u125 125),Z7040,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2242,Z7701,Z2242,Z2242⟩,Z3579⟩,⟨⟨Z747,(R (R Z5680 u48 48) u112 112),Z747,Z747⟩,⟨(R u64 Z1619 64),Z7167,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2573,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z796 78),(R (R Z5761 u48 48) u112 112),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1658 u128 128),Z7200,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2689⟩,⟨⟨(R u78 Z268 78),(R Z4935 u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 Z1058 117),Z6725,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z7401,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57)⟩,⟨⟨Z518,(R (R Z5193 u87 87) u91 91),Z518,Z518⟩,⟨Z1300,Z6928,Z1300,Z1300⟩,⟨Z2030,Z7574,Z2030,Z2030⟩,Z3420⟩,⟨⟨(R u78 Z699 78),(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1533,Z7086,Z1533,Z1533⟩,⟨Z2336,Z7749,Z2336,Z2336⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,(R (R Z5817 u48 48) u112 112),Z897,Z897⟩,⟨Z1746,Z7245,Z1746,Z1746⟩,(R u53 Z2735 53)⟩,⟨⟨(R Z333 u87 87),(R Z4998 u120 120),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1105,Z6790,Z1105,Z1105⟩,⟨Z1945,Z7444,Z1945,Z1945⟩,(R u64 Z3172 64)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,Z6973,Z1349,Z1349⟩,⟨Z2147,Z7620,Z2147,Z2147⟩,Z3472⟩,⟨⟨Z715,(R (R Z5566 u48 48) u112 112),Z715,Z715⟩,⟨Z1558,Z7118,Z1558,Z1558⟩,⟨(R u78 Z2384 78),Z7784,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4286 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5852 u48 48) u112 112) u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1813 u107 107),Z7268,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z5081 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1153,Z6845,Z1153,Z1153⟩,⟨Z1974,Z7479,Z1974,Z1974⟩,(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩,⟨⟨(R Z623 u14 14),(R (R Z5345 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u124 Z1439 124),Z7005,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7674,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3534⟩,⟨⟨Z735,(R (R (R Z5633 u48 48) u112 112) u115 115),Z735,Z735⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z7138,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,(R Z2426 u48 48),Z3730⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),Z6453,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z7341,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2819 53)⟩,⟨⟨Z450,(R (R Z5141 u48 48) u112 112),Z450,Z450⟩,⟨(R (R Z1230 u87 87) u120 120),Z6901,(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z2011,Z7523,Z2011,Z2011⟩,Z3372⟩,⟨⟨(R u78 Z681 78),(R Z5407 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1501,Z7045,Z1501,Z1501⟩,⟨(R (R Z2267 u48 48) u60 60),Z7708,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3586⟩,⟨⟨Z751,(R (R (R Z5689 u48 48) u112 112) u120 120),Z751,Z751⟩,⟨(R u64 Z1625 64),Z7174,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2585,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z756,(R Z5707 u127 127),Z756,Z756⟩,⟨Z1637,Z7185,Z1637,Z1637⟩,(R Z2609 u113 113)⟩,⟨⟨(R u65 Z212 65),Z4907,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),Z6545,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z7366,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2866⟩,⟨⟨(R Z466 u14 14),(R Z5163 u107 107),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1239 57),Z6906,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2018,Z7529,Z2018,Z2018⟩,Z3382⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1513,Z7058,Z1513,Z1513⟩,⟨Z2295,Z7723,Z2295,Z2295⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z7220,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 Z2707 124)⟩,⟨⟨Z301,(R Z4948 u120 120),Z301,Z301⟩,⟨Z1076,Z6745,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z7420,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2956 57)⟩,⟨⟨Z546,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z546,Z546⟩,⟨Z1313,Z6936,Z1313,Z1313⟩,⟨Z2057,Z7582,Z2057,Z2057⟩,Z3428⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1540 78),Z7093,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7757,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z911,(R Z5827 u127 127),Z911,Z911⟩,⟨Z1761,Z7251,Z1761,Z1761⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z341 4),(R (R Z5036 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1121,Z6809,Z1121,Z1121⟩,⟨Z1957,Z7451,Z1957,Z1957⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z6980,Z1394,Z1394⟩,⟨Z2155,Z7634,Z2155,Z2155⟩,Z3491⟩,⟨⟨Z720,(R Z5576 u127 127),Z720,Z720⟩,⟨Z1565,Z7124,Z1565,Z1565⟩,⟨Z2401,Z7812,Z2401,Z2401⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4509 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z970,Z6061,Z970,Z970⟩,⟨Z1818,Z7283,Z1818,Z1818⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1186,Z6871,Z1186,Z1186⟩,⟨Z1983,Z7501,Z1983,Z1983⟩,Z3325⟩,⟨⟨(R u78 Z631 78),(R (R Z5375 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,Z7023,Z1469,Z1469⟩,⟨Z2194,Z7688,Z2194,Z2194⟩,Z3563⟩,⟨⟨Z740,(R Z5648 u120 120),Z740,Z740⟩,⟨Z1611,Z7143,Z1611,Z1611⟩,(R (R Z2451 u112 112) u127 127),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z5732 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1646,Z7190,Z1646,Z1646⟩,(R Z2634 u59 59)⟩,⟨⟨Z228,(R Z4923 u87 87),Z228,Z228⟩,⟨(R u68 Z1016 68),Z6561,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z7384,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1288,Z6913,Z1288,Z1288⟩,⟨Z2023,Z7537,Z2023,Z2023⟩,Z3388⟩,⟨⟨(R u78 Z690 78),(R Z5444 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1526 u14 14),Z7072,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2310,Z7737,Z2310,Z2310⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3840,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z879,(R Z5788 u127 127),Z879,Z879⟩,⟨Z1729,Z7228,Z1729,Z1729⟩,(R u53 Z2725 53)⟩,⟨⟨Z306,(R Z4975 u120 120),Z306,Z306⟩,⟨Z1087,Z6755,Z1087,Z1087⟩,⟨Z1929,Z7429,Z1929,Z1929⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z555 4),(R Z5233 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6942,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7592,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3445⟩,⟨⟨Z708,(R Z5528 u120 120),Z708,Z708⟩,⟨(R u78 Z1545 78),Z7105,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2356,Z7763,Z2356,Z2356⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3884,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z916,(R (R Z5841 u48 48) u112 112),Z916,Z916⟩,⟨Z1770,Z7255,Z1770,Z1770⟩,Z2753⟩,⟨⟨(R u4 Z351 4),(R Z5052 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1127,Z6826,Z1127,Z1127⟩,⟨Z1965,Z7464,Z1965,Z1965⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5309 u87 87) u120 120) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1417 u60 60),Z6990,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2161,Z7643,Z2161,Z2161⟩,Z3501⟩,⟨⟨Z724,(R Z5597 u127 127),Z724,Z724⟩,⟨Z1569,Z7129,Z1569,Z1569⟩,⟨Z2415,Z7840,Z2415,Z2415⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),Z6209,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z7297,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z396 1),(R (R Z5120 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,Z6886,Z1197,Z1197⟩,⟨Z1998,Z7506,Z1998,Z1998⟩,Z3341⟩,⟨⟨(R u78 Z635 78),(R (R Z5390 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,Z7034,Z1487,Z1487⟩,⟨Z2207,Z7694,Z2207,Z2207⟩,Z3574⟩,⟨⟨Z744,(R Z5671 u127 127),Z744,Z744⟩,⟨(R u64 Z1615 64),Z7160,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 (R u53 Z2524 53) 57),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1655 u128 128),Z7197,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2667⟩,⟨⟨(R Z254 u14 14),(R Z4929 u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u53 Z1032 53),Z6719,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z7392,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2927 57)⟩,⟨⟨Z512,(R Z5188 u120 120),Z512,Z512⟩,⟨Z1294,Z6921,Z1294,Z1294⟩,⟨Z2027,Z7557,Z2027,Z2027⟩,Z3415⟩,⟨⟨(R u78 Z694 78),(R (R Z5450 u91 91) u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1530,Z7079,Z1530,Z1530⟩,⟨Z2320,Z7745,Z2320,Z2320⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z891,(R (R (R Z5800 u48 48) u107 107) u112 112),Z891,Z891⟩,⟨Z1737,Z7238,Z1737,Z1737⟩,(R u53 Z2729 53)⟩,⟨⟨Z329,(R Z4990 u127 127),Z329,Z329⟩,⟨Z1098,Z6783,Z1098,Z1098⟩,⟨Z1937,Z7435,Z1937,Z1937⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5246 u87 87) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),Z6956,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2089 57),Z7601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨Z712,(R (R (R Z5552 u48 48) u107 107) u112 112),Z712,Z712⟩,⟨Z1555,Z7113,Z1555,Z1555⟩,⟨(R u78 Z2381 78),Z7778,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4162 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z938,(R (R (R (R Z5846 u48 48) u112 112) u115 115) u127 127),Z938,Z938⟩,⟨Z1789,Z7262,Z1789,Z1789⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z365 68),(R Z5071 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,Z6837,Z1137,Z1137⟩,⟨Z1971,Z7475,Z1971,Z1971⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z620 u14 14),(R (R Z5333 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u124 Z1433 124),Z6997,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2180,Z7648,Z2180,Z2180⟩,Z3527⟩,⟨⟨Z732,(R (R Z5625 u48 48) u112 112),Z732,Z732⟩,⟨Z1573,Z7134,Z1573,Z1573⟩,Z2419,Z3726⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4666 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z987 4),Z6333,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z7305,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z5131 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1208,Z6893,Z1208,Z1208⟩,⟨Z2008,Z7516,Z2008,Z2008⟩,Z3355⟩,⟨⟨Z651,(R (R (R Z5399 u48 48) u112 112) u120 120),Z651,Z651⟩,⟨(R (R Z1498 u89 89) u125 125),Z7042,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2263 u48 48) u60 60),Z7702,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3582⟩,⟨⟨Z748,(R Z5686 u127 127),Z748,Z748⟩,⟨(R u64 Z1621 64),Z7168,(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2576,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z798 78),(R Z5764 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1659,Z7204,Z1659,Z1659⟩,(R Z2690 u60 60)⟩,⟨⟨(R u78 Z269 78),(R (R Z4936 u87 87) u127 127),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1059 117),Z6727,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),Z7402,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z540 u91 91),(R Z5194 u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1301,Z6929,Z1301,Z1301⟩,⟨Z2033,Z7575,Z2033,Z2033⟩,Z3422⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1534 78),Z7087,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7750,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,(R (R (R Z5818 u48 48) u112 112) u115 115),Z899,Z899⟩,⟨Z1749,Z7246,Z1749,Z1749⟩,(R u53 Z2736 53)⟩,⟨⟨Z334,(R (R Z5005 u48 48) u112 112),Z334,Z334⟩,⟨Z1108,Z6791,Z1108,Z1108⟩,⟨Z1949,Z7445,Z1949,Z1949⟩,(R u64 Z3173 64)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,Z6976,Z1355,Z1355⟩,⟨Z2148,Z7621,Z2148,Z2148⟩,Z3473⟩,⟨⟨Z716,(R (R (R Z5567 u48 48) u112 112) u115 115),Z716,Z716⟩,⟨Z1561,Z7119,Z1561,Z1561⟩,⟨(R u78 Z2392 78),Z7787,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4442 u48 48) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R Z5859 u120 120) u127 127),(R (R Z966 u87 87) u115 115),(R (R Z966 u87 87) u115 115)⟩,⟨(R Z1814 u115 115),Z7274,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z372 68),(R Z5084 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1155,Z6852,Z1155,Z1155⟩,⟨Z1975,Z7481,Z1975,Z1975⟩,Z3317⟩,⟨⟨(R u78 Z626 78),(R Z5348 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1441 u91 91),Z7006,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7675,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3538⟩,⟨⟨Z736,(R (R (R Z5634 u48 48) u112 112) u120 120),Z736,Z736⟩,⟨(R (R Z1602 u91 91) u127 127),Z7139,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2442,Z3732⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z4672 u48 48) u112 112) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u68 Z1002 68),Z6493,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z7343,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2820 53)⟩,⟨⟨Z456,(R Z5144 u120 120),Z456,Z456⟩,⟨(R (R Z1231 u87 87) u120 120),Z6902,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2012,Z7525,Z2012,Z2012⟩,Z3373⟩,⟨⟨(R u78 Z682 78),(R (R Z5408 u115 115) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1505,Z7048,Z1505,Z1505⟩,⟨(R (R Z2268 u48 48) u60 60),Z7710,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3587⟩,⟨⟨Z752,(R (R Z5691 u48 48) u112 112),Z752,Z752⟩,⟨(R u64 Z1626 64),Z7177,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2598,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R (R (R Z5718 u48 48) u107 107) u112 112),Z758,Z758⟩,⟨Z1638,Z7186,Z1638,Z1638⟩,(R (R Z2610 u113 113) u122 122)⟩,⟨⟨(R u65 Z213 65),(R (R Z4914 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),Z6549,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z7367,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u78 Z472 78),(R (R Z5165 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),Z6907,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2020,Z7531,Z2020,Z2020⟩,Z3384⟩,⟨⟨(R u78 Z687 78),(R (R Z5430 u91 91) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1518,Z7066,Z1518,Z1518⟩,⟨Z2299,Z7727,Z2299,Z2299⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z5772 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7221,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R (R Z2715 u115 115) u120 120)⟩,⟨⟨Z302,(R (R (R Z4959 u48 48) u91 91) u112 112),Z302,Z302⟩,⟨Z1079,Z6746,Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z7423,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1314,Z6937,Z1314,Z1314⟩,⟨Z2060,Z7584,Z2060,Z2060⟩,Z3430⟩,⟨⟨Z705,(R (R Z5514 u48 48) u112 112),Z705,Z705⟩,⟨Z1541,Z7096,Z1541,Z1541⟩,⟨Z2348,Z7759,Z2348,Z2348⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z913,(R Z5837 u127 127),Z913,Z913⟩,⟨Z1762,Z7252,Z1762,Z1762⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1123,Z6815,Z1123,Z1123⟩,⟨Z1961,Z7457,Z1961,Z1961⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z5297 u48 48) u87 87) u112 112) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1395,Z6982,Z1395,Z1395⟩,⟨Z2157,Z7639,Z2157,Z2157⟩,Z3495⟩,⟨⟨Z721,(R (R Z5583 u120 120) u127 127),Z721,Z721⟩,⟨Z1566,Z7125,Z1566,Z1566⟩,⟨Z2412,Z7827,Z2412,Z2412⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4511 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z973 4),Z6129,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z7287,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2786 117)⟩,⟨⟨Z387,(R (R Z5108 u48 48) u112 112),Z387,Z387⟩,⟨Z1189,Z6872,Z1189,Z1189⟩,⟨Z1984,Z7502,Z1984,Z1984⟩,Z3331⟩,⟨⟨(R u78 Z632 78),Z5376,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,Z7025,Z1470,Z1470⟩,⟨Z2196,Z7691,Z2196,Z2196⟩,Z3566⟩,⟨⟨Z741,(R (R Z5649 u120 120) u127 127),Z741,Z741⟩,⟨Z1612,Z7145,Z1612,Z1612⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R (R Z5733 u48 48) u112 112) u115 115),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1649,Z7191,Z1649,Z1649⟩,(R Z2635 u59 59)⟩,⟨⟨(R Z249 u14 14),(R Z4924 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1018,Z6653,Z1018,Z1018⟩,⟨Z1871,Z7385,Z1871,Z1871⟩,Z2882⟩,⟨⟨(R u78 Z485 78),(R (R Z5176 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1289,Z6914,Z1289,Z1289⟩,⟨Z2024,Z7544,Z2024,Z2024⟩,Z3390⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1527,Z7073,Z1527,Z1527⟩,⟨Z2316,Z7738,Z2316,Z2316⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R (R (R Z5789 u48 48) u107 107) u112 112),Z882,Z882⟩,⟨Z1734,Z7232,Z1734,Z1734⟩,(R u53 Z2726 53)⟩,⟨⟨Z316,Z4977,Z316,Z316⟩,⟨Z1088,Z6760,Z1088,Z1088⟩,⟨Z1931,Z7431,Z1931,Z1931⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z5234 u87 87) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6943,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7593,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3446⟩,⟨⟨Z709,(R Z5531 u127 127),Z709,Z709⟩,⟨(R u78 Z1546 78),Z7107,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2365,Z7771,Z2365,Z2365⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3885,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z917,(R (R (R Z5842 u48 48) u112 112) u127 127),Z917,Z917⟩,⟨Z1782,Z7258,Z1782,Z1782⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z5053 u120 120) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1128,Z6827,Z1128,Z1128⟩,⟨Z1966,Z7465,Z1966,Z1966⟩,(R Z3237 u59 59)⟩,⟨⟨Z595,(R (R Z5312 u87 87) u127 127),Z595,Z595⟩,⟨(R Z1419 u60 60),Z6992,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2173,Z7645,Z2173,Z2173⟩,Z3503⟩,⟨⟨Z725,(R (R Z5610 u48 48) u112 112),Z725,Z725⟩,⟨Z1570,Z7131,Z1570,Z1570⟩,⟨Z2416,Z7843,Z2416,Z2416⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z982 4),Z6221,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z7298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z398 1),(R Z5123 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z6890,Z1198,Z1198⟩,⟨Z2003,Z7509,Z2003,Z2003⟩,Z3351⟩,⟨⟨Z637,(R Z5393 u120 120),Z637,Z637⟩,⟨(R (R Z1495 u89 89) u125 125),Z7038,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2212 u59 59),Z7695,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3575⟩,⟨⟨Z745,(R (R (R Z5673 u48 48) u107 107) u112 112),Z745,Z745⟩,⟨(R u64 Z1616 64),Z7161,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 (R u53 Z2525 53) 57),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z786 78),(R Z5748 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1656 u128 128),Z7198,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2678⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u53 Z1038 53),Z6721,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),Z7395,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2928 57)⟩,⟨⟨Z514,(R (R Z5189 u120 120) u127 127),Z514,Z514⟩,⟨Z1296,Z6922,Z1296,Z1296⟩,⟨Z2028,Z7561,Z2028,Z2028⟩,Z3417⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1531,Z7080,Z1531,Z1531⟩,⟨Z2321,Z7746,Z2321,Z2321⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z894,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z894,Z894⟩,⟨Z1743,Z7242,Z1743,Z1743⟩,(R u53 Z2731 53)⟩,⟨⟨(R Z330 u87 87),Z4992,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1100,Z6787,Z1100,Z1100⟩,⟨Z1939,Z7441,Z1939,Z1939⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,Z6964,Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z7602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨Z713,(R (R Z5559 u48 48) u112 112),Z713,Z713⟩,⟨Z1556,Z7115,Z1556,Z1556⟩,⟨Z2382,Z7779,Z2382,Z2382⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z940,(R (R (R Z5848 u48 48) u112 112) u120 120),Z940,Z940⟩,⟨Z1790,Z7263,Z1790,Z1790⟩,(R u53 Z2758 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z5072 u87 87) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,Z6839,Z1146,Z1146⟩,⟨Z1972,Z7476,Z1972,Z1972⟩,(R u64 Z3279 64)⟩,⟨⟨(R Z621 u14 14),(R Z5336 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u124 Z1435 124),Z6998,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7649,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3530⟩,⟨⟨Z733,(R Z5631 u127 127),Z733,Z733⟩,⟨Z1582,Z7135,Z1582,Z1582⟩,Z2420,Z3727⟩⟩,⟨⟨⟨Z175,(R (R Z4668 u48 48) u112 112),Z175,Z175⟩,⟨(R u4 Z989 4),Z6361,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z7310,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5134 u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1219,Z6898,Z1219,Z1219⟩,⟨Z2009,Z7518,Z2009,Z2009⟩,Z3357⟩,⟨⟨(R u78 Z679 78),(R (R Z5401 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7043,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2264 u48 48),Z7703,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3583⟩,⟨⟨Z749,(R (R Z5687 u48 48) u112 112),Z749,Z749⟩,⟨Z1623,Z7170,Z1623,Z1623⟩,Z2581,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u112 112),Z5766,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u1 Z1663 1),Z7205,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2691 u60 60)⟩,⟨⟨(R u78 Z274 78),(R Z4937 u91 91),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 Z1067 117),Z6728,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z7408,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R (R Z5201 u48 48) u87 87) u112 112),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1302,Z6932,Z1302,Z1302⟩,⟨(R Z2052 u48 48),Z7576,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3424⟩,⟨⟨(R u78 Z701 78),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1536 78),Z7089,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7751,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,(R (R (R Z5819 u48 48) u112 112) u120 120),Z901,Z901⟩,⟨Z1750,Z7248,Z1750,Z1750⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z335 4),(R (R Z5014 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1114,Z6794,Z1114,Z1114⟩,⟨Z1952,Z7448,Z1952,Z1952⟩,(R u64 Z3174 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z5278 u48 48) u87 87) u107 107) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z6977,Z1358,Z1358⟩,⟨Z2149,Z7623,Z2149,Z2149⟩,Z3475⟩,⟨⟨Z717,(R (R (R Z5568 u48 48) u112 112) u120 120),Z717,Z717⟩,⟨Z1562,Z7120,Z1562,Z1562⟩,⟨(R u78 Z2393 78),Z7788,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4443 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z5864 u115 115) u120 120),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R (R Z1815 u107 107) u115 115),Z7279,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z373 68),Z5086,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,Z6853,Z1182,Z1182⟩,⟨Z1976,Z7483,Z1976,Z1976⟩,Z3319⟩,⟨⟨(R u78 Z627 78),(R (R Z5356 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1447,Z7007,Z1447,Z1447⟩,⟨(R Z2188 u122 122),Z7682,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3539⟩,⟨⟨Z737,(R (R Z5636 u48 48) u112 112),Z737,Z737⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z7140,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3733⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4731 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),Z6533,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z7351,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z461 u14 14),(R (R Z5150 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1232 u87 87) u120 120),Z6903,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2013,Z7526,Z2013,Z2013⟩,Z3375⟩,⟨⟨(R u78 Z683 78),(R (R Z5414 u120 120) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1507,Z7050,Z1507,Z1507⟩,⟨(R u124 Z2282 124),Z7719,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3589⟩,⟨⟨Z753,(R (R (R Z5692 u48 48) u112 112) u127 127),Z753,Z753⟩,⟨Z1627,Z7178,Z1627,Z1627⟩,Z2602,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u14 14),(R (R Z5725 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1640,Z7188,Z1640,Z1640⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R u65 Z214 65),(R Z4917 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1013 68),Z6553,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z7368,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u78 Z473 78),(R Z5168 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1244 57),Z6908,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2021,Z7535,Z2021,Z2021⟩,Z3385⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1521 u14 14),Z7068,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2304,Z7728,Z2304,Z2304⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z7223,Z1712,Z1712⟩,(R u53 Z2722 53)⟩,⟨⟨Z303,Z4966,Z303,Z303⟩,⟨Z1082,Z6749,Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z7425,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u4 Z551 4),(R Z5222 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,Z6940,Z1325,Z1325⟩,⟨(R (R Z2077 u112 112) u120 120),Z7586,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3441⟩,⟨⟨Z706,(R Z5520 u127 127),Z706,Z706⟩,⟨(R u78 Z1542 78),Z7098,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2353,Z7760,Z2353,Z2353⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R (R (R Z5838 u48 48) u112 112) u115 115),Z914,Z914⟩,⟨Z1763,Z7253,Z1763,Z1763⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z5040 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1124,Z6820,Z1124,Z1124⟩,⟨Z1962,Z7458,Z1962,Z1962⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5303 u87 87) u115 115) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1396,Z6988,Z1396,Z1396⟩,⟨Z2159,Z7640,Z2159,Z2159⟩,Z3498⟩,⟨⟨Z722,(R Z5586 u127 127),Z722,Z722⟩,⟨Z1567,Z7126,Z1567,Z1567⟩,⟨Z2413,Z7837,Z2413,Z2413⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4650 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z976 4),Z6193,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z7290,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z389 1),(R Z5111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,Z6878,Z1191,Z1191⟩,⟨Z1985,Z7503,Z1985,Z1985⟩,Z3337⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z7027,Z1472,Z1472⟩,⟨Z2198,Z7692,Z2198,Z2198⟩,Z3568⟩,⟨⟨Z742,(R Z5663 u107 107),Z742,Z742⟩,⟨(R u64 Z1613 64),Z7150,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u57 (R u53 Z2512 53) 57),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u48 48),(R (R (R Z5734 u48 48) u112 112) u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1653,Z7192,Z1653,Z1653⟩,(R Z2639 u59 59)⟩,⟨⟨(R Z250 u14 14),(R Z4925 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),Z6689,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z7386,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2916 57)⟩,⟨⟨Z490,(R (R (R Z5177 u48 48) u112 112) u127 127),Z490,Z490⟩,⟨Z1291,Z6915,Z1291,Z1291⟩,⟨Z2025,Z7554,Z2025,Z2025⟩,Z3412⟩,⟨⟨(R u78 Z692 78),(R Z5448 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1528,Z7074,Z1528,Z1528⟩,⟨Z2318,Z7743,Z2318,Z2318⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R (R Z5796 u48 48) u107 107) u112 112),Z887,Z887⟩,⟨Z1735,Z7234,Z1735,Z1735⟩,(R u53 Z2727 53)⟩,⟨⟨Z322,(R Z4978 u127 127),Z322,Z322⟩,⟨Z1090,Z6761,Z1090,Z1090⟩,⟨Z1933,Z7432,Z1933,Z1933⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6944,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7594,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3465⟩,⟨⟨Z710,(R (R Z5535 u48 48) u112 112),Z710,Z710⟩,⟨Z1553,Z7108,Z1553,Z1553⟩,⟨(R (R Z2370 u14 14) u48 48),Z7772,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3886,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z922,(R (R (R (R Z5843 u48 48) u112 112) u115 115) u120 120),Z922,Z922⟩,⟨Z1787,Z7259,Z1787,Z1787⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z353 4),(R Z5059 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1134,Z6835,Z1134,Z1134⟩,⟨Z1968,Z7470,Z1968,Z1968⟩,(R u64 Z3266 64)⟩,⟨⟨Z599,(R (R (R Z5320 u48 48) u91 91) u112 112),Z599,Z599⟩,⟨(R Z1420 u60 60),Z6995,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2175,Z7646,Z2175,Z2175⟩,Z3505⟩,⟨⟨Z728,(R Z5613 u120 120),Z728,Z728⟩,⟨Z1571,Z7132,Z1571,Z1571⟩,⟨Z2417,Z7849,Z2417,Z2417⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z984 4),Z6253,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z7303,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),Z5125,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z6891,Z1202,Z1202⟩,⟨Z2004,Z7513,Z2004,Z2004⟩,Z3352⟩,⟨⟨Z639,(R (R Z5397 u48 48) u112 112),Z639,Z639⟩,⟨(R (R Z1496 u89 89) u125 125),Z7039,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2215 u59 59),Z7699,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3577⟩,⟨⟨Z746,(R (R Z5676 u107 107) u120 120),Z746,Z746⟩,⟨Z1618,Z7165,Z1618,Z1618⟩,Z2560,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z787 78),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1657 u128 128),Z7199,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2679⟩,⟨⟨(R u78 Z263 78),(R Z4931 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1056 117),Z6722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z7400,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z515,(R Z5192 u127 127),Z515,Z515⟩,⟨Z1299,Z6923,Z1299,Z1299⟩,⟨Z2029,Z7567,Z2029,Z2029⟩,Z3418⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1532 78),Z7083,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2325,Z7748,Z2325,Z2325⟩,Z3629⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,(R (R Z5812 u107 107) u120 120),Z895,Z895⟩,⟨Z1744,Z7244,Z1744,Z1744⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z332 u87 87),(R (R Z4995 u48 48) u112 112),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1101,Z6788,Z1101,Z1101⟩,⟨Z1942,Z7442,Z1942,Z1942⟩,(R u64 Z3170 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5254 u87 87) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,Z6972,Z1347,Z1347⟩,⟨Z2136,Z7619,Z2136,Z2136⟩,Z3471⟩,⟨⟨Z714,(R Z5565 u127 127),Z714,Z714⟩,⟨Z1557,Z7116,Z1557,Z1557⟩,⟨(R u78 Z2383 78),Z7783,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4251 u87 87) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z941,(R (R (R (R Z5849 u48 48) u112 112) u120 120) u127 127),Z941,Z941⟩,⟨Z1791,Z7267,Z1791,Z1791⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z367 68),Z5076,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1151,Z6844,Z1151,Z1151⟩,⟨Z1973,Z7477,Z1973,Z1973⟩,(R u64 (R (R Z3287 u48 48) u60 60) 64)⟩,⟨⟨(R Z622 u14 14),(R Z5339 u127 127),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u124 Z1438 124),Z7003,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7657,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3531⟩,⟨⟨Z734,(R (R Z5632 u48 48) u112 112),Z734,Z734⟩,⟨(R (R Z1600 u87 87) u91 91),Z7137,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,Z2421,Z3729⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z990 4),Z6409,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z7337,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2818 53)⟩,⟨⟨Z440,(R Z5137 u127 127),Z440,Z440⟩,⟨Z1222,Z6899,Z1222,Z1222⟩,⟨Z2010,Z7522,Z2010,Z2010⟩,Z3359⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5402 u48 48) u112 112) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1500,Z7044,Z1500,Z1500⟩,⟨(R (R Z2265 u48 48) u60 60),Z7707,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3585⟩,⟨⟨Z750,(R (R (R Z5688 u48 48) u112 112) u115 115),Z750,Z750⟩,⟨(R u64 Z1624 64),Z7173,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2582,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5768 u48 48) u112 112),Z811,Z811⟩,⟨Z1680,Z7217,Z1680,Z1680⟩,(R Z2692 u60 60)⟩,⟨⟨Z277,Z4938,Z277,Z277⟩,⟨(R u117 Z1069 117),Z6733,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z7412,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5204 u87 87) u120 120),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1305,Z6934,Z1305,Z1305⟩,⟨(R Z2055 u48 48),Z7578,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3425⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1538 78),Z7091,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2345 u125 125),Z7755,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z903,(R (R Z5821 u48 48) u112 112),Z903,Z903⟩,⟨Z1755,Z7249,Z1755,Z1755⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1115,Z6797,Z1115,Z1115⟩,⟨Z1954,Z7449,Z1954,Z1954⟩,Z3183⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1363 u59 59),Z6978,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2151,Z7627,Z2151,Z2151⟩,Z3488⟩,⟨⟨Z718,(R (R Z5570 u48 48) u112 112),Z718,Z718⟩,⟨Z1563,Z7122,Z1563,Z1563⟩,⟨(R u78 Z2394 78),Z7791,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4444 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R Z5871 u120 120) u127 127),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7280,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z377 68),(R Z5087 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1183,Z6854,Z1183,Z1183⟩,⟨Z1977,Z7486,Z1977,Z1977⟩,Z3321⟩,⟨⟨(R u78 Z628 78),(R (R Z5366 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1450,Z7011,Z1450,Z1450⟩,⟨Z2190,Z7683,Z2190,Z2190⟩,Z3540⟩,⟨⟨Z738,(R (R (R Z5637 u48 48) u112 112) u127 127),Z738,Z738⟩,⟨Z1606,Z7141,Z1606,Z1606⟩,(R (R Z2449 u107 107) u112 112),Z3735⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4904 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1006 68),Z6537,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z7358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5158 u48 48) u107 107) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1233 u87 87) u120 120),Z6904,(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z2014,Z7527,Z2014,Z2014⟩,Z3376⟩,⟨⟨(R u78 Z684 78),(R Z5417 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1509,Z7051,Z1509,Z1509⟩,⟨(R u124 Z2284 124),Z7720,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3591⟩,⟨⟨Z754,(R (R Z5698 u115 115) u120 120),Z754,Z754⟩,⟨Z1634,Z7179,Z1634,Z1634⟩,(R (R Z2607 u113 113) u122 122),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24585 ok24585)
