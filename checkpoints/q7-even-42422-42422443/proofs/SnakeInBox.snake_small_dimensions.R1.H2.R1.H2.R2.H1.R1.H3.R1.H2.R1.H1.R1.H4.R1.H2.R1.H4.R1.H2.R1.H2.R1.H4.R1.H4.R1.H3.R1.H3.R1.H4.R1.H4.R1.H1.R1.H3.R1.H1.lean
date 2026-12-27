import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s34602 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114783959) (lf 7674728322658879438870) (lf 155653)) (node (lf 122608365592727) (lf 1144013270325116980) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325179) (lf 126458467762266) (lf 17114325179) (lf 17114325179)) (node (lf 66526426882133) (lf 124806918537272) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1646761) (lf 3277077) (lf 107758314094624) (lf 1646761)) (node (lf 3288670247) (lf 1144031962157006934) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1022439170599796748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14899937488) (lf 6789068428839538032652) (lf 14899937488) (lf 14899937488))) (node (node (lf 1812127763) (lf 3547567) (lf 8560226103384309628990) (lf 1812127763)) (node (lf 1466419) (lf 10604183582) (lf 1466419) (lf 1466419)) (node (lf 1062963875027648652) (lf 124804636475414) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 108807751488355205487591464) (lf 7010438366023221690382) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14564139161) (lf 3408231) (lf 14564139161) (lf 14564139161)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698586323) (lf 127558583386144) (lf 14698586323) (lf 14698586323)) (node (lf 2089199) (lf 738671705970737172) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1335435) (lf 1007707) (lf 936833390257373210) (lf 1335435)) (node (lf 11476967587) (lf 981896877879017548) (lf 11476967587) (lf 11476967587)) (node (lf 12752224440) (lf 9372026979807314968678) (lf 12752224440) (lf 12752224440)) (node (lf 52233044189211) (lf 1044938474623098940) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 7453250302387237781643) (lf 3326241) (lf 936838887815643172) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1080990363466727526) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 846754801915494414) (lf 15638012103) (lf 15638012103)) (node (lf 59930430971941) (lf 828739301008474124) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182836929063844724740) (lf 3490125) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 9371927868729675431980) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 1044917583902171158) (lf 114912858267791) (lf 114912858267791)) (node (lf 909411) (lf 78068547059726) (lf 909411) (lf 909411))) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511025036863824265240) (lf 8486529206778466173004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974708232082422267924) (lf 90166598008868) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 8560117993903508357140) (lf 958563) (lf 958563)))) (node (node (node (lf 188423) (lf 8523817073) (lf 90163174998048) (lf 188423)) (node (lf 99517145063587) (lf 1035941172919189582) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042021443) (lf 138001460781118) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909938767) (lf 1044942872669610052) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9961376916589078724614) (lf 3375405) (lf 828753594659766310) (lf 9961376916589078724614)) (node (lf 33538393350157) (lf 139647037456504) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 81370504495124) (lf 13758980291) (lf 13758980291)) (node (lf 9003074083391570215076) (lf 936825693676109836) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 47832447049751) (lf 3408215) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 8043744285419708792884) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523156041) (lf 891797395259047962) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859755) (lf 936826793187737614) (lf 1859755) (lf 1859755))) (node (node (lf 12617678988) (lf 3219847) (lf 12617678988) (lf 12617678988)) (node (lf 94905178124558541550600218) (lf 1026933972792016974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775721031) (lf 1022435873809694758) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7674539171474529533974) (lf 2023635) (lf 2023635)))) (node (node (node (lf 598057) (lf 3326217) (lf 127550328537120) (lf 598057)) (node (lf 10847144904496058220550) (lf 14228185172) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172895966150788) (lf 1022407284762116108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 127550328954972) (lf 17114587351) (lf 17114587351))) (node (node (lf 5435957263) (lf 3473719) (lf 1044943972181000240) (lf 5435957263)) (node (lf 1062952877763625100) (lf 9371873817837565493278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947140) (lf 1022431474555158548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8781695141208057757862) (lf 972854491500707852) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1253401) (lf 3539291) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 124807186710560) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906480301) (lf 675621311187435540) (lf 15906480301) (lf 15906480301))) (node (node (lf 52228882915343) (lf 1035914784774340638) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 1035944470581657684) (lf 12685107373) (lf 12685107373)) (node (lf 119311441649815) (lf 124809065988144) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 7010501420816051503126) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286731) (lf 16577650871) (lf 8560172038198548529174) (lf 286731)) (node (lf 999903581552459926) (lf 12214902838) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564831) (lf 1144034160576233562) (lf 1564831) (lf 1564831)) (node (lf 12691760790363645214744) (lf 1044936275599843384) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1812045835) (lf 3211543) (lf 108857825738784) (lf 1812045835)) (node (lf 3825541157) (lf 1080983766396960858) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1022398488803180558) (lf 5436416071) (lf 5436416071)) (node (lf 14899937488) (lf 675616913140924428) (lf 14899937488) (lf 14899937488))) (node (node (lf 10403094675) (lf 3195205) (lf 8560226106682844512324) (lf 10403094675)) (node (lf 3959840803) (lf 100067101294636) (lf 3959840803) (lf 3959840803)) (node (lf 44535523106831) (lf 1022420479572934678) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789404873) (lf 675618015605342222) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 50031738707987) (lf 3178857) (lf 50031738707987) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134467) (lf 124805575999524) (lf 14430134467) (lf 14430134467)) (node (lf 7584161873) (lf 738671708923527188) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1597603) (lf 2056379) (lf 855768595756875802) (lf 1597603)) (node (lf 8338730055520019054755) (lf 13691297868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1556664) (lf 16107110512) (lf 1556664) (lf 1556664)) (node (lf 122610245066907) (lf 972881979761164350) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 7305739405685070168100) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 15436144742) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 891790798189281294) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 936825693675978764) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182981059645284720644) (lf 3490127) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 9371981911925203976236) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439695047) (lf 738675007928172570) (lf 122609439695047) (lf 122609439695047)) (node (lf 811051) (lf 891790796242812942) (lf 811051) (lf 811051))) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 1035940072535146572) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 117112149942421) (lf 91266109276198) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 7969885233938512265236) (lf 974931) (lf 974931)))) (node (node (node (lf 1237127) (lf 3227907) (lf 891802890870751264) (lf 1237127)) (node (lf 125906229436579) (lf 13825515598) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 138004279394403) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 52232909873183) (lf 1022435875957178438) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 9731956875) (lf 3211569) (lf 882796792604295206) (lf 9731956875)) (node (lf 103915460059301) (lf 17046757502) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 747678908648046612) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 6936804511016068513804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84023517546408279848181766) (lf 3539287) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 8486529193584326639668) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716465226540220488) (lf 84669039869978) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1941613) (lf 8191183109130111352846) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121435) (lf 3408255) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 65427317907527) (lf 101161713991728) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056371) (lf 8559982887014198624278) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1253511) (lf 3260685) (lf 972878680487821344) (lf 1253511)) (node (lf 11342766243) (lf 981902375571374166) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 828739303894351884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114587295) (lf 5534662810227242549260) (lf 17114587295) (lf 17114587295))) (node (node (lf 3288604689) (lf 3227961) (lf 127550328897584) (lf 3288604689)) (node (lf 16040583311) (lf 8043744273325080887326) (lf 16040583311) (lf 16040583311)) (node (lf 114912724082885) (lf 999880487781253140) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 5682263785514463297550) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5972893719) (lf 3342685) (lf 5972893719) (lf 5972893719)) (node (lf 65424633159703) (lf 126456051843126) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 124807857881120) (lf 16174948553) (lf 16174948553)) (node (lf 7584211023) (lf 8559964871516177481748) (lf 7584211023) (lf 7584211023))) (node (node (lf 52231030431767) (lf 10604290078) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685058221) (lf 14228062292) (lf 12685058221) (lf 12685058221)) (node (lf 118211661586583) (lf 122052435230768) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 82469546491926) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 8121131097) (lf 8560226081394077073430) (lf 1204357)) (node (lf 1297054836638023696) (lf 12483338298) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309471) (lf 9371981942711529554020) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564384981) (lf 882808887701962812) (lf 14564384981) (lf 14564384981))) (node (node (lf 10403029131) (lf 3326231) (lf 999917870841004064) (lf 10403029131)) (node (lf 7046897705) (lf 1144034161046044762) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 78071969611790) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 7674521151578461880332) (lf 843875) (lf 843875))) (node (node (lf 12013723795) (lf 3162439) (lf 936857580318883910) (lf 12013723795)) (node (lf 12148170915) (lf 9371783753541599313964) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 891795196235792406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461640) (lf 693632411162066958) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671579275) (lf 3309929) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651826838) (lf 139650460008506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8043744303020015894674) (lf 1022420480512458788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 828743699055116308) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 303109) (lf 140204310388959) (lf 1044919782925008922) (lf 303109)) (node (lf 55528894275619) (lf 1144026463994478599) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 137998239555598) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1126021967331803290) (lf 1022425980218163268) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 13758472331) (lf 3309861) (lf 7674728330355460833316) (lf 13758472331)) (node (lf 1532075) (lf 16107044871) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 1022435872199081998) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644005) (lf 1044912086343483404) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12147957909) (lf 3260753) (lf 12147957909) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 1144008871808794668) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131406606491791) (lf 124804904910874) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941731) (lf 1044913185855111182) (lf 1941731) (lf 1941731))) (node (node (lf 12684845205) (lf 3252619) (lf 12684845205) (lf 12684845205)) (node (lf 12416639129) (lf 1144026463994839116) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1022420480646676518) (lf 134704470204565) (lf 134704470204565)) (node (lf 679987) (lf 999880487445692436) (lf 679987) (lf 679987)))) (node (node (node (lf 139269) (lf 3416479) (lf 1044925280483049504) (lf 139269)) (node (lf 6641602578041397330052) (lf 963886877416013908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1022398488668962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364418591) (lf 1044959921408114758) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113810124955787) (lf 3375413) (lf 936849882931986480) (lf 113810124955787)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 1022418280415428628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726957799) (lf 828739303424589836) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 118208171532435) (lf 3277145) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 124805575901216) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315693645) (lf 8191237152325639897102) (lf 7315693645) (lf 7315693645))) (node (node (lf 52229017165847) (lf 3539327) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038389123694614) (lf 104460248924208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056518695862450) (lf 855766396733489174) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1253509) (lf 3211535) (lf 936853181466918944) (lf 1253509)) (node (lf 127005875314855) (lf 1035945571099918422) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 882782499422896140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612367) (lf 7010402336126691033100) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14026940559) (lf 3359035) (lf 7969876246530466807864) (lf 14026940559)) (node (lf 130854635782286) (lf 9371927861033094037534) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724033677) (lf 1022401787874983958) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227529) (lf 7305577264003856629774) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825475609) (lf 3514795) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 112162668904506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 124809065988128) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 81367081943060) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421577519247) (lf 1144001175831429150) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 135804116066455) (lf 846777891659677752) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 7969822184643240591382) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204359) (lf 8120901689) (lf 84665616826394) (lf 1204359)) (node (lf 158331889188880) (lf 927853682350473292) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819292319) (lf 1144039658134372452) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 936852083230507068) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476787339) (lf 3211553) (lf 6789149506826970382372) (lf 11476787339)) (node (lf 12416524453) (lf 15301910628) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 747675610113163278) (lf 7047159881) (lf 7047159881)) (node (lf 1892579) (lf 7674539165976971395084) (lf 1892579) (lf 1892579))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 122609573945547) (lf 1022435872735952918) (lf 122609573945547) (lf 122609573945547)) (node (lf 1080992019110232232) (lf 7674539167076483022862) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14698111123) (lf 3441003) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813337) (lf 954875279242330188) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 891802892817186852) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 1044916484390125588) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1351813) (lf 1148555360443678910) (lf 8560145018799807512602) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 963883579015348302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 137999715950628) (lf 13624729795) (lf 13624729795)) (node (lf 1567303803656110156) (lf 107758784053316) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 7527046280383705464964) (lf 3227943) (lf 891802892347424804) (lf 7527046280383705464964)) (node (lf 1417261) (lf 983045) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 675621314609987604) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 738667310877016076) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092566125297806) (lf 1022420479841370138) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958115) (lf 8560027918612425900046) (lf 1958115) (lf 1958115))) (node (node (lf 10335977612) (lf 3449251) (lf 10335977612) (lf 10335977612)) (node (lf 1531963) (lf 117661569302606) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 891803992328814630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007267) (lf 6789095455934860443670) (lf 2007267) (lf 2007267)))) (node (node (node (lf 335889) (lf 3211529) (lf 107756703318048) (lf 335889)) (node (lf 8412526040113757855876) (lf 1035944471588290644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 1022401787203895308) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 124809066020952) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3522869) (lf 936856480001851440) (lf 1187857)) (node (lf 1062952877763674276) (lf 112160789856286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 882786897469407252) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805324288167) (lf 882782498953134092) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7895918115861830975622) (lf 3391835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948559) (lf 15234105376) (lf 16174948559) (lf 16174948559)) (node (lf 16175177933) (lf 999877188910809102) (lf 16175177933) (lf 16175177933))) (node (node (lf 17044242358287) (lf 927828393717252126) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 8855464092651374805076) (lf 1548349) (lf 1548349)) (node (lf 122610110881991) (lf 108858295500848) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 972859988789952534) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1384593) (lf 3490067) (lf 1044939574134423584) (lf 1384593)) (node (lf 15503646887) (lf 117656670634070) (lf 15503646887) (lf 15503646887)) (node (lf 127008023109831) (lf 972854491970469900) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699579551) (lf 639588119074684940) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1543675923) (lf 3506491) (lf 8560289150480558047288) (lf 1543675923)) (node (lf 1369121227708629008) (lf 9371972897029367824414) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 936861435992506508) (lf 1022407285433204758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642281) (lf 6051207674188580175886) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12416393367) (lf 3457381) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 8412670162993851039802) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151123) (lf 122052435230752) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 936830091722489876) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606218076303) (lf 11543085063) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216672799) (lf 14362280022) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076770979996205891734) (lf 1022425979412856888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7305766419586253045782) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 7969876227838769135638) (lf 90119)) (node (lf 122608365592719) (lf 837769595174993974) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564855) (lf 9371981937213971415130) (lf 1564855) (lf 1564855)) (node (lf 66526426882121) (lf 138001058070584) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 7379454317793767374980) (lf 3293461) (lf 999906875724562464) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 1026940570734198874) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 1044912086344032268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14899937488) (lf 7969660049559096819724) (lf 14899937488) (lf 14899937488))) (node (node (lf 5570224147) (lf 3359043) (lf 7674737355146901635140) (lf 5570224147)) (node (lf 3691421747) (lf 1144001175227400222) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 828744801452490774) (lf 1695823) (lf 1695823)) (node (lf 132506789404901) (lf 7231799294908138962958) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 972878684850667668) (lf 3424615) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 747687704741068836) (lf 14295916739) (lf 14295916739)) (node (lf 1958095) (lf 6789140490831622602772) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1597579) (lf 1007675) (lf 84668569616410) (lf 1597579)) (node (lf 12013838499) (lf 1026932874287022156) (lf 12013838499) (lf 12013838499)) (node (lf 12752224440) (lf 15436021862) (lf 12752224440) (lf 12752224440)) (node (lf 104576584825608357357961290) (lf 1044959920737026108) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1155085) (lf 3359011) (lf 90166127886372) (lf 1155085)) (node (lf 3959791659) (lf 126452897874022) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1022420479036063758) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 855760899175350284) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981044251920580612) (lf 3408207) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 8855464070661142249516) (lf 29140480991253) (lf 29140480991253)) (node (lf 131406606508239) (lf 1044959918186889238) (lf 131406606508239) (lf 131406606508239)) (node (lf 909387) (lf 828740400520101902) (lf 909387) (lf 909387))) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289750364200) (lf 8855464088253328293964) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 102762974726246480931749908) (lf 1022439172210409508) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 8560145015501272629268) (lf 958547) (lf 958547)))) (node (node (node (lf 319495) (lf 25770836080) (lf 828752495148040224) (lf 319495)) (node (lf 125905424130211) (lf 1080977169192976462) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734412161093) (lf 138001863434308) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451415) (lf 1044959921273897028) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370651179753903570950) (lf 3440941) (lf 1044926379994775590) (lf 81605370651179753903570950)) (node (lf 33538124849165) (lf 17046683653) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 124804502126612) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 76971988353036) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3424599) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434573) (lf 1022425977399590938) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056363) (lf 78071499980814) (lf 2056363) (lf 2056363))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 125358150811726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65427317923927) (lf 124805710577702) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023603) (lf 7969687076654419230742) (lf 2023603) (lf 2023603)))) (node (node (node (lf 79791760605869320014184452) (lf 3178765) (lf 882806686598234144) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 1144030862511161428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167501956) (lf 747674510601535500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14967038111) (lf 127558583386204) (lf 14967038111) (lf 14967038111))) (node (node (lf 2214731789) (lf 3506487) (lf 114355383959600) (lf 2214731789)) (node (lf 12819193999) (lf 7896161313535881281566) (lf 12819193999) (lf 12819193999)) (node (lf 100344827885064449117683724) (lf 972858890016981012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870067985174806694) (lf 8560262104693537964044) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1677910037) (lf 3178845) (lf 1677910037) (lf 1677910037)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 107758783856672) (lf 16174948557) (lf 16174948557)) (node (lf 1080994217999302828) (lf 6789077440436839301140) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 52231030431771) (lf 1080950781048127518) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548475) (lf 126458065109076) (lf 1548475) (lf 1548475)) (node (lf 135804250415255) (lf 6644531248) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 7305658333195195957270) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 1144050110474928310) (lf 7674737329858134196246) (lf 286739)) (node (lf 999903581552459918) (lf 12214919222) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2089151) (lf 139652607492186) (lf 2089151) (lf 2089151)) (node (lf 12691900403601495457816) (lf 1044959920468590648) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 2885787659) (lf 3227927) (lf 1044943972181000224) (lf 2885787659)) (node (lf 7046766629) (lf 119855828107354) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 675618016075104270) (lf 5973286983) (lf 5973286983)) (node (lf 1769680) (lf 7010438364923710062604) (lf 1769680) (lf 1769680))) (node (node (lf 12013707411) (lf 3260741) (lf 972885277826285636) (lf 12013707411)) (node (lf 3959840787) (lf 9371765739143089799212) (lf 3959840787) (lf 3959840787)) (node (lf 61029271347279) (lf 855766399216762902) (lf 61029271347279) (lf 61029271347279)) (node (lf 132506789404841) (lf 8191029986742780477454) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 50031738707979) (lf 3211625) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651925158) (lf 9372026955618059157562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 828752498033885220) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 8560027921910960783380) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 936833390257504282) (lf 7158066364012550996100)) (node (lf 1351717) (lf 13691314252) (lf 1351717) (lf 1351717)) (node (lf 1540280) (lf 139654083887216) (lf 1540280) (lf 1540280)) (node (lf 122610245001371) (lf 1022435875420307518) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 7674674287159932289060) (lf 9887797121270128132100)) (node (lf 12550774955) (lf 1144040758115811430) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1022425976594284558) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132933) (lf 972854491231813644) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10268876947) (lf 3178833) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 131952938975276) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439694991) (lf 747682207182929946) (lf 122609439694991) (lf 122609439694991)) (node (lf 614443) (lf 936826793187606542) (lf 614443) (lf 614443))) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 126457528238156) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 124805710217254) (lf 134704738771141) (lf 134704738771141)) (node (lf 974899) (lf 8560181044298291658772) (lf 974899) (lf 974899)))) (node (node (node (lf 1368199) (lf 3260675) (lf 936838887815544864) (lf 1368199)) (node (lf 99517413531813) (lf 13825531982) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 639588119544446988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364451359) (lf 124807858061382) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 10671497359) (lf 3244337) (lf 855785088431358000) (lf 10671497359)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 81370504626196) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 7231952416195958210572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 100615985504407) (lf 3178841) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025301) (lf 125356405981236) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 1044919782925426714) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584194661) (lf 855762000700489742) (lf 7584194661) (lf 7584194661))) (node (node (lf 52229017165851) (lf 3441023) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399583387) (lf 13825409102) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641372183) (lf 124806918242352) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 738672804677025814) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1384583) (lf 3293453) (lf 101161244229664) (lf 1384583)) (node (lf 100616656707747) (lf 1026938371710943318) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217785703672605851654) (lf 1022418279878557708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610245099727) (lf 5682236762817187397644) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5436088337) (lf 3277113) (lf 1044957166320730160) (lf 5436088337)) (node (lf 104465014505614) (lf 117658348077086) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912724082829) (lf 1044916484390543380) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498697) (lf 666610812324053006) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214797333) (lf 3162463) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 131953610063926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948497) (lf 114355853721632) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 693635708623208468) (lf 8523735143) (lf 8523735143))) (node (node (lf 52231030431759) (lf 10603446279) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548469) (lf 139652204838996) (lf 1548469) (lf 1548469)) (node (lf 135804653068487) (lf 124809468690480) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 999881586956959766) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1335429) (lf 66528305946681) (lf 972859989058846742) (lf 1335429)) (node (lf 158331889238040) (lf 12483354682) (lf 158331889238040) (lf 158331889238040)) (node (lf 140200551866551) (lf 131956697071716) (lf 140200551866551) (lf 140200551866551)) (node (lf 119311441764505) (lf 1022424880169648188) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476770955) (lf 3162395) (lf 122052099670048) (lf 11476770955)) (node (lf 11342766245) (lf 1144034161180262490) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 124804099473422) (lf 7047028805) (lf 7047028805)) (node (lf 811075) (lf 675616916093714444) (lf 811075) (lf 811075))) (node (node (lf 14161207443) (lf 3211591) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 1022425977131155478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461608) (lf 7010456380421731205134) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12550660251) (lf 3342697) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 113263388508236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 855774095798157348) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 882786895388868628) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 565253) (lf 140204310257855) (lf 7010591495007622332442) (lf 565253)) (node (lf 55528357437477) (lf 1144026464598868044) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 137998642208788) (lf 13356277955) (lf 13356277955)) (node (lf 1126020317460381850) (lf 1022431477776384068) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11611021453) (lf 3326245) (lf 7969876235535350530084) (lf 11611021453)) (node (lf 1400971) (lf 16107233392) (lf 1400971) (lf 1400971)) (node (lf 5167996995) (lf 78071970103310) (lf 5167996995) (lf 5167996995)) (node (lf 128108474179749) (lf 6789140486433576091660) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295441557) (lf 3293521) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025196665124454420) (lf 139649520484396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297862) (lf 828747000475746330) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 738668407435853838) (lf 2056429) (lf 2056429))) (node (node (lf 12684845197) (lf 3375481) (lf 12684845197) (lf 12684845197)) (node (lf 12416622761) (lf 139651667968076) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070630109380) (lf 855775195309785126) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 111830139851395718072385586) (lf 8560289130689348747284) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 335877) (lf 3514795) (lf 1044926379994693664) (lf 335877)) (node (lf 8412490009117514285188) (lf 963886877550231636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182403) (lf 675616916563476492) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364353055) (lf 114355853819984) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 13892706443) (lf 3424565) (lf 101161244229680) (lf 13892706443)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 846758100450377748) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 8560117989505461846028) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118209782145171) (lf 3293529) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 9372026952319524274228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 91266109194272) (lf 14027448525) (lf 14027448525)) (node (lf 7315693613) (lf 8560181040999756775438) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636831121423) (lf 3178881) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 9371909876321398472788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610110882003) (lf 124807320944688) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 882787994900365334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1384581) (lf 3244303) (lf 972881979022753824) (lf 1384581)) (node (lf 12282290339) (lf 1080981567239487574) (lf 12282290339) (lf 12282290339)) (node (lf 118211393151171) (lf 1022424876948422668) (lf 118211393151171) (lf 118211393151171)) (node (lf 122610245034143) (lf 7231763265011608305676) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14026940557) (lf 3391803) (lf 882806688208945208) (lf 14026940557)) (node (lf 130854635749518) (lf 8486529181489698734110) (lf 130854635749518) (lf 130854635749518)) (node (lf 130306155323533) (lf 82470016122902) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227497) (lf 8191020979543525720078) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5972959257) (lf 3375461) (lf 5972959257) (lf 5972959257)) (node (lf 101717107957927) (lf 9371864826031473524794) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 6644531232) (lf 6107603027) (lf 6107603027)) (node (lf 17114734831) (lf 828743699054985236) (lf 17114734831) (lf 17114734831))) (node (node (lf 105014032031895) (lf 963864887183458348) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 9371972927815693402198) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076798002144061571270) (lf 1022420481854636088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8191183113528157863958) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1335431) (lf 66527500640313) (lf 855768595756744730) (lf 1335431)) (node (lf 2617548835) (lf 927853682484691020) (lf 2617548835) (lf 2617548835)) (node (lf 17114325175) (lf 139653278580836) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 972880880249536572) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624270987) (lf 3244321) (lf 828752495148138532) (lf 13624270987)) (node (lf 15637749925) (lf 15301927012) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 78071969742862) (lf 13490512069) (lf 13490512069)) (node (lf 1859779) (lf 693631314603229196) (lf 1859779) (lf 1859779))) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 117659287601196) (lf 12550824099) (lf 12550824099)) (node (lf 114912858300559) (lf 82470016614422) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080992018976014504) (lf 693632414114856974) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12550627467) (lf 3457387) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 116561923440716) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995510293) (lf 1022425978070679588) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990160) (lf 7231952420594004721684) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1613957) (lf 1148555360443547838) (lf 891797394789285914) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 981897977390645326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 137999850168358) (lf 14161600707) (lf 14161600707)) (node (lf 191321265094732) (lf 124807723843652) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 1171471) (lf 3260711) (lf 936838888621211684) (lf 1171471)) (node (lf 24741897609229) (lf 1089656) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521091) (lf 1022399588717477908) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229092) (lf 8191093036038052151308) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995749) (lf 112162266251316) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125265038) (lf 855768598240018458) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958091) (lf 8560036925811680657422) (lf 1958091) (lf 1958091))) (node (node (lf 12617728148) (lf 3473785) (lf 12617728148) (lf 12617728148)) (node (lf 34638710399003) (lf 9371909873022863589454) (lf 34638710399003) (lf 34638710399003)) (node (lf 1098995421161226388) (lf 1022425978204897318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598033) (lf 3227913) (lf 114354578391072) (lf 598033)) (node (lf 1368103) (lf 116557159006292) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 76972457984012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 1044953867785887832) (lf 17114587355) (lf 17114587355))) (node (node (lf 1140973581) (lf 3359031) (lf 107758314094640) (lf 1140973581)) (node (lf 1062944631225090188) (lf 7896134291938117009438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140365) (lf 1022424877485293588) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608413863) (lf 8191237151226128269324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 101161713991712) (lf 14027448465) (lf 14027448465)) (node (lf 16175177901) (lf 8560289127390813863950) (lf 16175177901) (lf 16175177901))) (node (node (lf 34636696870935) (lf 954849991347306526) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 1026937271326900308) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804653084887) (lf 124807857881136) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 82469546360854) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1646737) (lf 3178773) (lf 891820483057057824) (lf 1646737)) (node (lf 8486322021408760414342) (lf 14362386518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 1022435872064864268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140202699514015) (lf 8190993956846249820172) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1812111379) (lf 3522875) (lf 882808887232200764) (lf 1812111379)) (node (lf 1369155862660481040) (lf 1035914783767707678) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8707800064226900869260) (lf 747680008159674390) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205487820840) (lf 6124994650483552600078) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14563877015) (lf 3506533) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 124809468690464) (lf 6107586627) (lf 6107586627)) (node (lf 16040911055) (lf 81370034733076) (lf 16040911055) (lf 16040911055))) (node (node (lf 122608365592731) (lf 11543830572) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325111) (lf 139652339056726) (lf 12819325111) (lf 12819325111)) (node (lf 9076798002144061472918) (lf 972878681226281016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 855766398747000854) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 155655) (lf 16577781975) (lf 882787996511272982) (lf 155655)) (node (lf 855771350710796430) (lf 954863185486839862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 131956025983066) (lf 12819292319) (lf 12819292319)) (node (lf 66526426882073) (lf 999900278990553144) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1138699) (lf 3326229) (lf 1044942872669356064) (lf 1138699)) (node (lf 7046766631) (lf 1035947769988956250) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1044959917515800588) (lf 1646665) (lf 1646665)) (node (lf 1818840) (lf 8191020978444014092300) (lf 1818840) (lf 1818840))) (node (node (lf 82814444134824463330082835) (lf 3490115) (lf 891820484533469252) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 139648580960286) (lf 3959857203) (lf 3959857203)) (node (lf 44535523139599) (lf 1022418280549646358) (lf 44535523139599) (lf 44535523139599)) (node (lf 128108608659657) (lf 7305586271203111387150) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 9371972912422530613306) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 1022408385884373028) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335443) (lf 2089211) (lf 999883785980084250) (lf 1335443)) (node (lf 11476983971) (lf 1035940073541779532) (lf 11476983971) (lf 11476983971)) (node (lf 12752224440) (lf 1144040757646000230) (lf 12752224440) (lf 12752224440)) (node (lf 104576584816600607743361050) (lf 882809987213590590) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9887652990688889487364) (lf 3424547) (lf 1044925280483147812) (lf 9887652990688889487364)) (node (lf 3959775243) (lf 15435874309) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 882783598934523918) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 882782497342226444) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980840614172431630340) (lf 3440975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 125355869110316) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609573945487) (lf 84669039378458) (lf 122609573945487) (lf 122609573945487)) (node (lf 909355) (lf 855761998686978062) (lf 909355) (lf 909355))) (node (node (lf 102815008776331) (lf 3359091) (lf 102815008776331) (lf 102815008776331)) (node (lf 94300641405253634983526424) (lf 1026932873280389196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311307530437) (lf 1044925280483565604) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 882786896999645204) (lf 1007735) (lf 1007735)))) (node (node (node (lf 581639) (lf 3162371) (lf 855774093314916384) (lf 581639)) (node (lf 99517413499043) (lf 1080977169327194190) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 124807724097604) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938719) (lf 1022431477910601798) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9961593089371192508422) (lf 3457325) (lf 7674674288259443916838) (lf 9961593089371192508422)) (node (lf 90673421238059478307651620) (lf 17046741118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 738671709393289236) (lf 13758980235) (lf 13758980235)) (node (lf 65427989127239) (lf 999876089398820876) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 9371909858729212428340) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523155985) (lf 1022431474957811738) (lf 44535523155985) (lf 44535523155985)) (node (lf 1663147) (lf 999877188910448654) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454295) (lf 3359103) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 9371972923417646891086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775720983) (lf 1044926379995193382) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 693636812161368086) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1106053) (lf 3195149) (lf 891813885987192864) (lf 1106053)) (node (lf 10847144912192706764806) (lf 1144030862645379156) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 76972458115084) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1044957166320771166) (lf 17114587343) (lf 17114587343))) (node (node (lf 3288473613) (lf 3522871) (lf 118753430536240) (lf 3288473613)) (node (lf 12819161231) (lf 8043735266125826129950) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947084) (lf 1022435872601735188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 999876089399181324) (lf 1908841) (lf 1908841))) (node (node (lf 2214797335) (lf 3195229) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432081) (lf 124807723647008) (lf 14027432081) (lf 14027432081)) (node (lf 7584211047) (lf 7969669061156398088212) (lf 7584211047) (lf 7584211047))) (node (node (lf 34636696838159) (lf 86870479274014) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107381) (lf 1080980466855444564) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631495) (lf 15234465840) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 828744798566744086) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528440295513) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 999903581552427150) (lf 954865384510095418) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325151) (lf 8855473108646722584676) (lf 17114325151) (lf 17114325151)) (node (lf 12691900403601495359512) (lf 855787289937690684) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 1812062219) (lf 3277079) (lf 114355383959584) (lf 1812062219)) (node (lf 3825606697) (lf 14630821978) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1022399588314824718) (lf 7047028807) (lf 7047028807)) (node (lf 1859683) (lf 7231799293808627335180) (lf 1859683) (lf 1859683))) (node (node (lf 14161191059) (lf 3293509) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 12282405043) (lf 7822257251347178405932) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 882787996981035030) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789388489) (lf 8559964868217642598414) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10404368998033136959498) (lf 3228009) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925142) (lf 12483231802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 1022418281489170468) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 747678905225494548) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 106501) (lf 8523604031) (lf 84668569747482) (lf 106501)) (node (lf 29140078338083) (lf 1144026463994478597) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 17046683768) (lf 4765294659) (lf 4765294659)) (node (lf 1126021967331868874) (lf 1044959920871243838) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 9887797121270329483268) (lf 3227941) (lf 828752497564123172) (lf 9887797121270329483268)) (node (lf 11611234443) (lf 16107044869) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1022431474152505358) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132901) (lf 76971988221964) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12147925139) (lf 3211601) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 9372026947921477763116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131406606491847) (lf 1022408385213284378) (lf 131406606491847) (lf 131406606491847)) (node (lf 109412288176133264657432618) (lf 78071499849742) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 8043618172539877081226) (lf 3506547) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107974313) (lf 131955086458956) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311307415701) (lf 828753597545512998) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 936830092528189460) (lf 811091) (lf 811091)))) (node (node (node (lf 1630343) (lf 3293443) (lf 972867685371379744) (lf 1630343)) (node (lf 125905692598437) (lf 1144027563976278094) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 1022395190134030348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364418639) (lf 1022439174492110918) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113810124972175) (lf 3260721) (lf 882806686598234160) (lf 113810124972175)) (node (lf 103915460059277) (lf 9371720695450234617886) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 124804502257684) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 7674674273965792755724) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118208171548823) (lf 3211609) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540220432) (lf 1044959918455324698) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584194637) (lf 8191210130727875624974) (lf 7584194637) (lf 7584194637))) (node (node (lf 18144022421519) (lf 3473791) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 139651802185806) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151174) (lf 103360737280048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 82466593570838) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1646727) (lf 3326221) (lf 999900278654697504) (lf 1646727)) (node (lf 12282306727) (lf 1026938371845161046) (lf 12282306727) (lf 12282306727)) (node (lf 98531217821732469624815622) (lf 846753702403866636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202699612375) (lf 639588115048153100) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5436219409) (lf 3309881) (lf 846777891189915704) (lf 5436219409)) (node (lf 130854635782310) (lf 9371909846634584522782) (lf 130854635782310) (lf 130854635782310)) (node (lf 112713566560397) (lf 1044959918052671508) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 6051198666989325418510) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410069) (lf 3244383) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 12214796342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855378520966094717072) (lf 124808529051680) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449927759) (lf 7305604288900155785236) (lf 7449927759) (lf 7449927759))) (node (node (lf 86441664369572614550798358) (lf 10604306462) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548461) (lf 119861129461846) (lf 1548461) (lf 1548461)) (node (lf 122609976533143) (lf 127550328954928) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 1044917583901753366) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1597573) (lf 8121032793) (lf 999881586957320214) (lf 1597573)) (node (lf 158331889238032) (lf 1144016568860000314) (lf 158331889238032) (lf 158331889238032)) (node (lf 12819325087) (lf 9372026978707803340900) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 891816086956720188) (lf 14564384969) (lf 14564384969))) (node (node (lf 13624254603) (lf 3408159) (lf 127550328897568) (lf 13624254603)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 738668410858405902) (lf 5973352521) (lf 5973352521)) (node (lf 811043) (lf 8191029985643268849676) (lf 811043) (lf 811043))) (node (node (lf 12013756563) (lf 3227975) (lf 1044943972181180486) (lf 12013756563)) (node (lf 12550856883) (lf 9371864818334892130348) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644899552838074382) (lf 1022431474689376278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 7231817309306648477710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14698143899) (lf 3359083) (lf 14698143899) (lf 14698143899)) (node (lf 1515577) (lf 8412670172889455689804) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 882795693562429476) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587536) (lf 936830091722620948) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1155205) (lf 140203773386943) (lf 8191183115727181119514) (lf 1155205)) (node (lf 55528894308389) (lf 954876379626373198) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 137999044861978) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956382669815962) (lf 972885278296047684) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13758505101) (lf 3162407) (lf 882795693092667428) (lf 13758505101)) (node (lf 12550758563) (lf 1144046255673950320) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 1044913185855660046) (lf 6107537483) (lf 6107537483)) (node (lf 130307497435301) (lf 7231862344203410636812) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295670933) (lf 3342673) (lf 14295670933) (lf 14295670933)) (node (lf 103916265447603) (lf 100067638165556) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191291231262545068174) (lf 1022418280818081818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941707) (lf 6789140487533087719438) (lf 1941707) (lf 1941707))) (node (node (lf 12684796045) (lf 3408249) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 116562057658446) (lf 12416622745) (lf 12416622745)) (node (lf 972894631594852500) (lf 882796793074057254) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023669) (lf 693636808134836246) (lf 2023669) (lf 2023669)))) (node (node (node (lf 598021) (lf 3383707) (lf 101158828245024) (lf 598021)) (node (lf 8412526037914533249156) (lf 981901275925528660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1022399588180606988) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913288357382309134366) (lf 1044959922079203408) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 13892837519) (lf 3473717) (lf 1044936275599491120) (lf 13892837519)) (node (lf 130304812884109) (lf 102265185058846) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688525) (lf 1022420479438716948) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407277777063) (lf 7305793435686459179020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 118209782210711) (lf 3342681) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 12080578612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595533) (lf 124805710135328) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315497005) (lf 936826793993306126) (lf 7315497005) (lf 7315497005))) (node (node (lf 52229017165839) (lf 3342721) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 119860995244116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441748167) (lf 107758783856688) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 891795194289324054) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1646725) (lf 3293455) (lf 104459779162144) (lf 1646725)) (node (lf 15503515811) (lf 1080981567373705302) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 891789698677653516) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699579599) (lf 7305550241306580729868) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 114358941237388) (lf 3440955) (lf 936849883737489464) (lf 114358941237388)) (node (lf 1071961176328683662) (lf 1026907584512950302) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130305886822541) (lf 124804636344342) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 5682272792713718054926) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5973155865) (lf 3391845) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 8412643141396086767674) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107619411) (lf 15234465824) (lf 6107619411) (lf 6107619411)) (node (lf 16175194319) (lf 882786895388737556) (lf 16175194319) (lf 16175194319))) (node (node (lf 122606218076311) (lf 11543085061) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (node (lf 8191327264458147414166) (lf 882806688678707256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8560117995003019984918) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1597575) (lf 113643491687329514818043960) (lf 882790193923620890) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 963882479369502796) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325151) (lf 1080990362460094566) (lf 17114325151) (lf 17114325151)) (node (lf 977398781112287384) (lf 103360737542204) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476885643) (lf 3277089) (lf 882795691481890852) (lf 11476885643)) (node (lf 15637881001) (lf 1144039658604183652) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 124804099604494) (lf 14027399367) (lf 14027399367)) (node (lf 1859747) (lf 738667307118886924) (lf 1859747) (lf 1859747))) (node (node (lf 46732801122323) (lf 3375437) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 9371909854331165917228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609573945543) (lf 124804636835862) (lf 122609573945543) (lf 122609573945543)) (node (lf 893027) (lf 8191048001141289992206) (lf 893027) (lf 893027))) (node (node (lf 14698111115) (lf 3506539) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 117661435084876) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 972867686110003236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124957392) (lf 7969822183543728963604) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 1105927) (lf 1148555359906676926) (lf 8560226083593100328986) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 981897977524863054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 16845135920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 191321265045580) (lf 999906876060319812) (lf 191321265045580) (lf 191321265045580))) (node (node (lf 43432789811215) (lf 3309863) (lf 972867685640241188) (lf 43432789811215)) (node (lf 33538393350181) (lf 983047) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 693635713119502356) (lf 6107521035) (lf 6107521035)) (node (lf 8707908163813707907236) (lf 7674593209172499939340) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 47830836371475) (lf 3490133) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996995733) (lf 113261777895476) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092016033906830) (lf 882790196004290586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958059) (lf 828740400520232974) (lf 1958059) (lf 1958059))) (node (node (lf 12617728140) (lf 3506553) (lf 12617728140) (lf 12617728140)) (node (lf 94905178124558541550665770) (lf 119860592590926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1098997070629994644) (lf 1022431475763118118) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007219) (lf 7231817313704694988822) (lf 2007219) (lf 2007219)))) (node (node (node (lf 335897) (lf 3260681) (lf 6174408736) (lf 335897)) (node (lf 56628540153895) (lf 116557293224020) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 124803965255692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 1044959922616074328) (lf 14967070879) (lf 14967070879))) (node (node (lf 2214731791) (lf 3408183) (lf 1044942872669356080) (lf 2214731791)) (node (lf 1062952877763674252) (lf 8043708244528061857822) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132458639373) (lf 891794096724164628) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394310) (lf 891789698207891468) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7896026205551489900678) (lf 3473755) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638441930791) (lf 112162400469046) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 124806918242336) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 5682272796012252938260) (lf 15906676941) (lf 15906676941))) (node (node (lf 52228882915351) (lf 963857190736281630) (lf 52228882915351) (lf 52228882915351)) (node (lf 173726931304500) (lf 125358553464916) (lf 173726931304500) (lf 173726931304500)) (node (lf 122610110881943) (lf 124808529051696) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 999881586956828694) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1384601) (lf 3195157) (lf 936856480001851424) (lf 1384601)) (node (lf 1384489) (lf 14362402902) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 76972458475532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9371950412022486253726) (lf 666609712812425228) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3422724115) (lf 3195197) (lf 7305793463174249873470) (lf 3422724115)) (node (lf 1369155862660448272) (lf 126454441230366) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1062963875027697804) (lf 1022408384944848918) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 108807456308923179341512744) (lf 675618012652552206) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12416393365) (lf 3539301) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 9371900854828492554298) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107586579) (lf 138003608223776) (lf 6107586579) (lf 6107586579)) (node (lf 1958119) (lf 999880487445200916) (lf 1958119) (lf 1958119))) (node (node (lf 105014031999119) (lf 1144008872278605868) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564859) (lf 125358956118106) (lf 1564859) (lf 1564859)) (node (lf 9076798001593970114710) (lf 1022435875017654328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8191210135125922136086) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 155659) (lf 16577781943) (lf 8191237156723686408214) (lf 155659)) (node (lf 999886538786652302) (lf 1080963975187660854) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 14630715482) (lf 17114325175) (lf 17114325175)) (node (lf 12691900403601495457864) (lf 1022439173552586808) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 1006739467) (lf 3162391) (lf 972886377069330464) (lf 1006739467)) (node (lf 3288670245) (lf 1080983766262743130) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 666610816820346894) (lf 4899528773) (lf 4899528773)) (node (lf 1818832) (lf 675616912067182604) (lf 1818832) (lf 1818832))) (node (node (lf 10134659219) (lf 3178821) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 3959873587) (lf 98967589650476) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784583) (lf 846759199962005526) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108608659625) (lf 7674521152677973508110) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 50031738740763) (lf 3506535) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 126456320278586) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602707) (lf 90166597648420) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 7305649324896429572116) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597587) (lf 2056411) (lf 1044919782924877850) (lf 1597587)) (node (lf 12013854883) (lf 112159246712908) (lf 12013854883) (lf 12013854883)) (node (lf 1556668) (lf 139653412798566) (lf 1556668) (lf 1556668)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887797105876965343236) (lf 3457315) (lf 7231952429390097743908) (lf 9887797105876965343236)) (node (lf 1417387) (lf 15436128358) (lf 1417387) (lf 1417387)) (node (lf 15638012101) (lf 1022424877082640398) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 891789696731185164) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981059645083369476) (lf 3457359) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 8855473077860397006892) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967695) (lf 124804904779802) (lf 131405666967695) (lf 131405666967695)) (node (lf 811083) (lf 882783596853854222) (lf 811083) (lf 811083))) (node (node (lf 120407194820747) (lf 3391859) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289750265880) (lf 8855473095452583051340) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311307530389) (lf 1044959919126413348) (lf 119311307530389) (lf 119311307530389)) (node (lf 974947) (lf 8191237155624174780436) (lf 974947) (lf 974947)))) (node (node (node (lf 1171591) (lf 3195139) (lf 882795691481792544) (lf 1171591)) (node (lf 125905692565667) (lf 113258624122958) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 138003205611608) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451407) (lf 972886377807675462) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9961593097067841052678) (lf 3178801) (lf 8560118003799113007142) (lf 9961593097067841052678)) (node (lf 90673421238057828838834188) (lf 17046683655) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 1022407285298987028) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127207) (lf 1044912086343614476) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84023517546404981246148614) (lf 3490135) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 972862188551864346) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023323630321834) (lf 1044913185855242254) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 18144022454287) (lf 3383707) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 126457662455886) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106488855) (lf 1044959919260631078) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 8191048005539336503318) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1187975) (lf 3244301) (lf 936849882931986464) (lf 1187975)) (node (lf 10847144912192639614982) (lf 981902375437156438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 124803965386764) (lf 56630687948871) (lf 56630687948871)) (node (lf 14966972575) (lf 1044959923018727518) (lf 14966972575) (lf 14966972575))) (node (node (lf 5435957261) (lf 3211577) (lf 122052099670064) (lf 5435957261)) (node (lf 16040386703) (lf 116558836432926) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939107644646129676) (lf 124804502618132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243941) (lf 5534689832924518449166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825410071) (lf 3244381) (lf 3825410071) (lf 3825410071)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178579089) (lf 108858295500832) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 8191029990041315360788) (lf 8523751535) (lf 8523751535))) (node (node (lf 52228882882575) (lf 10603446277) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107373) (lf 131955623329876) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631447) (lf 16845078576) (lf 122609976631447) (lf 122609976631447)) (node (lf 134705476960436) (lf 855766396733620246) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1138821) (lf 66528440295481) (lf 936831192039817238) (lf 1138821)) (node (lf 1297054836638023696) (lf 963872583764852794) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819325111) (lf 126459138850916) (lf 12819325111) (lf 12819325111)) (node (lf 12691900403601361141784) (lf 1022421581634715708) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 9597722763) (lf 3293463) (lf 1044949469739221024) (lf 9597722763)) (node (lf 7046832169) (lf 14630838362) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 693632414584619022) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 7305586270103599759372) (lf 827491) (lf 827491))) (node (node (lf 10403111059) (lf 3342661) (lf 999906875724759108) (lf 10403111059)) (node (lf 12550840499) (lf 102266124582956) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 1022424877619511318) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789388457) (lf 693632410088325134) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671579283) (lf 3260777) (lf 10671579283) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 1144016568390189114) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 846766896543399972) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 8560036929110215540756) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 172037) (lf 115457101795695841518534718) (lf 999883785980215322) (lf 172037)) (node (lf 55528357404707) (lf 1144026464464650316) (lf 55528357404707) (lf 55528357404707)) (node (lf 5570601027) (lf 137998105337868) (lf 5570601027) (lf 5570601027)) (node (lf 1126021967331868826) (lf 891820485003231300) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 11610988683) (lf 3260709) (lf 8560118002699601379364) (lf 11610988683)) (node (lf 1400995) (lf 16107217008) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 972855591482097678) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 999876089398689804) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14295408787) (lf 3244369) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337364) (lf 11543707692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439662223) (lf 84669039509530) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958125) (lf 999877188910317582) (lf 1958125) (lf 1958125))) (node (node (lf 10403094669) (lf 3539315) (lf 10403094669) (lf 10403094669)) (node (lf 12416639145) (lf 13691191372) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771093) (lf 846767996055027750) (lf 134704738771093) (lf 134704738771093)) (node (lf 811059) (lf 8560226080294565445652) (lf 811059) (lf 811059)))) (node (node (node (lf 204807) (lf 3326211) (lf 90166127788064) (lf 204807)) (node (lf 125906229502117) (lf 1144027564110495822) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 666609717308719116) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232641437727) (lf 1044943972181237830) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 13892722831) (lf 3309873) (lf 891813885987192880) (lf 13892722831)) (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 828743701940862996) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 7969822179145682452492) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 100615985488019) (lf 3227993) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 9371981916323250487348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226540187664) (lf 90166597550112) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194605) (lf 7674728318260832927758) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636831121431) (lf 3506559) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 8043744303011894837332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038939215151126) (lf 124807186710576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 828744798566613014) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1187973) (lf 3162383) (lf 1044936275599491104) (lf 1187973)) (node (lf 15503532199) (lf 1035945570965700694) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848774) (lf 1022420478901846028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099679) (lf 639588116121894924) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9731956877) (lf 3326265) (lf 7674728341350577111096) (lf 9731956877)) (node (lf 130853293572238) (lf 119857371365406) (lf 130853293572238) (lf 130853293572238)) (node (lf 130306155323589) (lf 693636812631130134) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642341) (lf 666610813397794830) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5972893717) (lf 3318163) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 139650191573046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 118753900298272) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 738671705165398036) (lf 8523735119) (lf 8523735119))) (node (node (lf 86441664369572064459407374) (lf 1144001175697211422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 9371927891819419615318) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 127558583386160) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 7674674279463350894614) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1138823) (lf 8121032761) (lf 8560289131788860375062) (lf 1138823)) (node (lf 1297054836638023696) (lf 1144016568994218042) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325179) (lf 15301804132) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 1022425979681292348) (lf 14564384921) (lf 14564384921))) (node (node (lf 10403045515) (lf 3178785) (lf 1044957166320730144) (lf 10403045515)) (node (lf 15637749927) (lf 1080989263955099748) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 1022407284896333838) (lf 7047094345) (lf 7047094345)) (node (lf 1876195) (lf 693631311650439180) (lf 1876195) (lf 1876195))) (node (node (lf 14161240211) (lf 3260743) (lf 1044949469739319376) (lf 14161240211)) (node (lf 12282388643) (lf 113261241024556) (lf 12282388643) (lf 12282388643)) (node (lf 114912858300615) (lf 972859989528608790) (lf 114912858300615) (lf 114912858300615)) (node (lf 1049465172316979368) (lf 7305604285601620901902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12550627475) (lf 3391851) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 8486457149184428113996) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076821) (lf 1022424878559035428) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124990184) (lf 81370034864148) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1220741) (lf 1148555360443678942) (lf 7969849208440028119066) (lf 1220741)) (node (lf 55528894341157) (lf 963883578881130574) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 16845135904) (lf 14161584323) (lf 14161584323)) (node (lf 51133398294605) (lf 1022435875822960708) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13758734477) (lf 3211559) (lf 8191237164420267802660) (lf 13758734477)) (node (lf 12550758539) (lf 1144046255808168048) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 1044959917650018318) (lf 5167996939) (lf 5167996939)) (node (lf 134705543946405) (lf 7674584201973245181964) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 7822257255745224917044) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781587041621250719886) (lf 846761398985261082) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 7010501416418004992014) (lf 1941675) (lf 1941675))) (node (node (lf 103364428988556) (lf 3424633) (lf 103364428988556) (lf 103364428988556)) (node (lf 833265998702641304) (lf 8043744299713359953998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1098997070630109332) (lf 1022424878693253158) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056437) (lf 693636809208578070) (lf 2056437) (lf 2056437)))) (node (node (node (lf 204817) (lf 3178761) (lf 104457765781536) (lf 204817)) (node (lf 8412526040113556504708) (lf 1026937272333533268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 693631315072991244) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 118753900331096) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600770206283894702214) (lf 3506485) (lf 891820483057057840) (lf 7600770206283894702214)) (node (lf 846771849111306380) (lf 9371783745845017919518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132727140421) (lf 855765299705135124) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805324288199) (lf 7969876222341210996748) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6715326495144419672198) (lf 3359067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 1144013269855305780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448521) (lf 6644170784) (lf 14027448521) (lf 14027448521)) (node (lf 16175177957) (lf 8560226076996030562318) (lf 16175177957) (lf 16175177957))) (node (node (lf 52231030448159) (lf 837756401035460638) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 8486529211176512684116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441748119) (lf 124807723647024) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 936831191234117654) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1253521) (lf 3326223) (lf 999903577189629984) (lf 1253521)) (node (lf 127005875298467) (lf 117655797940229) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1022425976460066828) (lf 127008023044291) (lf 127008023044291)) (node (lf 122609976598687) (lf 7674485122781442850828) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1204243) (lf 3473723) (lf 972878680756518968) (lf 1204243)) (node (lf 62125695672337) (lf 125354929586206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697860) (lf 738672808904917014) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500738601) (lf 675618011578810382) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268893333) (lf 3424613) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 113262180548666) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151171) (lf 16845078560) (lf 5839151171) (lf 5839151171)) (node (lf 1974511) (lf 891794094777696276) (lf 1974511) (lf 1974511))) (node (node (lf 105014032031887) (lf 11543814188) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 131955757547606) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076798002144061571222) (lf 1022424879901212728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8191201127926667378710) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204363) (lf 1040507) (lf 891797393312579610) (lf 1204363)) (node (lf 11208532131) (lf 963882479503720524) (lf 11208532131) (lf 11208532131)) (node (lf 12819341497) (lf 131956831289446) (lf 12819341497) (lf 12819341497)) (node (lf 1794139) (lf 999902478013808700) (lf 1794139) (lf 1794139))) (node (node (lf 13624369291) (lf 3293473) (lf 891802890870849572) (lf 13624369291)) (node (lf 1044936279962468516) (lf 1144039658738401380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270279) (lf 828740403405979662) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 76969035431948) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 119858310889516) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 999881587292880918) (lf 131405666967751) (lf 131405666967751)) (node (lf 892971) (lf 738668406630514702) (lf 892971) (lf 892971))) (node (node (lf 14698373275) (lf 3539307) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 119860458373196) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 1022435873675477028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506990739664) (lf 828743701471100948) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 122887) (lf 9408965512754617893054) (lf 999883785980575770) (lf 122887)) (node (lf 95119098552483) (lf 1026933973664432206) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 138001326563388) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1022439174357893188) (lf 1826911) (lf 1826911))) (node (node (lf 43432789794827) (lf 3326247) (lf 999889283538714660) (lf 43432789794827)) (node (lf 26941055082509) (lf 1106040) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1022401787740766228) (lf 13893214411) (lf 13893214411)) (node (lf 9003056068993060733092) (lf 882782497342357516) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 47832446984211) (lf 3539285) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1022424877887946778) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 855761998687109134) (lf 1859787) (lf 1859787))) (node (node (lf 103364428988556) (lf 3187075) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550665754) (lf 9371927887421373104206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 972868785621631014) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7305604289999667413014) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598041) (lf 3293449) (lf 122052099309600) (lf 598041)) (node (lf 10846928731713944436742) (lf 14228168788) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670170696942895236) (lf 738667311346778124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 124809468690524) (lf 14967038159) (lf 14967038159))) (node (node (lf 3288473615) (lf 3424567) (lf 108857825738800) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 113260301500446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468941) (lf 1022425976996937748) (lf 59929625468941) (lf 59929625468941)) (node (lf 9076870068535266394278) (lf 8560226075896518934540) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7896026205551422750854) (lf 3490139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65425170178103) (lf 113261912113206) (lf 65425170178103) (lf 65425170178103)) (node (lf 14027432137) (lf 103360737280032) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 675621310113693716) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636696870927) (lf 981871589245796382) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 8855473099850629562452) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415303) (lf 118753900298288) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 1044917583901622294) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1646745) (lf 3227925) (lf 972885277557686304) (lf 1646745)) (node (lf 2751782949) (lf 1144031962022789206) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 999876089734742028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967054545) (lf 6051198665889813790732) (lf 14967054545) (lf 14967054545))) (node (node (lf 5570207763) (lf 3350935) (lf 8560172060188781084734) (lf 5570207763)) (node (lf 11216124826914660876304) (lf 131951999451166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1062962225558880396) (lf 82470016253974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 108807751456828358694338600) (lf 6789077437138304417806) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14563877013) (lf 3359079) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 117660227125306) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150867) (lf 127550328954912) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 1044916484389994516) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606218043535) (lf 12080685108) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 9371972930014716657754) (lf 12819325087) (lf 12819325087)) (node (lf 1777753) (lf 101161714286648) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 8560145016600784257046) (lf 17114783975) (lf 17114783975)))))))
set_option maxRecDepth 524288 in
private def p34602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4294ac741056e0ad43e892938b12162c01552918e821cfc05091a4a51f0e2c100838ea51b07040dd80910171446e3b586cc9253207c3b78513105e446c494528781e2146c943528b8a2e4a2621c847ca50f026c06b52858562103c1785283a50619343298aeaa5072b7c940c651177149fe3a98237058949f6410881f181549ee02685f4a4f31a3c3488c0ea277198c89d5277a1021a8c82752318046132c918527580d6006c12a501d9e4e3f4c0ec901ca4e7408c7ed81d91e5949c63ba855d0f3549be46a88c593462312936c0350076158c280526b806e00e466a8d91065237ca934c7750ab214ea933c7750ab21e6a932c7710f2d249e4d18926a4c700dc01a81c0a4c30cb44bcc9791346235292fc03500720a9c16d525d8e7a1e6a8a0d1410f65496e32f8688a0c70ca4831525984fe371a91fd23f00c5495e031923f015949562b18794a4a71dcc41c52518ee21b7a927c7750ab21e52926c5810b75492e3bb87969307260c4dc8924a493268c4bc486f807e26fc43780c2818b00fc06252478ed61b2a42dc9b110b6018a922c935042223fc45052138a9e484c031521980c6486411c524382f2020a4a5c94b110f26fc44349a79386269c3d9522584224894445524181d208628aac94d10fb270443e494f929e26c491e486590ca455417f523fa43e216291ec89b043148ee023804b05dd48e62e5850f147148de07c8144a46b05ec0ab523385fa0e9c47488caa2f745ec432523188fe14f246fc9b911bd48be3ee89a9937226a43d9522d9362253a915c897245326fc4375227929e48964d8889aa41748949058beca44b190c3268bbca447226c10851978ff217348cb86caa44318dc5d9492d925a487e4e08864a43b02cc16e521b808222240a252199156216290bc48b242b183c42ec06310ba2542909c85b136224ba456c9b11159484654e8a9f0105483e0788082a41b15ac041520b8c8e2ee2904c77705e1481e1e092030c4d16f62c3843b08f516d62da87bb0b79481621d84330b6546c641287812361480e47d890112c1480641287ff0ef220e21b8c7fd06e1475e8eb8838928726e44a151ff8b0218b24cbc7690a861cb44cb8510a3fb25c449451fb920223ea4c2c9a3130947e6334911ea327208c1fa9192a3ef208c18383f3077947d61f191f3833e257a367c6910d9d47c639f87cb0c650dc60a08370a3df119c36551ed889e00aa8f5c5ed072547a625f84f6a3cf129c0414893937e224a8f2c2110916478e44e91e190ba018a8efc89b11d326c447451bf87c646fa8eec61b0d09265e4cb89c3124523b64b788eca3b715d42e751d98db61c5a8ebc7c3079d47563bb879a9337266c39651d38ee620da8e8c77705d9257e41482b112bd473e1588746a39b035429c51cb88b213da8dfc193237d46e68dc8942a3931ef43e785b6a38b1d848e251c785560f9c8e2c0b705b9255e4e38956a38711e488c51c1821e057a8dfc829062a10441e851bd8b06161401545fb901205541c945f58bf61f042fa51bb81aa082a8dcc9b9139546de26584c7005546d634c877b08f2201437151b3900220da8d8c417107126561d8842490ab21544ca872c92bf0ff41e9485390a6257a8d7c61b010546b605b82dea357270c4ac41ab813e06ac266802a89831314260802a90a321444ac51a98dce1b328d3d1991395469634d869d0055468e2c3866f0c69247e4d1891ea343199c105519f8ae618dc311519d85620bc21c6c80902aa0e328cdc7cf0bf946664dc8982a243448439646cf88ce1b3a8cbc985134625128cac72d12ba268c4cd5193860e0ef28c8c5710b99463e2c388090cde05542fe44e58c4613944ab89c7123946362c385fca31724444c45189820e04da8c3c77d229921764d0885ca30b0c643e881130719460e219847ca30300ec04a84ed01710d6601c8293043e09521a7c34f0f7a0d628bfc16b01f60484109917d90fa45ee4e08898a2f3161c317517781c6083a8bac10d02161f428b9c30f079d45c60ab880902b144664039118a2df127428f856c8ba7174c2ed87d0a2db1e3c2a7516ba2d641541489060a2d70a34147906ea2d300dc0be80828bd71b6c25085eaa2cf087c129516585361c5a842c04d087212fc23d507ba0f6422c2439084a0f71234249907a8a5314a421c847aa2c7126c24e84f6a2c30604256915ea2a70a9c8a945eb809617aa8afc04b052a020a8aec28d0741456e3158746a2b30a9c3b0915789861d1a8aac9c1119117ae13d802908fd17962f585e50fa1454e3be82eea2a301342508082a29f1e2c3c7908e9157270445540138096004a8a6c2930096087c13d401384f6004c0414911937e24428a5c55f010545263348684a28f1e042058838a28b100c2125143903e1fdc1fc882ea28326a44dc88f4a27f1604895c8270cb244aa0d3c7830a79068e0d181a7005523c64e388f0a27b052c106485190a22722891c68f0fba1d4c891513b82aa17da89cc30f06ad1ae634b86b8a26f222c4d88872a26b20243e85133826a06ea898c187078944be228802aa25b209c2c3866b225713243165129904e161c33584c90c69449e34b84590d8144964e488f3938623ca891c2370d5144864e18996a23f2094206883c938b271c4e2511d826a0d4a88dc853139d446634c877d04f21b8a389c803107d1c4638880810e25) (ReplayFast.packedGroup 6 0xd4a963c3e7258d0b461688746a5b315c496c530f89864bca986c2a3060a0f0a985c97711e94c2615583cea60f130c319530585620f52981c3e325a94c0612282d8a5ff130c31652fd88f214ca97dc3df22e54be621b845aa5ef1ffc3bc8836a5eb0ff494e52f38ec202dc27e52f18fbe26a28dcd1b90b9d4bbe92486a492bf0f8c4af52ed833e0f52955c4c30eba1164955867f09ed4bae1118250a5d310cc23d51ed826a0c448f685baa5cf111c2ce84e1123e24ea972c40b24014b8e3bc87ff093e4b8625686dca5bf1de43ff86e30dba4b7614b871aa5b715fc2d940c98566032417852d98c02173296bc7d50d494b560c2895ea5a7207c1fb8305105e269c4e452d190a62412967c44722754b3608792cb82f2055a964c29d0e294b1e15583d4a58b0a7438c52c387ca0f52960c4b90aea26044c391ab23fa251c313851503b2174295fc859117a097a95ec7b50f8216da95dc2f105e60abc13d52b98a7e1a2a95bc28510b54a7615883ce91f70fdc47d929ca55315fc95452b590b2233c17e52b38dd227563a889d4a27718dc89d898ea563154c34352af939246ac4c752ad85620f8c1e752ab8b024aa622c85b2a54f211c43852a58fc21ae2951c4590afe18443f085b2a397154c25f875d23954a8604b80d6a537184434252578f0246ca923c40b246f1e0441e5231860a0f12909c6a5240f16748f7c93d12f5475e3ae87e108b21ae28d6c4c90c59467e3bf91b2a32f1dfc94d516d8ae644f625c8622a277167449c895aa263043c0ab511b8cae161c31649d5888e1a924e3c9251286173229ac73b0a6904f6219847e827704ec09e89c3908a213a4c7c4b5131d27060229212937f00b492b49b99046481a4cbc4b1132d139641084e4936f005c91849b18d22465a4d7c7f923dd26b641291d6935712548b649a5904644c24d1c69122352686404913a933f010491b499d8d22491a4cdc7612359263e410919e931b101489e43c190460f02352c68f0d49048601781208d971a44365423b806208ea11ec031047908e60188238889700cc225444980661122226c033089902a601680a8815700b405540a5805a0292053c02d014d02b601680ac828f01040a34145808205120a4c0410291050e0208142824b00bc09240c1807e0302061c03f0185031e01f80c684c3010c13042638086098a12fc04304bd099e0218266825300bc094426580860992093c02f024d048e017812288d70114235446d808a11b2234c04508d111c6022847088df011423746cd8d221b324bac9c312e9229e4e388a690f3271c43c485f938e217a4bfc9c712fd236e4e388da90972684425490b9342242a45dc9a1117522be4d088ae90d3268443449719342263a466c9a1119924c64d08930922f268448b48499362212248ac9b1131922e64d888b8911726c4445487f936221fa480c9b11229239648088e491b3240446c443192e210c2082c9710209251e4b88946927b25c449e492192e224824ccc9a3133508764d1821c90c326e44304977937226da469c9b911a524e64dc893892d326e44bb48ff91fe25a2487c8ff121d264e47f899292ab23fc4aa493591fe24d24c8c8ff13a9246e47f891a92df25bc4c848cf92de233a45ec96f117922c64b788b0908f2704423496593822592484c9c1121123f64e088fc908b26fc422496b937e25aa45ac9bf11691ece4d787b2920b26b43d9490393561eca453c9a50f651cb64cf872c914b267439648a393321cb2218c905086121e64818430843b229c10e4861914a087242fc8a30439041643c810480c72184031485990be018a42bc85900c5213e42b8062801b213c006484b90960032426c84d00192126424800c908f211c00648fb91f6240494fc9d1105d46a63b2869123514a7632583f7030e0efc3d8881f07821cac3d58725105e25664e489c312b2189a1dec82307790f1641183c4877f208c1df43c390460f0a417c81f105d189e41086268c472084311462590421892353c68f0d4d1aa634786a8a5130134944528b809a4a2a91ac0492469494e4129252a4a31a6492851c78ec2471a936c75924d916f602685bca3a720948e951b3904a46ca8b8c04922e1462601b9188a30701348c151c1809247028d1c827234545e64139178a2e720a48b94529809a14a28b3c29322cd17ae14b85eaa28f20948a3427b809609ea23fc04d08fd120e026848288fb013423e447b809a11ea240c04d090120ee412883a9073209441c483d904a20f241bc825106d20fe412883e8e27209438942538072094a318c8270c6118be413862e87af20a41eb4635904e18d2316c8270c5918ce4138632a3ff209c8ff42298d3a08a221ec69b08791b8e34c86e282b301240ac415b8092056a0afc04902bd0576024815c81af011c06b40b9806a02e209bc037026d055e02481568d771a5c35d46bf8d2e1afa370c6990dc11b7e34c86de8dbb1a6436e42518072094212cc03904b1095601c825484af00e412b445d8076117222dc03b08b5118601d846088bf00ec22f44638076118a1e7c829079d0f4641483d087a720a41e943d590520f5235ec6970d791b0634b86c0a50f011c9435275807249d292fc75b24bd47c641391f0a537209494d4845908a0032909c0ed24254a6e3328836a42712249095299913e086204dc09b0e8d4a5e23f869b0876)) (q (ReplayFast.packedGroup 6 0x365aa57c497092638ca90cc21b243152a61a394869b8f52546f782811b8d525614782851b552f8624f949497b7038c04494a89733266447b83c2972f2f6c3738be0972b2e645cb86e91729252e0a2894b0c1152b606d91e0a95748a406054a9814a529e8bd8210a90f1a5c34e9486a94b23c446854a382ca0512a50c0450082344aa4fc7bf0f961a6434d85f90bee147423e40cd819a14e2a4ec72b0c49526e34b869d05360952909c751088e484aa4cc525275d525e4b78858a92b1a6434d85d908fd524e251845ca9230a743cb5483806e520aa47c8471191523613d82eca91739543c78dee85b7060416d8082a9130d6417642db85320b6aa43c29904a952166ae8d510652330a4e0c5091381520e0848091234952060ce819900554cce3f19332a3b312848ec485d90ba1822a3fc85911da4572a3ec72f0e6e0bc2a3dc91712a151e63af86b8a8ef05ec2f0815aa8eb05ec2f09473893e18728ecc29723b151c6219845ea8df17a42f887d0a3130a5413d43cf82ee462218dc21f04a10ad618d82b5079d51b6360829b0d7150c63ea9430a8d7130c3185469830a519e2ba8626a8cb111ca225463853209629bbc02504a91e7e34c88050afe4dda3cec79f0e5e1e7292ac75924a926be34889aea8c31e24288545f86061ff4453545d82f20572a2dc479100a17ca91ec85b2479449e3f09126a8b3195c8bc5457a85e1a9aa2ac65725fd514e07282f9014a487c4645451900a1b72a27c315079d513638187710f29512e3b991b2a89326644815447a4922572a22c6a509c2510e490897a86430c84453544185360962a1fc4a708c550f618188a6a16742d42cb90b2a877129c22e5439924e1442a1bc467136150d618687d0a8670a8c1de51e98aa647a2a18c6ef0d4950be4ba89b4a85b0c4c0968352a6671d7c99953e5a7ca116aa15c329047150a60ad8111822604443e85363897e1e0c9b15427923621daa12c2af04ea508e3be82ec8a0305ec2f0815889f3140439a84f8a48b03ac922854aa8430c6c15a83d4a83f0484a0ec3a1110723b4441541b804200a422e80b90fc2091ca0cc75f0d75505e0bc829506f60edaa0ac6c904c211bc48d88bea8271aac277845ca7874f0c42b54118f261e443a3494f80c2017402c894f0c11503e1a38136a7db129c3ac93eca81b1c64a05c7570e2d50263f186c08a77246c44845358a6a14ea9f5d3eb1151501e0a1800b04bd50162508480a807130c8ff511f8f02447a9b1c76126c502ae90f80aaa803243c44253ff915608ea437c08d10dd4ff6246885aa33720240aa919b0bf54fee403877d04f21b7a9fcc7350e8a0b629fbc4eb09e61d1a1c8c04b02ee041c041826d02ad0e261c887c307114fd614e936ea7e716942d587d0a7e328d43238a54a7df261448153ed8d5611729f5c8b504c14fa607793a6a7cf10cc22d861125d14f962a9847aa7c71acc22f53e1822a1f422efc01901e2148404192e923061df413785df0dbd4f7e07c8122a7bb088c12a53db8d6209529ecc6b30e354f5e02f805b00c208e4458888310d6048400380a4a70f017c02d800900164e1a9eac35b04c54f4e1be83750fa14f4611d93cf916221aa9e6c8ad10ce02929c3c0a5270e048a9e5c0fb02454f2602d8061010e0984054921f116d4f1e28e85ed08f54f1644493c390fa048a9e0c007014d4efe11e93bd84c64eee45a88a8a77322c444153b786c2086c13153b1810e4ec29dad21f10e14ece04380c4a763030c438921f014d4ebe04780ef01ad4eb63e687bf071d4eae3f2813506a60d5c14c8252a3cf00ec8f353a98d66118a9d3c08f017126f64a389bca74b04040a153a381be037482d53a1811a030a9cfc0eb01c23c822a6c02f006600c47c245498a92016c2a6539d9c9237043648e5ca737165c091413d893604f29ccc97713954e5e23285d0a70b0c549c2539590fa22229c9c1d91e494e461948ea0a71f0c541fd83d0a71710041f1938aa71b15c499d538b87a20f4c3e1873d10714e263a89356a70f21a44405385881e0ac41eb5383887616429c0c4b509cd4dfe13c8392a6fb043c0ac537b86060db29bcc803082620e29bbc7e50fa14dd6151935ca6e70c541fd83cea6e31dec40284790db94dbe256871aa6db08dc3ee86a6a6d70c0c4d453698e560f128a2c3ab22894c461d5830d26211eae3d5882ea55b0c541fd92aca6130f8498453678fda26a288ec3ab061a1f941f5911ca6cb0a9c1785363854e1d1a9b0c78110714d7e07180aca6bb061c1e1535b9006451a9acc23706594d5e22386a8849f093c1ab530587ca0c3c9825355826a4c424e7c30707e6273a9a9c39b16a14d4647287b2a69f20143e8534d8aa612fc97ec77b25f94d2e047802aa6931e0441b53478ed61fec4e59142a68b0ff4213534387fa4bea9a0c8050dc54cfe0758218a67b1dbc8a1533b82824ce630085ce935b0f8c20089aca66f050423385d0a66b05dc0ab49cf92c2214c8fd89cf134a1c948a15333849e1aea3fdc6910ff626a297dc2b125f54cc605b8761265f0a9c16e51e3a3c6083a996c3eb08494cae1838370a65305048ed53278d2a2112992c74505b94c8e0a087fd23b54c8618383bea63f05ec0ae49ad8f020ac44d6531d80f6117298dc7e5026a16da98cc7e10936117298bc5b70b6a4c563f0845ca62715fc2db53118fca) (ReplayFast.packedGroup 6 0x4b3e3ed92cea2ff00bc8bf544f860e513aadfc1792b7d183e24c860eab3f05b4acf558f8946563aab0c0e12ac153ae07294eaa9f70384a7d54fd81c253f236ac2970da952463ad9490abab05ac09153b181b64ec2a15c28928555036256940c939f192c4e755d38cb24ac29a2c3e1268921e6349887890c31a54430421d8d2a087242fc69510bd10c63498430935703b44d5556782f6559aad7c4a12b5d569614d95a4a82712aca0954d989425362ac2c4a32b094f6e14d93daa74f03bc9d355138532544a9ecc29b27b1552e14e954ca9ff129ca7f54d5852e552aa18c74b2861531e39894c683f307e4a6a540f82fa503a4d7c76d135d51363ab944ca78f12749e353b381b64eca9d1c0e127454e7e076939ea6630fb4998533d8ca64cf24d1c7f31345267e0b1899e933b1fcc4ce54ab81be0bf4a5588c6a8e3126ca3852e989364ba2945c49d2515460e24d9182a2cf00e48b355d18f06035417a544f85460fd41de4f49839a07447a444138826513aac3c3132b0d480e90183c2ab9f214441755cd900e1b8a8f5d11904f247aaae5c45d004602e2ab3c5e302b5182e22d956708bd181e303805f0c15572624a80ed109d571e3f086beab8b12a430e55c392e22542ae0c49d0a3a1202adfc37d076d56f62d485b10fa156ee3c193aeab731e0cadbc1f1254156d6a3d8608ab6701040b4885aab63086c11d42e785660b9c04d55af8db611f2ad6c0f10a4a56ae0fc92a0ab531cd429c55a78f0614da9d4c4a7275156963598254a73703ec0b7939aab470a44ad0c17510b5183e0ba860ea7af1cf43a2853ca70f4e1c9eb559f865204a2aced21f2ad1566e8bd8218ab33166ca6952dfa5be1c42acbc1c72999565610c889d119a0be2ac9c72f0e7a0b62ac8c8b1113d563e01d80f309e2020cac6c01d08b9562e466889caadb03ccab6409f813e02743a35589855e00aa5dfc57f177d5366369851f08f94fae10d93eb29b1561e188802aab0b13bc35a845c818b48a406255838052094a98cc775097e1d643a34bbfa57a16dc2da93190bf12eee3958725124e261428887890d952bc63c0841d1071066e0cd819723492bb634d86990f961efc2f98ae1893a11f23d2c7a515da2b843208af08f4b1e945dd864917dd1e963278645177d0bce06e8873018d0bae179873d05d51cb63d387a50e5956063328b5eaaff0c5494e557d8d361a5c22f54dfa9be53b4319557b8ee21b72abcc4670dd226c29efc16327bd55de2f292e8aaeb45c4a6f87d0aae705e41bc8156aae3254430650858a6a04f444990850ef614e2ab7c7570d7555b627880b8a82b035c2819414a7c311eca85847e822f045c9f0556b89b655a60439568a24f1c443ae9126aad3036c05355678eba1aea165c2cb0e8d54e62839538aacb086c12f54a7a94e029aab1c49f0105558604694faa93307fca4c460f9036183aaafc49d0a4211eaaaec8150c19149e9d792870a4d556e29280f101ad55663648264aaaf225c10842e1854e0b6216bc2d70e6e0b82aaac46d2aa716fc30e55518cfe1e6a0a3c1470a7611b2aa7c8070e2d1b5636a87770e3155360c083b6a9df11b4a77844caa971b6c13d5549893a147423d5547894e117aaa2c25128f20952aa1c1812a8312b430e48938866126c22d418d91260632a9fd35b0f0248048c482ecaa7b0224053553b82d60744a915539891211a2a9bc165038a48940a25535853a020aa99c5810c6554c639a853caa5f021ca96c0db018554ae0888158aa530dfc1c287d0aa4f127c23d552591320862a91c0f929a554860f894f093e3160431749ef93e227bc04153fd808a4ff2a8fc0110032020aa8ec00f002e020a1a4c349066e1f42a8dc4890a0e152aa82c1f52a09220e4418128aa3313740535517886a1172a8ac4a90a3a176423d5513866e0952a88c29d0e2d543e09b833906961f42a86c1d12945542e3bd86deaa130a6c01d80f309e253fc9d4801d235d4f2e0b593caaa0f024c04a8746aa0b1774a785503805e086444c889b10fa540642d8005024553fe359845ca9fb14340ea80c2a7c7129c9f1431b85260c6aa7dc509018553e60ec80c0a9ef01e404080b90046116aa7ac1d927414f0e01793c2a9e71d6c3cd54f182f64df29d3c4f3274d146e28d85278a4e1d1a224c44929df2424489519f8f0614ca33ac675233d48869108c0aa49f1d5c92754ed83ea4df2275c0f309d6025405c54eb857e02a21aec28306b94a2625086db25114f6625393d8a9d3165c913c211244e1822a73c6b106b153960bd85dd02b1538e021848d0d92216445e8262a9c3059408081c5244a050a8aac0fb02de165c09191550c11537e2f3811302b153760879234a9b714bc23d54d984fe086c11e54d7853a0a6435d54d58a5e4a82a69c21122fa048aa68c49b0a5e4ba2a67c03309224782a66c08d0181532e2e38d22a993025c8d254c78e820b729d6c04900964eb2a62c049021e46940c88156a98733546c68df306563342a60ccc302de35c25ebc6ed17ad52ce0b180f902850d761ae83a097531b9c5d454afa95e390c2478e54a4b352cc92c8da6a97f05cc0b58ce4a97b220409154bb807200d416f54b58e821f3434b869d0f720b7416c9483296952e607194b781120292a5ac35304a93356a5a8cd5064a331aa5ac32706523642a59c28b050a3612a58c0330062))) (q (q (ReplayFast.packedGroup 6 0x6543375179899219cc318466f8cde45e2b62c36d11ca2522b61c307271a15c4b568940907f502441f56c1894614cab5fc8f32d2a4482afcc2290055415e0bb95f89e7f415c7f381cd1e7d5af62329118ad5b208c47996acad77201c9285159904e1ddc8ac513d90a244f2b5cc75328915ade2b3915ea39f1ddc8e740a9810e036c05455e58eee5792b5ac7bb0bf95ace34884b92cd95ac64128781239d5abe4bb881ca36719b48d943cb87961d1ab56d695134d5626261930723e216342c795890e8d5aae18783e5253941d67a58ffb039a41d227dc555097e13eaaeec5552bb95aa62518462964f061c9604b2396461ba4593529d882e4a72a1ec7f12879595e3bc86dca43712942314679908e058c90d441d90021e0433c841cac2315ccb2b5409807600e4360483fac22502220ec41d107d4b3e2b992cead4f163c983564f8ae2593ab52c571267106ae176827303555a8e2b187592d43130c27e5305833e4c12b4fc70327f54d9e34893668f331d5c3cc569d9096220294ac80925295a6e44986b8ad330a3c8f15643ac8613fa20ac66708295a5e3bd86dc8a53578c29495ecad2b1ca43d783bcad27211443145bd862e16f413982210e760bb2b48c035006e06e2961c30f258506a60d48410a5a3125c2a544158aa64b421e9c41507a5598e2239662ad1f19048b6568d9172098ab45c261117722ec44e56898dca4feab43c04b009a1b8a446c25f11762232ac8d59104794ffe9ff8898ac9315ccb24492d925a152ab42c19f28b15a0e0619681a4560842a53c08901c6529a4b5c65512d624aab3fc1872c5159563489654acfb2f3426486590c6156261599588acf713248e651efa3de1aa2b31c5a32cc64e02b3cc41926fd510ea219380acef167449e8904aceb065432e862eace71a443b68998ace345a4946566f8b0e1f42b36c76d10a94e0631b9380acd7198c0aa8208acd300a422895feaccf0c6401556538fae594aa18c4472861599613c838aabfb201c13c838ea8d74fecafe91189d9b0ddc1784ecb9d9a135c76541a38cba51acaf681a2acc7028c08d81beacc319740ca946aa407480c960565f852a0baab2ed3e90371596e47a86252cb31c9c4d45657ac964b02b2ac7f91351594e34887ed2c015946458884cabd70c44af5564f8c02167ab26c109026d592e411895b12c226a48fd872907895876252845aa58318dcb0e49b9830e26e287bc467258226ba7cec0af03793e6e7ce8f9b21ed592625c8624a32b208c0c38637096a4652b23d0971e62079c7ef55eb855257aab12c4bf2c4959063008bec8e2700e401a82d688371e0420d8712a8135024b2086baac8b10dcb2053398fde4ce2b09d5872c25590e2af845eac83129c22d563f8aa612fc27e563d804e06b2b1dc1170359093e3f1824e9da343d426c8ed0a2af1d648ab56398d22309ab0cc6372c314dae3f8936aac6f224c35e5635900a49427a1d05d1e8607347f45195a32a5872b19c60117f558c682f901903ba3f327e9c75513313c9e79381e71fa543c6087957289a310d42684f9da1ee165c2cd90f09e933cb47ed81e721253bfe77f8f489f373e6c2ca8f9c9e9341b47e781e71e453bfe7a48ff303aa3bfab17c0b7038158b67af8f7d03ce3baab15ceaf1cda079c74356298ae6192425c8626ac4f075477e56258aa614e2897c7e3225d588e6148c130dd2307ab10c6ef184513d627684f50e8d587e46e836cac331f6c22396192c3b15cc25a8624ac2b18dcb0a561b914e25cab0cd4470d514b4625f91cc86c715cc3ed868f088e18dc1b150c98e5e401639d84f686d310d42304363896a4014864862506d20d8c9685617894a117ab0ac7db0e961bbc2b98447096a1a94a238624ac2709241a8512f8eba1ae489786baac230924015557f881e55fab01d5ff2c06116ab07c43508b545ce20a9172ac1b071482e560b82fe04dab04c04d08ee00aa970c61d28e64b82b03c17b02b1508e13c9422a6ff201c9bf4c118dda304287bd0f71f3e16648795605a8da1c6435c5603abfe020425382510d7558064108573134d46ee33391baa25f092489755ff8d8251b41284411862a10441eb51cd8f064732afec29d09421c6a980c2a9260157ee0bc8158a2e70ac48b955f9820e0562afbc307030e15d48a09320a4af198492b55f5816e06f22dec2af04e608a2294d3fb223212842de85290c6557ce32e95f1abda520431786310b1e57be267802aabdb1634266862cabd709141144a598d3229648d2514b8aca452aaf4c4cd099e5204015812d0375579e3e7862c85570aac16c53798faa2fa25ccc8231731104e9bc873d08255796153875b0e8d578e88c93fb2bc3128423d55df8aa6577625f92f2a8ab161ca2a55db8ec20b72906c569241957662048426a8670c141ed9432abaf1f7447b88f52492234c353881706592f5e3778bd68277010409d550382d6540a2efc0110bbd56660b5959885e7074c179550989525422a74c17329d1548e0b29522aaef126cabb54e3850a538aa87c17d2a1d52d639894b4a9a705aca6953e5893a4f92a0fc16d283d4b0632492c0a6771ff499d5347903e4d1a94ac82925294a5e0269296932f1d344cb44e5896a1392ad1c4992b4554de0809536aab30a14aac54f9811a53e29f3c4a327cd4e363fe938c872300dc1c848fb8c9623ea89dc5732275) (ReplayFast.packedGroup 6 0x190c5fb8479268158de4208c04845b0fb41f583bf07b21f5c1fa87f1045a58dc990944f030a2c7cb809739159558de1ec83bf045a15643eb83f50fe20c1c41188f523f6274493c857313521c84417863f0d0d49e647a88d30ab22d1c58f839b065a08dc93c8bfc845b1f5c1fa87f1060e08b4a2791932d2a2c7c58b87252c02191cb7c422d8fae164c1fa87f1060e208c47a91fb11a62744116857313524d9c3478721105e18fc323920b2e7e2cf45e38bc307360cb4381972d0eae08acb1b422da3f6274447a88df11a623dc3eb83f50fe20c1c5a38bbd163e0e6c197832d0ede4cf41b6836b04fe08b4417863f0c9a5cfc4cf8b9f111e5c1445e97278d220982944c76f0c8e20ba1dfc3bf25125d6cb93576790822fdc5e497658ede1934417575b87da0efc2c984eaae272f0cb778bc6a5130efc2c9928907da13ae32e81950c621a1434396df09d605fc0dc528987da0efc3eb83d907ea1fc49449749139225043f89283105e1dbc5dc971315bd5d262ac93538cb21a1a944c3f5060e23ccb56944f0ae22c6a1dfd6c726a61f5c1ec83f5060e0d6c1df80138eee195c2c3862d28b21a1434387350e8a4a1ca6e86150c2e15ac92582ef052e004c94488050bf95cdea7987970e1648321dfc77528aa195c28184c90ab244a493397030f3a14cc0c287570dca11941df88f7249226144ce8bab13aa5cda9a9c6570b0e0f641fa87f1060e0facb63862d28b21a1c3a2873b030a4a1c1df82ef11ea096c46f836b10824d4ab8ad42f2da75d4c2154245ae2a0914bad97650b2610acba8853f0ab2158cbb0867f0cba10ac1ca83f5060e207c3f887d725065d9cba48aeb15be2b642b8876f096224a441780bb1396237cb69965506d60f6c57e825b22a62b2aba4c77708560e541fa83070fe25d245ce8bb9267a12c449489cb139202ec46f88f306d650cc12d8b1b2ed30a9c177576795a25d245a157658b265c9cbb1c65d032a5b7c342817f03755d86b6f81810d095d7e39a873b0f2d5d6eb8a82452eb55d76402877d0dbd5d6e1ad842b2ea650bcbacc65722361a1439a954b24955d4e03c8077076d09161229752aeaf1e74baad5430d115c9e4209726aea75764420972708560ed41d9859324c65d449068a7d2e9227b2ba8c79d2a861a2aba7c75923a95c9e1fa8307103e1fc43eb8aff17ee19442b897131282250cb9356df8d0a57143434245ae2a2104122542fa8aa195c89686850d0e18542b6534f93aa50bc40e42458b26091293cc75723a90916aec94550cae161c41396df225a516488d95ed0d0a1a1c21581990e6a1d1439d873f048a185c27583b32476070441f803706720d2c906934f16562eb457f8bc924f25c92ba1c2a70e261d6c3bb91d524960b6491d9742ae9b1b943ce5715ae2a2e02ba1c29b24195c56ba19714ae970424b055715968e210460287d70fe20e6c1fa83070eee5764577974b163e1d6c153926705ba2ef49d7933d05de272c12d9714ae970fd4183943307b623d48fd88d313a20cb499e8237177a2ff4ba3c75724cd5d0e4208c052e862fb4ba3974987ea0c1c3f881412e265cbe2158949072a5cbaba1d7432e8f576457757458c2e053409883b503055d0e5478a8d08560e541da83b3241a1ddc8ea879d0dca53cc58f87f10fae1d5c3ac8bfd173e1a3c4ea972524922ef44dd865f103a5d062ff8688ae7f158c34356778d1e111cb3b573d88120822122c7350e8a52ec39d93f924760914af4534d8cbe4d32b9dc0b1032206f2b99c0b1098a13f2260c75d09825ccc0155739881246eab9bcc0f2e062f0ab9ac8050bed584e0bb815a88a31f8ca16875d09fa13dc05884512c2600aab99c45109ed4dee1cd937aae331f5c3479718ae631d5c41fc7e3107d5cbe472836ca8a31df4a28572d8ee2201438186dcacb70c1c1e2549d860e20840c3964b2cb6527210ac6930d2a08546b9572b912e084ab94c75b0f2d5c9e4e59707134d5c963b7933d2e0a2732b77c7712ddd5c8eb25967eae4319144d2571f826e01f412a571d8e760bbab53c15f23825a9ab8dd6090dc5593e3eb964e88e711cc21e569b8eae1c0cb4d5719ac3650c2b8bc7070e0a020a9a7c587269d524614c959329215c5646f836aad375a6c37057138ca24e32b81c5870cd65c0c894421590962274109c21300ae0852b88c75724955c3e381924aae1b04440af570b85d60a5c95d5179832a45e2b84c17902b55bbe3ab96eeae0f1c84417549da93a0f12b82c82305463f4e2588fd2a5671f5c9595703900a11e4a2d94dd0bf95c0632589a587e60c1c4118573030e592c313883d8e561c9c8a089a48cf71dfc33d883cac970fcc18381872c955bfe3a988a4ad2f201cb4b56fd872a10a2a52c305054608dc1e194a506655bee1fb9432adf32724417438d880a0e32b7bc81f0d221daca2456f587865bce4788972ade30c341d5838a88270f8c20956ef8e061e5ab76c3b108515bae1f68426add3035410656e790962272b72c73d05b95b8e3ab86b8adc309cc1c555efabda57bc31656df833a133c31a56dd8dd2268ab36c6912cd95b6e374936cadb30facb6bc3ab08495b560cf9384a8ff0a34a3f56d38fae15c430087ef1c3626a2b68c2a728455b3e3a58998ad9b06ec0e080910359459e3dc869722ce0d42b65c803080e494ab33c3172ccd5b269d782eead8f)) (q (ReplayFast.packedGroup 6 0x2bfc5578ab307ea0c1c89f8bc9267a272c4e488df11e644f459592af0cae2fdc0a0836d072a10aa957d13f0b021a1434395f10c5a12a41548735243a15b2122c1030fe20ee43eb970104892c1e420822d02060fd43f88307160e0ae4957936510822eb40819763180a12d45588aad07ea1fc4183882317924a2432389cb1392234c46f894323564bf43318bf70aea189c0c2818b031206ec08d813516a20e6c3ec936b06620dac34786930d2a09fcb28823aa5fb2eb425a929b0d0a1a1c5fb85ff095215d48ed856d0c4e04e40788185040d4abe18387f107ea040c420822d160e5d8c6028bad17ce15cc31b87a326ca2f2258cd2af105d2c1ebb18c05175a2abc4118b2b16322f9c89e91fb13a24a245e4866725361a1c5fb855b160e4a343ec813516a144f61519433078a2d440c2913296331f5c2b996110c6e06143d1973917911e8e9448647227908b6081835b045a1d6c21592672ef61ddc153974305ba0b641da93af05de0d64b77914c877f18dc530422d8f46040c1dc835b2ef608b41df855924c61a2c30c842b03021dd4933879d0e6a1cdc14e954b247604d404196cd019e0094ad394d505dd0efe116810308560efc32f85592ea10efe2ac8b172ead08b61ad810310565dec21583950f4608b41fa8307077e4bf433e926324f21844ba9868b251a15a40998b18a5fb10ac34386850ad215ac0c08b1988561ddc58c9691037a457c9f480b901260bba58cc18525420f1415082a305de27dc8af43bf87ea1fc4b8383bf0fae5c0456f8ad92512191c9574b178ab21a2421592670f3a1cd497e47a38206209c21587a30eb60a9cba1924b05b20ed40c0817d29361a140dd862b2bc91e8e1ad810307725d8c21583950c3e0914ba4822d0fe20efc2c0975b0f4606140de81bb0c6604d4267975301711e8e215839507ea0c1c1e28725054620bc4fb89fb159659c44e5873511be446c1b6814116350efe1fa83072eee2b9c5cd8bb51632272cb92943311be1a3c3488b3f06d62f745f1825b0fc61dc4b4d422d82060fd43f8830710460ee41ad88f511be5de4116875b0856499c1ca9491077e0db409c87a324f2184494d83b70cc604ccb668027177d1e8e8fd89d107ea1fc4b7c97070d1e1a449449712845b5de447a88df02060fd43f8830706b65dec215839506da08b42ac8b170d0e1a2c31f865f0bfe5a743d18185037604d4aa5879c8f4747ec4e8882f0e4623e442988f512ee189c3d1974d10395a76577814117d92c5ebbd822d0ab25de447a830710465c1c58b818715ce1f5c2b9969d0ff61a3c57e944d15ed2c5e47c885307ea1fc49278b1717a2503632f8686962f1fc43eb970125822b62116d77923f627441fa87f1060e2c5c11696f92e0e5ddc3d092892e022b7a116c823077e47ec4e89279045a0f6cbb552fda5fa0a74a06577b82065762bbcd1fb13a223d446f810307ea1fc418383b906b6187c122976308560e541b697492eee5d6c417876f15be05045dc92792eb159c68ea924b0ad215ac14e9670aeef2b9c99e8bb4aec7065432e96c713e25d8abbac8410fe247ec92789d117ee4a245e4934d183e1dac417864b082a2bfabb9c43f0b755dc61da842aaedf0ed4906574f8c22496ab83c103077209145ea56f987ea1fc447a91fb13a25a745ea928917695a7608187f1060e208c1dc87d7048a15cc4d4536581aa10243c19364abef19445f65329881210a24cec465133949e62bf86112635040e1f58102a49f47ec4e888f910a615d4321882f0e46189a8c9c0bb05dd2cf62b1974e962f2c7c9448b168aef17dc4029182877f47ec4e888f5241615dc41787d50ed61dbcb89410390825be41ec83f50fe20c1c411810316a21f641df913f180a0fb4595944f160e2fdc308865f0d092c1e8fd89d111ea15d4321970713510efe42083d907ea1fc45e4876f07da2caca2791fb13a24a24417975b1809040eb7c83bf020527e63bb82ee82070f641fa87f11046040c3ba913f0ab253cc5838b1f0fb21a2c34386110cce2c6c56588fb0e4257da081c3ed020527d6b4e93de8afb10241764577a41620bc390876f13522ef42ba8bb8854b15fc30885f50bee1ed440291830b7108b659e9289168d040e11683d907ea1fc418389f913ea2c1c58b839b0fb2040c58f92891396272446988df11e65ab4197832d06da0dac990857d0af64f7c10d818b2d39040e58b876f13ea27e41fa83072eb620bc4e589c911a6237c47996ad065e0cb41b6836b2642464c08193df04360614152887b28b221142bb8b1a877f5be41ec944f23f6274447a897712860ae41fa87f1060e208cbb5913f0ab21a1c345863f0cbe199c2ff882f0e424ca41cd87d9077e20744d492790dca15d49278bf0a6532b445a19329168d5dae8fd89d12ed620bc31f975b0d0a5db6308920aaed71dac3b78b3d178e0efcb778bc2aeb718fc34289f10c22065494156f987d608b4b7c83ed16315be611683d907ea0c1ca27884117ce47ec4e888f511be234c3f88b3f07361f6419783bf06da03e40b193df17ba21ec3ab88872df2499c5da56f9aeca4cf40a256378dda26ba9a0c53f0f354bbe481881525dd0efe11b87532bad08b61f5822d077e0f641f687d707ea1fc418388232c6e15ccb56884111ba27245a88b2b073650cc1b588f52512096c4d4936717921c8460f882f0ef6) (q (ReplayFast.packedGroup 6 0x6140c581892e72082c1048bcd0196150c3b494490d221a4c34a8c27108a225c1098d5b1ad6505c2b684ab2eb940161f695d89687040c5ac810316852ee61f8842696872c14370c3eb2bb10dc6331868485ef2ee437082f706e20e6c3f8830724ae2d0c1f992470c7e196c5f6969d0ae25b1499d4b4397721b8417b8aef0cb62d0a5dccb3d0ae6187c37082f70fae1fc4183925717725c849a88b430cca2b7c25c876910464cc48a38acb0ffe0a8c3a78afd0d2251225a1d24705ed26d63ff96568dc3447c17b439d8c9e0e7217bc3710736040c18382f70dc2302c58283f313692d063f888f512ee2074372924a936b1fc4a2a8bfb2ba615c40a08bcd06da193c471894726711b8617b81032c922c1217bc2f70206598460542f790460dc43f8857303860e6c18f87d70b26040c18392550c7e198c3338bfb179a180425c92630ed22d045a183ed16660a8c3a794490d1e1a446e88c1b184e1d743be82f7136a1874a3984a5095a1b8418d86bc936b0fc40c0842885ef1da425c868b1ade14fc1098ddf112e0bdc3c59229103a26ec4da89272356144ca66862696872d040818667179a1da43318bfb0c021f5cbad8b431c352d060818667179a1da43318bfb0c020dc41cd87d70b260f641ed8b412eb62ccc802962f02fa37ea931c103167a30aa92ac57306e20e6c3eb859302065cfc34286871856154c2b2855f179a12e43b492552ec22fec3208e052eb549560818ac9158a0dc43eb85930fe20c1c411861701062d045a183ed16660a8c3a794490d1e1a4460d8c270e0e45fe137975c9ba35ab44da881d0f16372420f8dd096870dc41cd831f0fae0d6cbad8df12a9638843c58dcc96830c7c1ec83db166657d4b17818f026d259e3bb92549293158c3cd46b992b625844d491fb0e520f0a228c4a50c390dc6228837115a2040c5ac87d70fe2495c5a197212f0e2d1a228d11f06e25e4a1cec3f30fae1fc4b6143718d722d041f584d30fae1fc4183882308a2495cbc292470ae2180431f86650cb6498c8bf863b15de5a744b383f3271a22e44a08949134e2394348869506e20db41ce8260a2ff15c41f5830710460ee44d28adf22fe24144a385cd08ce59469728afca2ff27b4412868f0d221a3457b8afd0eba1de43ff917f0162027c0de517f8fc658ec8bf445187d61f5c2c981030fe20c1c411835b158a2b2458283f32c92302c26194552d4e5e04bc2863f0ae218040a0938d128225244d388e50d1e345c1b68c1b0cfe0e5422856498fae040c3f889a52e4618fc9588bcca6a3187cbc7864515fd2d061f5859326a2447c5a053518ac659425a0c1032cc2302c2b98ac9158a0facb9d87d70fe230ac5a0863f0cc6199cbc28bcd0c0212e43b4975b0d1e1a4460d8c2722fe06140fd818f0c4e1094897895b072a1b94b57517f837a06ec05a8131025a5c4a5a0c10315922b141f585930d0e2d04ba2978a959f05fc34246b9959e5e4c35c8acf959e18042b885bf0fae1fc4183882306b6447c923863f0cca196c8bf969d267225044d38e57263e346a8bfc5710fae1fc41838823293a2b7cb47895b12c224e4b2a89a923f6593c57e87291ae648048bf83f107892d169a8836c8d732b3c2b885bf0fae164c08187f1060e208c1ad86b918165984b538b050282346c48289472f022c1e31f933a8d7318042b885bf0fae164c08187f1060e527458283eb0d72158c583973e8d730fac2b885bf0b2630ac5a08667179a5a3cb24895b0d1e395c49c8c1b200a16743f1875d0c3a10fc25686b896830facbb09788959f5e340819795168a1f5c3f8911f16822b3c2b9949caf2b495cbc9c10316b15e4614d834eaf1f2bfc4d28c04af1b5e34bc2c7d702061fc45fd911f2f0a491abc6d25707d651543eb81030fe22b145648c0b0ae6527458286632e8a1a1cbc5d14b07665e262048424a23f19a488f4b4196825e1e32d9246af0b196c5dc578387b62cca5dccbed15d65c8c4d28bb90c7e4ac2bc0c3eb2ec210aa583cb070d155dee03f977aaeff15ccb478625030a5ce45e6577187d65dc2bbec0d5034d5dee03b856caef30a8c901577792de2132bbac4e10a7e1a22a4ec3f329395dae2a18d6a9af32114b958d78aeb7040c3f883071046240c95793311665592625c87690ae6208c4d48903255e256c599975b2c915d9e0ca8206a8971984a25575b830a57d2b91c5732e455d5e24c885cae9b10cc22e536991e646ac9b454798fc251e2b92c75b24955c5e94382f0ae275c5c897494b82d2252a8d7c7e10b7616dc22b91aea64f1a4c99357078b6e16ec30c845ca6d34da431356f9843e5692b4dc65725354aae9559402ace31d6c93356518d0e1a2c3318b07960e401430e536b8cb218d297ec5ff0d094abe41182a30e9e266289ec559048b199c343422d894a16ea081c84102060fd4183822d255e5dec57f824517ce4bf460281872eea44f297ec841255e5dec57f824517ce08b408183f50fe20c1cae994552ece2724479913da27a4cc459552af967a08b2802c18102fe10940fd81ba960f1d642b184ad094a401492a422d9082040c1fa87f1060e0d6c1168bad160e2bfc1228be7255e301425a864b139e061c313856f0aea2fdc93c861125362d44345865f073614fc5e4876f251227344e5892711be14441b6842b08ca04e4ba985f90ada1ed425185b2a55f) (ReplayFast.packedGroup 6 0x50543b5876727d630720ccc7e517d250546148bcb03320d2e9a18b8c833312e43b48bdd0d1e0664580967f12ba273c9578b6d07d22cba0cccbdd0d1e1d2c25c8769069625749578199165d0d2e25c86470ae6207c5ee868f131e189c5d7818507d62f7c0dd89990696273421283f1080a4a243fb8b6ca9f3101cb6c50f78ff243daa4ec6e722115056a0a8c2ca86315ccb31434588120d14aec542f8f7659d2a0ac7b5228d501e3bb89d2a7d70eac201938d8f7a1ed4b325389a6fe51d488c537987d610aa31ac4052db10f461ef83d0833f1ef43dd83e5033e0f543a28634a6db100cb6c4345868a10a21c6c3ab07190fa620183ab07d2108a9abc84118252f769b687e3182e1f945ee87bd07d6100c9ab536d8fc6305c3f28bdd0f7a0facb6c935796ce032c97a8b8297cb59ac5b64bdf85464cc45974bd98ae21fd418389a697af2f645f286e917bd2e5e5eb8b96a6a31bb43738c16a677525c3805339931e511c4c8530f8ac64c3a996c49f08fd48763ad921ca64f027cb1d5301821e4bbe04b81aca55704cc2da52638ac613e2930c4ab2a694956264977ca4331604b3a51f78fc21aea5a3c757097e11645a3467782aa19dc06a91ed883208328edc6e512ed2686308857f1341473e13f9218a2cf222c45c9406a2af021c0604eff89a6224a6e8c43f0b6935ae25f8b478aaa13da1e9c2b103260f4a5a2c94b000221724a4c75912912d0e07c93c2968309fc9f54b1d8ea65b6a583c7cd22cd27ae41491ce93cf1f6c9ab49d58eba59a24e9c82722ad270e06f94f893771f8495549b38fea5d924d2c4032da126463ed938889f71d6427d49778fb62752339c6732cf5210e3ed9378907f1d4c9b647fb895a4b1237cc2232a251b863de91ec8c470a14a0a44eb87665e42221c3ed08550e7603c871a85ef1d4c9b6823724c108560b593c283330fa4aec413f88561e6c1d9976e80275d2400940cb827e5e1c065813f24ae2fb488f8aef2d3a06641ca839b08164cb45a3419987e615c43eb87f1060e08541b6869111c630044a38b0725ed04fe08180cb1816164c09f9749179a06641ec83ed05ee2fec275839d16090bde081819907da2ccc15183d90886306c09f875705ee2d641cd80cb18161f5cb638657160a1a148fb85ff1681066609f810305ee2d641cd84431836032c60587d70fe20d6cbb18b0508560fccbac8bfb042a5bbcb1c413f82060bdc5ac839b0196302c3eb85930fe20c1c1ad8c2b0c460f641f6819917f613ac2b88601160a04fc1f98dd083335b1c88d9459285e195c582819900ee5d4c3438157250e3bfa311c10305ee2d641cd80cb18161f5c3f8830706b65d8c58283f32e2a2fec2b88141042a0db439488dd11c623cc4a383c526760614327967c85ef040c2218c1b0196302c17b8ac90b261fc418383eb2ec62c141f9862317f65e042b881410c7e5cbc99d4623a236516439a84cf099a066441f444382060bdc5d987d7060e110c5ac839b0c460f641f68b33046e49849c446238206208c18387f105ee2ecc0658c0b08862d641cd862318561a3c3eb835b2ec62c1421583f3042a5d645fd46238fae1bbca189719249215c44dd8bfb103a195c97e44438d1e040c0658c0b05ee2ecc5648ac50fae1fc418383eb2ec62c141f9844308565dc41ca83b3042a48345fd84e58cae1a1a221c3eb15922b144118c2b28625c644b9857111e22fec88d94590e6a57a40c29301078a0a8c5994215860e208c2b88141168904fe1f981030fe20c1c41196ad1352237447a836d23ee05041518b1c8197032c09f87730f0a15cc17b87d702061fc4a2591f91086264445082150c6e527410987f10fae15cc17b944b0ee647e410a8637060e208c923863f131e256c6b989a8842b2e74b908ad8827f040c3f8857305ee2ecc31b87d7293a2c1409f839b0dc22d6209fc4430196040c41183070fe215cc17b8bb30c6e04fc60d87570fae08541f896eb1666492c15187552dde499c3728c27179a2074b5989b2842b040c41183070fe215cc17b8bb30c6e04fc60d8757042a2fec272970f184d139608187f10fae15cc17b8bb30c6e527458284b5060e208c3fd895b2efd08563c281031086274c41183070fe215cc17b8bb30c6e04fc60d87d715862b1c2df82152dde309c3489653120a237449e836d02c6167a221c1030fe215cc17b8bb30c6e1f5ca4e8b050bfe18041b88bfa842b221c2b98637293a0c1cb08818b031205141b688dd264e580209fc7d70d1e59dc223875125dd032e3eb87f10196269431f924702060bdc06587f10fae0fcc18381872c222eca065c0cb0ae60bdc3eb87f1060e208c88f8ad915fe279c4f58637096a1d3492b8aeb0c02491c31f86650c462b7c4ae895b0a861da449389431352139428991db010e04fc10a40cb8ae60bdc3eb81030fe20c1c4118ac7158630ac5828bb30c6e12d43a68b430736032c31f86630cce263c5fd8bcd12ba256c30085430ed2249c49c8977135244ec27285132c9e207434986950886021c06d811f023a1be44e140cb9686040c61582f717662c1418380cb17f635ac59982a307b6480c0c284b50c6e1024bbf9739041625745e680bb124e150c3b486410a2535ae08190051609032e5a1839b063e040c61582f717661d3425a8b0515862b1c2b987d70fe20c1c4118409200a2ccc15183db2406))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac0818b8880270d14009413f880a5b5a009c1990026210409f9343171104fe0cc80130f562f749a1813f17020f0459e8b70827f4d0c0098a1314221f9409f865726f20ecc1da920d2ea104fe0099343142628443dd83eb0c5a1cd439d813e8783263c967895d102a49244bb40138332040c3d587eb17ba1ed40098ad308064facb788afd04b61ba43b586cd130225d4959884115b22cf457f40138332040c5ee83eb00261b94377842b07560ecc1da8a0b14122dac906879c80270fac0cc87ab07ee004c3f58bdd0fa61f8c3a8844712ee25cc4bd89c511e2248449e882f0e4a1c8c1e083bd030a1ec40dd81bd0236028c2d084e3133317fc95c47e38332040c420936d16ba2cf45b5434b82e208648ef83a0802706643d587e30c0217fc4d4899907b206640818bdd0d1e4de41a5822f07560ecc4f38b0916c6273c3a882a300261dbc8ca8b64939f282c504977116c62d7c906925a8fc706644d48bdd0fc61f4c57d89490ee2274c58b89ce95f72bec58bc39526f12bee0cc87ab13522f743f181030fd61f4c3da89cf13a61dc4b438afb26f11c4e3b8875b0e265cda57dc3ab07660ed45048b5d241a1e74372934e93cf4db45ae49d38332040c9b68b68939f1fac374876b103a4e6441749a997ba06643f181030f6a21045b589a9139a26144e78c1f2dba096c20196f0939f0664420810327d62daa4d4c1990fd620bc3b593eb183d26660cc810326da2b4a3f1c3d902060fc41fb96d715a51eae9a181990fca2dec081936d16c118be4208be68b474d0c56a44e787d62c5a25bc40508510d2e3f187bb0f721edc3da875b0e2610ac1a483b3076a0d2cac9920d0ad21e5cb438716896717fc345422f8ac61a2a0ccc22f185a1ed40cc8af1160106661178c2d0fca2fa40cc87d309662e3425b8c0728964d6c5fc8b6d0ffa5c8225bc199045e30b43da91d3045e196c61644b3845e30b43da91b087a71c5c3ce43a38ae6111c31b85a286971d6cac9879a845f066459e834b0fca2fa45ee8baf0c5e1eac58089cf179608bc32586510617301c8968bf8845f2f743f28be906962ebc31787ab1602273c5e58751088e0f4c5c68199103e2af455c87850fa61eec3dc87b709ce301c26495e5165e26a461187f30ed620bc4cc89cd1396272425b84b3249223cc3548977051608bc4e9912d17f215c4b2a830b108e239c4f38b6d063e0f0415e83a308060eac86549d38ed61fcc41789c911e60c1c9a383c50ae206148948bf893532f743f28be906962ebc31787ab1602273c5e583d3171a207c0cc868f0fa61ed44e9924912ee1b949fd937113522db45fc8bd911b9274e5ee87e517d20d2c5d7862f0f562c044e78bcb07a62e3434787d327d6274a4f3c18526d5274e40f8b6d2e061fdc1838bf90ae2240a4d4d3fb26e249445b68bf904b64caa4ccc751103e1a3c42a899912e627344bb91431351273e3a8881f0d1e1dbc258865310aa26644b989cd12ee4cf44d4c82f0dca2db43f993fb18451eae3d589a91796191c3268c072d8e2fe24d4c7ab0c7e2f745d787510fca2fa41e98b8d069606643e980d50ce6301c2b984b50c862fe433b855916da14d43fb830708f25bdc61147ab975e2f743f28be906962af455c81990f0a1f4c3dd84e72cea301a339c5590ce51a2640f876f0962266447b89cd0f560ef2317c3d3171a0fc41fa96d916d90f4e1a587e503322f743e983d30c5e4c14603462f97d22ebc55e8ab90f0a139c3258b0107cb0f948b944e7896a18dc2b98751088e207c3479339131e4b3c4ae895b2492247c4cc893912ee139c270876b0b460a2c24b80e702de4cea1e9c2b103321ddc3f28be90f721edc98c89d31796301c3b784b90ae60f4a1a5c7e517d20a84392872b0696301c2b9862f165e0a8c5c683d387ca4bec1e992c32afe0fc4580818516da192c31387f72b9d18be1f781990eb61f945f4834b180e1c7c1508bdd05b20b7411580a307d247145d743e9888e510c4c8434b86962e341f2834b171a1ef415092ec86971cac38f82a10fca2fa40cc8bdd0f721edc1518b2f0eee1d6c8ac95e5175e111c1a593f905ba08ac05189e712f624849a084e286970a8c1f78b2e83334db40cc8c070f7659d43f2941517d22f746148199180e0d2c5fc9455175e2db458083e9225a2f2a1f4c7670a8612c4329933d139a492449389770a221b94373846507d10d2ea0a8b6d0fee066460387e517d2207c5ee868f0fa615c44e78bcb0c5e1974580933d139626a4183834a8c5f1f94a0a8be917ba066460387e30f764bfc5d7844715f61a243174afb833250bc60349cf8332301c3dd912a8d1316fc5b68b01238219440a0900708c6128c25286888d4f1b9c57d43e9a8a2308a0ccc7d30fca2f74a0a819907d20d2c40f868f0d4e2fa46148b6d0ae61d9c3fb83f5060e26a445389cb12e620bc3218bf9269a4dc48ed8bae8d4f207c3478be918522db461185730fee0c1c3739701114e2c044b98977139d0fa60cc941517ba1f943e987bd0f760fa455f8abb17d230a43a583ab26862e349f58c230dce1fcc5ef8b010c960fdc47d8b19105e0f645d789cd097e154c92489850d4e1a948d486cb045610fc12d8465069e47a427c843d025a1cdc05895f897bf1fcc5ee87e517d21ef43da8405071a5bc45fc825b0c8646a44c091ab131e273e20a8bae87d3) (ReplayFast.packedGroup 6 0x266c3a0873129920b72678cd2d19e20d8469a54c98f9a274c3dc94c8ab1f0c9434c914d0e721d0402382eeaaf31a646135487a572369e68483611b610f961f28bea93375a3cb2495791c461cc44cd87390f2e37bca4383b31b4e30ac398874105b252a416e83b303021efc3e586970f72522c254867f2b1e573c2dd92f12ec1369e34b869d04a6369c15e8b32a90f5924abc968f0e621d0434b94871b4e0b64b1d5579ac921cc4ab1d24b0349266e1928c212cae59243dc967b034a558c3e587410d2e1a6c2d9868b0b6e4c6c25194a916b211746d3899b2af1558eb24967b034a558c721957d09461a2aab1d6492cf6069472e9563295233b42cc8beaaac75a3cab1967d2d1f0c9461096578e721d04b2b567dac9259ec0d28da71c462ccc15e8deeacf7592459656698cc64ae2608d6691ad1069660881a4acef12342458e5cacdf0afc4df56699aaa1b246c056638926126471b5189984a0f3a610c6990d3a462260ac47d1c61069634b8c150d3230843748c28834306840d291a4acaf107c176419b8e821f340cd56118e721d04398961105dd592634c86970e220a74b245653907e5bcca19564f853a2d5aa0acc7309b638ca192d285282a0a7419296498e622d5c8ea563baaf22d62b1cc6970d320a742538716ac2303c43cd560198ba356415f8d508337066c1ea55f985120a346c455e9851a03a417f55cf80721d0439882dd049603cc04155a989e21172ac9c6990d36178423f54b58b5a53b2a0ac325165b1ce43988796960f07f49484325965a3044ac994151c162c1c18f87bf0f9a1a5c201838b06b2369cabc832507da388a583c6970d321c445838e2d87d62d62583d5930f9a1ee45ac8351160e092c3a093731722388cac993ad296a35341dd84031c5950be083808f23492c1eac987cd0f7e2c1ca17559387562d645968c110d321a5c38883ab2b260fb4a438da70d2e55e2ac9c6990d2e1c445968c110756521c6d395632af3306c11b8b32aac71d0439882d8aa6b566c053553180620a2491e51598e7e1cc48ac51f18d3a1a6c8f854e583fe53921a5c0e90695544e077808298231a6460851f1a90247c2a76c4a52af930960d8812f036a4a42608cc110dde1b9c6124c118d2e1a646088c18a7f30e0c1784b8b860a1f74151823724fe49bc1964b53800e5752596c697182a1a6461087410e621a745969373171610ac1d783ab16a609549fc54c9a85a02bc8d24b53872a0eac6148b530faa1ba41ed830505ed512e33f853c965b1a6434b87110d2e305434c8c21250a0eac614948716a61ba46d3823707da2cb2a21c10f299150be201838aa82b1a5c34c8710a7f30b645965285880610a28f5c80923d646fc9c282b10eee0bb4942826d2b5a4a848ea879d00f6502a5abc4ab21952d3e5ab8b4d0dd22d3a9f5c7370e7a1e5a9ccc0e326d705ac107462f8c5e2fa2942c7772509483e254920ea69f413c82e82bf1d594d3639795a88823064c2085135acce44d29a3c7b50f764bc29a0c72f2a614cee400858725e11dfe264877ea66b01a4036861ca65f1de43ff9686a1130734844850921194cae8e691df2ef94c663329236a5f7127ca3b85e1004e11ea092c125001608f2978c049009a17f2522ca45148600aa976c55309f14a9e95380c2897712ec313516f893a45bc2b685170e8d4b661b08262a573041c99a43d1809a558a187c30f07a148ce1469232a3d70c5413c938526fe47ac1c5817929d9496e1c581f3071d493e330883a93ab0fcc995477f8efe14f2392d5e30fc227521e2c6430aea493c9b483c513921c9441751df893a11fa8edc40b0851474e3fa8651105d1b3e3fc86cea39f1fcc41751b184ee57328d4d433224a26ca8cac57325e145ce34796cea2b302c427f50ff87d644ca396c72d251119ee206867aa1971a6434b8716983b492441f4bdf8d1e208c15196fe88731b8c36f84392bc12f7614e83b697b30a6c12946cf8eda1b3a5e7c19312bd2bee048802a95cb209cb374ae388060bb24f3c76d08ce1a4445191212332248ca3089ae93a7004c01c803706a90e36186838c939f1db4abc49c596d6032c5c449a98086473a222c4450dea1a923f2c6e9135d06662ba81870c4d004e3da91470fca004c0cc8bea8fc718fcba04199802606649a187e2933b1d6c99747e39722032c9b68b6e8fa71d1427b47b18fde4b622d1c4c30eb2158c27b43e59722032c5b7419f880e4802009c1990b46004c329819f0fa60f9426487b08fa721045e447b1802618fc3dd862d07c91eae41690fe833f067c0cc80130b46194c0e183e50c7e1eec31687770e6a1d142648b7702062d7c8ea84032e2d067e009863f033e0f922d1c3e50f7659d42d143c187822e1a2d1d36d0b4606621f2c3e50f564db40cc80130c96168e56981030b451eae9b681992686139e5c0810316c90f960cc80130f56191c1f281030c7e21043d887d316be139c5b547d38f7a0e323d8c19900261eac32183e5020618d45b147ab83320f94081863516c90f961f2934317010f961f281990f56004c32186470ae618fc5ee87d30f761ed45bb8b7f082a2dc431b87b1170e1ba4959921312e617fc4bf899d0be51ec63e987bb26e2516c37285ff2425033e06785348e471c8c572864315c51c8e3258651179d0b1616380e50589138e5bb810316bd0f060818b68868b)) (q (ReplayFast.packedGroup 6 0x1a2c6eb8d3f01fe34e41ee8d0f0202365c0a2888f910e5caa1eec7cd1bae1d0407e8cdb01fe06d41ea8e131aca34fc69c87cb0e7e18cc71b81730f7216cc71d80370092041c1e791a5063e02c40478da7194e0374108889911fa223c1008e2707760f72447cd6501ba375c69f80ff1a7238dc0b98211112e48a49d085030d1638fc576850f111d03fe6eb8d6501fa336c01b8c7301c636dc6878107169e03f466d8dd70f721f2c2d98d6518e6038c6db8d0f0e7e1cc427f8d3f0c6603fc71d874117fe1a126dbcdd71a7e1a2c6b28e371b2e54da5ffc3cf03fe4b0c6d340ff9aca31cc0718dd7037a34fc3458e3702e61ee43e585b301fa336c34d81c3039633540e48e3f1a1e389c9e38177020e0f3c0ab9573070638c41a6835b1bee36dc24580ff17fd375e71b8d6502e603f466d8afb036206bc6538e1318e6037416080872b3602926d3cda715ce36c631b8aee9a7303f466d80371a71369e5cf8b71030e2b626cbc5bf0b8e223a6c8c795102a1e246144d3999aa071c6878ca7009250ba69ac0e32a6d34b63df87cb1a27012402685f89a13011c9a54cd581fa336c0e281cd1a7e2bec6534ca3820e4692622c10729c92e3e0b2821095f7011c0d2488f9c62222e34c869b23bd111690f94b685830b046eb42fb8d3a1a6c01a8afa8473022407280a481fb359407e80e91bad03fe1468dd681fb0bec6fb816d04320bec6fb816d005e311434686970d32226444d889d10fa23a4466800b1b2e375c14680fd063e04841d48005102e216c721848522c903f617d8df71bae0a3434b869d04ae0ae417c400b913623a444c88ab10fa05b401782890652567c09083a90742001400580ff01fa1fc43eb885b047208f4453875312e6111217dc2fb1bae35940b592411136222cb278e4288d3140c234488b9bae0a3c6b280e902d6223c017888b10b62e3c66a4c21851e4ff2604c0870149223e0218c09184236da17dc02f05f636dc0218ca31bae0a046b2816b1c661e3c44792b4997f136c0564ca399e238ca17dc88f1c6633c417d488f890a32fa17dc2fb18420dec6878163181200bc42d88cb1946375a17dcd09111e233c6eb82950d2e1a6434e8287051e365c72182530e220ae43c282fa9a1330841bd837706b6343c71394b3039e3592678c0eb1ac9335668786990d36121465f964f1c861234718847d08fe147429085bf1c7e329c0f3899e997f1a5c34c9511295d328e076878f05f932760758210983316fc34c869b0b8a172c71b932d1c61302602180411b6e0dec6874bff8086365ca58821b257d2e3e2429663091a564c7184b85810e1a6434d94fd2a5a38cc281850f15c238c25a7c04925212c86141836104bd2c0e0c891a495f31ce43a093f903412b5e06e80e91939280601b918893374d5c60b4397852e2d5a1b1c6e90dce30a2193c327038a071c646419b9a02041c666415182a20fc40cd4325808e012c17a419b933610a20a8c32516de066c7168150864f33d40ec8c928337066c18f815113361a5c34e83e307da2e1412b8b11046e36341cd8b8e834b00dc34e869b012e0424015419b8e821ce419283b9034a05441f6819b03420bbc34b899b26520d8c91d87310d321c448ea92672c222d5c06b92a100e601f400f815719e2061c193419b933632fc0cd4327a3e20c9a1b1cacd2ca62be2193cb212ca62ffa0d2c7310dca558a0d0c6990d3a0a5c13d419b8d2e1cc49258b8f18322cc40d2965282a355e41938e0f133637cc1b18151034249ac0cd41a1864a266c0d08df306c628040cd41a18f9a1d041ea8df306c61a643dc89d306a20d4c0d0914d290d05464cd8df306c60c943e687b9072e34240a889d306a64ae408381c303fa46946b08ca3010a05c41ccc0dd2d0203020a8c15116b10e5e0a8899b1be60c943e686970d321a743dc83611b6209ec8a6829706a22d3c7114151933637cc1b183250d321a741cb839902a236c413d82e5229a01f414b8ca31b9e3644a618e2315ae34245818d39290631bc15f808728a52c0e34b808d03b252ac373840915f12b5e0838ad682a3266c6f9839b07320c7c19286970d3a0d84684815115ae01f40bb825519a9054618f899b1be61a5c34c869d0d36041c0878cd51a72526c12a8e2301021b2470b847d08fe05448948b031812061c5c74ad782ae070c0f981fd1a72358465180dd0afb5a04a6643638092012c6d3432795922b5c19287390e821f3434b87310d321a7434d8d132976531c97a82d9229a0954177857d010201f404793af00562d64398874129761a5c34d80b708ba0d8c1934cbf8736382a193c32517222c1419392b929910c9e582899b064a1f2c3e6811902ba44a46058187197e0c9c69a4363864a1f2c34b869d0d361ee40c281af298a52042dd927d18362ecc605836317d5344e3e692f519fb2e44bc18b5895af55e44cd87cd0f720d44ac7869d0d2e1ee44cd87cd06a234b4129808117b2573c19286990f72266c3e68351229a0d4c4e987390e821a6c0cd942d234a0bbcbc4809701a64ae456b847d19e233f40e28c1099fb33f469186c91a25573e3dc899b0f9a0d441928699229a0d4c4e987390e825924ae78109234a025c177564993365e222bec7390e8215f2ae7c99b0f9a1ee41a9832525722c144cd83250d321ee43e68351229a274ca64c99b19e2061c8f88c0a9a5b) (ReplayFast.packedGroup 6 0x1a6407e84a3293e04f46068bff294255f42c982fb10da2f1c6428c7b18aa31dc63085c7182b0a2c42e4bc781fa0bec43680ab01ba1a5c34d84a308ba134c01d87390d321a74043956910ce218c42d922904fa4964025827b0056020c06080c9039a57e41bb8d0497871a6407e868b0946527c09e957d0f961ee42db812f02664c6c2c982fb01561a5c34e8bc715f606c45e194c704ad2f1e05580fd05f6128cabe85930f961ee42db8699293e04f46068c1500761a5c5e38bc324ea4a425e3c0ab01c600b434c80fd0946527c09e94a10d2e1a6c22e84d305f600ec34e804701e200ac041808504fa2f1a60acc4d18f6315463b8afb0b8e316407fc1c501fd304607480e318cd2f1e5ff8bc6981b59dc72484991ca12ffe0b981651a312f1e8f08857113a487c10880a718aa071462c4bc390da528465b8cb1192e31346468cab093205cc14580e3170b171c42e4b4f808a010c6dd454b8a96392a093c08100d6049a591c173129705c46fe486d806200b46304869838e15f216dce5d29963942093c03b0f961a5c398869b0f7255f422e85b72e6604bc8d240ff8202252a062c04700761cfc34b87310d3612940c0845d2a2613f2055c0c501fa1f2c34b869b0f72324c02380ff09460bec078957d08ba31742c984d3024e36044368b2305720b6c6b885b715f652a46938d5d011202ac307470190d2254216dcb231b0200ec39c87410e620b6c3804b239b021ce434b87310d3a094c14c87019ab21e5c6ae878b0e0121b607f84a305f621b4b0094b50d2e1a6c22e84d32afa164c62e803b1646220443480ad01ca3562591ccc3008e4f7c67a9443037121b607f81271b021a5c34d84a308ba35c440a856318521e2c6ac40ab81562532093c2fb18ba1a5c34d84a308ba134cabe85931aea1f2c3dc8d5901ca049c59185b715f6349ca5b886d11fe18f25a1c29d22d12c8e17d84a3024e31746ac80e50d2e1a6c22e84d32afa164ca5a964f198635740b680ad10ce21fc094831f29365212093c6970d3a0ae45ec960081ff223c6b6804700761ce439f87310d3a1a6c6c080ff0f2a1e24a5a84a529da330c23084fd0b2603bc047802b01ee049c6ac4701902e30a2093c4d31ada360424b873f0d2e1a64076828f0aa224bc43f8915024e048c9ef816102da33d40418d5d2b260a5414c8c111aa23034380823725e62c8a57cc78929150c9e2909182818b03f419380c490df39542848e50864f1a6428191831ad214242878d6d1af61a5c34d84a308ba134c17d8c5d2ad2219c43f957d0b261f2c3dc8327198616dc0dc93df2a0a33d2193c2fb18ba036c01684a32afa00ec34b869d296a04d46b8848b064e33d4ad9827d04aa3544865828b1b010c9e09a812f026622e462e80db005a02ec34b869d009230948d29291298e0644a62825710de0d6c6a88d8115f235646aa82872ac9031607e86970d321a6c0628d692306126c22e85530d2e1a6c24d845d09a651c434c9183009a02ec39c873f0f961ee46b6853917c235c424a8b430b6e520c1938d2696871cfc39884fc96071a642a9918287ab063c58140c581fa0f54062492d82c62d0a495c8bd10e921de24595a0818b1a5c34d8d6d09460bec22e8c5d09a6021c06d80a7018a218a437c48d117200fc3e587b90bfe568c2db8d5d2952354414595b319ea4ae41ad837b2ab235521eac3d51ae9152e72c85c71a390f56232848901fa0f542a544618f961a5c34d87b908c2117425285b68a97349c2a580e118ba021c26d892d014d152e39f8739017614fc29b80e1007e00ec34b869b035e06946618cf502c603e4525868b094a53b422e85930c3602d49e1827d01050f5639f808d08ca1ce405d853f0a6e122407086970d36152c269845d094e0f54a7d8877126a153c34b869917862f1c3738d8087ab1f2c34d869709a611843dc845d094a16dc036803b07aa30946b043d58f961cfc0c286330e821f341ec83d516ee061c5de454b89120384046854b018a24aa193c0e101761ce439f8699230604f428185390a9617b4495832710dd223e39c86970e621a643cd871085f71a5c34d84a32b510b0672f8e4b0b9634720d2c049021e0bea07fcd811ae235b439c87311b2103f66b280ff1c7e223c69f81a5194e03f466d80dd03aa06c40d78e1318e60b040438b8507bb4ed405240ff81fa336c4478d3f034a329c07f95051aca343c0e681af07b9223e0d28ca701fe2d3c33f8be11aca38cc71881c7111e55825a7c1a5194e03fc34c869b1c7e359434384a9169e140c2878c14969f03740f088fda742223e914972a87bb31cc0d28ca701fe38ec33f8be11c66505471885092761069671d80fd19b6011c0d28d3f07ba223c6878d6502ca335447e8c73282a529a47ec3dd11fa38fc6b2804701fa336c0d28d3f111e343c66a87310e7e13dc3e586331c7600dc3e6869d0d36023c9f4802b258e04bc6d382032dd523f61ee8e3319e2223c6878c19008e03f466d81a51a7e54dc6b2488f87ba38cc02380fd19b603fc71d8037020e31148d28e3f010a023c639941501ce029c43689352a3638c424f959287bb1f2c39f804701fa336c0d286331a7e03fc71d87bf0e7219fc6b288371c7e054431081cb105a389c1ee8d0f03fa2bba1eec0ff1aca011c07e8cdb034a34fc33f8e3f0396040460c888f2a1903fe71b8d6502e6))) (q (q (ReplayFast.packedGroup 6 0xd404791a5033602ac2cd8de4818b1ce4398878b102e1e5c61440ab815624cc0b5802f01fa0344a5a846109a653b42c980c505f63044436887f125e226444d853918ce308463b492f815603f406282fb18222c8a43fc0c501fa0344a5a8b0308c121b605580fd018a0bec608893302d621fc4369525015603f406894b5182224cc0b5846109a653b42c9887d0a7204a4635831f0652526c630486d815603f406894b5018a0bec608893302d6118426994ed0b2621b243fc0ab01fa0344a5a80c505f63044499816b08c2134ca7685932c9e21b664295250a73487c43e8b53014d031607e80d1296a118439f873109fa280444780c50a7239546f7886d051a382a29cc0c50a7221fc148828f1b9514e607e8699092e12345e18e451136013429c918290ff280407e80d1126653b42c9950301550316398888f140203f406894b508c21cfc27e89bf018a21fc436c92f008a122443640c581a203f439c87410d321a7413e8dc7018a3b3413d486d815624cc0b580fd01a253b42c9886d125a35340d28d2290ff26fc5838489008a03440c08731111e280407e94b508c21cfc27e80ab126605ac26994ed0b26129401d80b522be371c436892d10fe34c40d28d00960f26fc06881810e62223c50080fd296a118439f84fd015624cc0b584d329da164c252803b0d3224bc05a915f292a21fc308813d1bb524be49980fd01a253b42c984a5015639445f09593160d21fe01784970f1a1544497887f2a0126fe06881810e62223c07e94b508c21cfc27e94ed094a00ec34c8ddd1caa0a3c05a915f1b7a010c5e3848d137e39125e3c0ab01fa0344a5a8a010e62118439f84fd126605aca76859310da24b46a281a51a292f0e50080ab164724cc0b58218940302ac07580e91bb914e643f873101fa0344a5a84610e7e13f4055893302d653b42c9803b0e722f8429c808f234a03dc091493381fa0344a768699126626fe308813c926703f406894b508c2134c0558ccd01d2337c4df8ce1091228042a88935114224cc467821900ba0bf2500c0fd01a252d43c78ccc937f02ac07e80d1296a3334074846109a61a5c34e82fb18a226fc676964f19a205c410c8899243e02b415c82bf17b2331a4dfc0fd01a252d42308a0119a215944df4a01891a03f406894b5199a0a3c17d8c51005a02ac02280e9140126fe24680fd01a252d4666828f05f63144055804501d21184269803b03022c8c6448047241e0a6466382bf137e06e40b2944319752c8e07e80d1094a060401d915f0e721d048c94b079cce54ec6914afb81f6071ca694aed8912478254ac12910fa5492500c171247921b607d93c28e03126440d829124290e4614e91e6857b0a4470041a18d2e1a6437786ed1529049e0248ca281a303f41c884a701a20bec09390ca81a30e443e5869b01fa1a5caa3931b29361ee42db812f0266129c22e80ab0e7e1cc427e886d18220af45008de11b1205cc38081a101a209fc6d5470181fa129c39886970d36117439f84fd0d322bb42b192c881a3129c6f0869b0d2e551c2c9803b0d3206840688dab293e3404021813d0e02376a576c0fd094e1a5c34d845d01563044aa3812f09a600ec34e93ad00560214a9a4a01857a02ac1c880fd094e1a5c34d845d18221f2caa387b90b6e04bc269803b0d3a2804024802b010a029c90f88992c722c8c10c4a0181fa00ec1c884a70d2e1a6c22e87cb0f72551c2db81332636526c398873f09fa2bb415e80ab182221b426985930d32527c5ff813d1402367c15f80ad10d6233c17c4aed8d2e1a6413e95f9050e0a0438a8d8d2d6e3612500d4a114020afc67c87011b352806acd80ac857b02ac1c880fd094e1cc434b869b08ba1cfc27e8c110f96551c98d949b10da1ee42db85930d3231ec6338c6102e60a1c15e949f18aa04f40208c770e03122c5c242bd98ce526c6308287015605cc608886d00921c045008c6f057a5652380c0ab02e603f46088699064e31dc022848b24790e4605580fd0d160bec60880fd00761a2c17d87cb0f72128cabe85b7026604bc5e180d106b62f1c34d869d009200ac042869708ba134c0558699072201740b98b23196231eca54837b064e029c6cf8dc1273a219c10d968c872303f401d868b05f61f2c3dc84a32afa16dc099812f178603445e3869b0d3a012401580850d2e1174269931b0b262c1c1c88afb07aa32dc6588c4d20ae126405385bf0e0218221c8c69b01fa00ec02486970946117426987cb0f7255f42db82fb01561ce43a08699252203c41938083181a09f4576839105d92bb634b81c315da0d6443691e3008a350ca538c7695db1efc3e6838b295221b45a791e281a31a6c34e8049005653140ab815b252203440ff8aec960f012407e84a32afa04bc09982fb00763054a628b0702ad305639c874107062b8a5e3c0fd0d16128cabe87cb0f7216dc097869b0d3a00ec5e180490056021434b845d09a604cc98d859305f602ac39886990176280494894c72e76531412b90570b7e30545e38c0d2c7e460a5e3c86d01ba00fc5e3956910ce218c42d922902e62c8c8788e2b03a6030260ac0490e7209f492c8083070603225e3c86d190a31ec630817318292f0e07e868b094655f43e587b90b6e04bc099931b0d2e1a6c22e82fb00761d0434e8bc301762f1c12b9275184a576a5e3c0ab01ba) (ReplayFast.packedGroup 6 0xa963478855118249fa0d4c1a9111a069c04180370c7e0bec180815508fe0a949f8447f834e020c00a888d08320c048c7847d09f606548d1430185f6069c0418a490c9a29ea17dc1a9111a069c041863f0836298c17d89bf24322a4217dc1a7010618fc20d81a914c6268444641a9911a069c04181a908fe132431f8015083205548df841b05f6466c2fd847d06020c344d28209032a06143398a2f142a2a444fe8cfd2ef10bee31f8015083609e423e918f05f51af63ed92128ce729243238a8c89f71d14a1144c9911a06a40aa84190c7e5ba223fc88d082a18fc0d380830352106ca2a82fb951a2b143238a48835322340d38083006a00ec31f841b035229ec17d847f09f626fc26485a31521132601a803b09f619342d18a3a88ff28bc321864d144219cc50c42fb834e020c44681a905f629ec00a863f08361af451786430c9a288450c9255099211fa35ec1a701060bec53d80150c7e106c35e95e308f61c543d589d313e6193452086e7148527ce55a86e71555274e01b803b13a6293455584671f56441c2cd91148f5748443268a3e8d7b105444644c98e364fea17dc1a7010629ec0d380830352223400a863f0992190c32682fb0efa578c06a962514510bee3d5803900761c6417d86bd0eba28623d5c75728121eec17d8a3b25fe2862264c035002a00e401d863f083628bc3ae94090d7a1eec264871909f626fc97f8a9089931054af141a9911a069c04180150c7e106c0d487ab13e6132499593fb0e062b145578841157527ce53d863f08362b144e9c64d149126fe4df86430c8229324dfc9f314fd1eae53d863f08362b143218a8c85f7035400a8039007611fc99592690e6a1c6435e41a9911a10640d38083002a00ec31f841b137e11fc17d81a913a60354bbe84af1402190c5418a8524d2111c38a8a870dce1eaa500c63f0a6a14fc5338a6b14de18dc22387510fb65114373926914e5274e0d4863f0836069c041888d137e0bec4e98a6713e7191c51b41a98c7e106c0d38083111a26fc17d881f002a11fc92a89d3146e29ac53784b1088e1d44500925f13e606a4b368973256629e20d4c2a1054606a45074a0194de29ac51b84d3007615b438a8a730a8652724e9c63f0836069c041888d137e0bec20c864d147e111c520801508fe164c01d89d30b82187452387170dd244324e9c447007620b487e42fb802a11fc01b803514fe2aac54e82fb152206540dc42fb8fb61d44223863f0c6e12d43208a4d01aa14d42ac853f05f62ad24dfc419002a09e4af180d505d522360d3808313d2069c041888d13a6194c524488d937e132488d8a01137e547c0d38083111a056450b863f083629fc2648827007200ec31687bb0f9e1f0450e8559156a28cc94b8aab0e321afc54e84470dce441c2e590089467100c9bf4a1d8f06164c00a853308fe4fecbaa95fc9403069c0418a330c7e106c517865114022872519c03500764bb250bc65114f5280689689be93df111c891488d834e020c31f841b13de28045318a4d0c9e223453f4a018ca2194c51b888d146927be31f841b034e020c4df84c9227e298c328911b14a126fe0d38083151a26fc32589d38c7e106c56249bf834e27a4041488d806e00ec30885b490ff0c341d589d2834f18fc20d8049008e013488c888d10fe293c29a81a7099212fc39a892f152628cc2078419142e27bc3228187150217d440485fd268e156430892f92c0a2adc5608a652c2a2a7a43fc63f08362234023804910fe47b44f7492f8096011c3a2873b05e9223602380490c7e223449791ed126724cc4ee864d13b124ce3288653147124be026804b009218fc40485fd0f9e161c1c98419125e192c3298a3c925f276432389de911b013402580470c7e14d43c181a709924f5c17a8419111a15644f1884113c9223631f804d008e14d4325855915122104545487f809a012431f86490c9e2a4c540880923191d06078874090db126cba64741893a14842b64723805a00fca5643278a420c9c8bf92e88a4b06e40dd82d5017111a61e785a70b5e1f42230c803232d0f56146834a85f71b9ca2242d9880e493a08cc75128c9015e068805719e9031628e814280af0eec02b80d1036a356406f8c9307ae04b408c94a9293635740628d8082331cc4055843f0e820b649f491e92bb24eba02bc3bb006a034402b805b015604646618d7501f2166c091887b1222356406f80ed192635b402382fb2b5a0f546b48d7b275e10b42e5846882330eec06887cb0f9a04641eb8c9301be35621ebc0350d3a1a6c68443bb877603940688d588777034462e42fb8a42050a0cdc7f7060e0f120a1c6990d362b8207ec88d028503460748de501d203ac6ee80ab01fa16546f08c1115ae011c06882fb006a023c8d280f7033619fc6f540fd98222b5c0238035011e4694055843f0f961ee407e812f0b7503f60748c1115ae03ac6ee80d101fa0bee0e181d1275e14946f540fd81a204e40238035011e469407b87390f961d043e680fd033637acad682031a6204641eb8dd305da1d0434b8731036a04b46e783590776362416c8b3716f208dc586419b8426225c44394a30b7e172c4458dda81fb00d402387bf0f964ebc8f885250a424d246f585fd0e460542068c047006a023c8d2819b1a020694a4c8d311bd6072c06893cb10fa226410940d1808e)) (q (ReplayFast.packedGroup 6 0x5c410c44d58a86135216cc80105b1297e1ed8b8a94b714fc57c44398e7610e21d1c7db074529563b690f687d31d441f44a418c8a4c8a49cc3db14811dfe3a896188243058c09044cb81e224e2050c4cb0141162606e95968af7200492744bb8af612ea239c58908e519c6338877e94a3036c8ab4a4f802650b21a8c01306a10d5e009835686a7004c1a947e780261f9a336c66d2675293600993da94931edc3dc87bb0f6a16bca874a47880609b41754623891a188a521c7f32ded177e24e85de85ef1f7417b4a418fba529251fc7d9287928f621993e4824303e40904a3b946e28e636d9296946f004ca734a3586f64b2a519c0eb15d90e4e1c9838b022657ea517cc1d139906ae007873b035528a60e38f0894431ddc8ea8737247528760e981e51fad2866756908d09b242022a2c4b10a8a02f42894a1789b639ca50ace8d09b64002508c1d3039e3c2a507c98f288e25da25fc5550eb212fc27b843f015627aa298c37f0fa114ae298852b0e8d2836140916686ab004c1aa4a098bba4c7a502c1730421280e38592649403003c93049ff857e53ac004823a93ef07140a249f381ba2bea434c0dd10d127a60b683290741276e216848708990d2614c87d106924f6c358871b2a221dc48d842278672089c4af831c93af0a641a39377281d26fe247803301d605c442b498383aa084249cc52101ad24b62d6817f08a121fe03d80790e311e8e3f7876908ce1bb4365c6cb1306144238ac64d0ca62ba22dcc171042d167e071953c89bf123c24b910689ab12c43b48510898b0c0c1cd807288ff071c8bb447b80260c4c1ab40d3ab3652e2050c2b301a602821eec2b105d90c8e007804924850c060708509018d0b7e01184c52c865cca161c7090f290aee397873d05bd0a960e68e6a834f074c0f28fcc80eb0ca482040738fba4d62038c753054901be26d90d880cb004c89c403b87c64dca01cc30313a500de3c5927e806b0ff400ac3e3084d0046020892c801f280c23d807100de00dc01d807300ea297c55d83dd034e003c3008a7b0b7200442ca85971f4d004601b803b1f621664887400f80e601c4037807507ba069c01c847b14be2aec3eb84d30602207c0328011001e005401a8a8d0ae6263c31b92cf12b62a6449c859f10822abcb98969f13fe2a9c1919366806b00d41ee803908fe137c26a84dd15760c0401d8a012e92497c52487152daa27dc3b789ff2d22284415d82bf058606141828dd5173111fe01a807300e201bc03a83dd034e00e455d847b0602280492f89f7057e439487385b90c3900d6039807100de01d41ee81a7157611ec52f8037006a00ec23f860114f616e474285991db516e61ee830115761fac23d8a5f0cc6197c32b89e914922a342b986370f460fc41fb8a0123d6284223fc07300e201bc03a83dd034e11ec52f8abb0fae00d401d847f1dae3b6c89d861d0cae2a3223fc07300e201bc03a83dd034e11ec52f8037006a11fc31b859b151a3a0c74286570c3911fe038806f006a003c03a8ee51dc2187433f86630cbe17642ee89e91492035c74990891cf10f7601c847b14be2aec0388037006a01cc23f934313fe0edc1ee85b91d020cac1f18ec88b7311ec52f8abb08fe4d0c1ee807300e20edc4ff8039006e00ec03a8f9b0c3a16e487986372d0a2a322dcc03709ba3e7c19583e321d900e655d847b14be01c401b8039007601cc2dc847f26860edc1ee8f83214e166c85645b988f6297c2dc807300e201bc03a81a7007200ec4ed8037007221fc26e8f890b3242f243fc037007200ec8598f848b7300dc01a8039007639fc75a859b1d7111ee180807100de00dc01d807300ea280c55d8a0d08f61f844df8a99046e16e450881031412069c43f89d70b6921fe01b80390076276c2da45b9941a11ec4df87e1153208dc0098a0300e200e401d8073255a0edc1ee85b9215a137485345b980e200d401c8073076e0f74759447b88f616e45028a0d06022aec3f58a03103e2a3453d84b50c8615d438a89ff0fb228044f98a990d1e20fc4b98957114e50f43138305141206149c28a108e2b0c049a18a11020621fc504447b807600e437295c70b722aec180801500ea280454c87770dd21e74553855908f61c5436e45b9806e00ec2bf86110b712836506925f13ed283655d8a010601281601b803b2499280e55d8301145249b4500c841155d27f61cd8303065926fe00989fe86030c044df8ac493e700e401d87e10eae1b024edc9db216a42fc26c867f2175276e01c803b09ba136c85b867f2161275e01a803900763ae475a8ebb09ae19fc75b49d38d1e48ba4dfc715228d22360f081d91fb91eae79781dd1ded1e0e3e785ba8e2b00dc01d86738f6a1f042dd45fba0364e4c7e844fba4ee4252180c3011589132633f84f886030c042648011001e447cbc381ac89930c042648a0d26b628141838a5b0fe201c4008807524ae447c0ad861d14a2276c1f981412f0e29542ba81870c8a3f0c9b488192c3d132655d935b00e201d492b861d223e13240658a08899301c4008815b006e00ec5018a0f13ae18040a08f652006166c809447f9412032c50843dd941227fc1cd8aba860300dc01a82fb87c607020d4c08701b60f748ab41a78c7e069c041888d083206a406a82fb02aa083217dc63f002a03543c1841905e20bac3a282792655) (q (ReplayFast.packedGroup 6 0x1f3c9ec835686270c4c3e780b10dc1293e27894fe8937013424d808286970d2c09a85930f16453c18f8a4f1bb538ce0e68fc09c6305e47184e0f8096383a718c37b02b538b639b82ec815b0afc056436582ca0d92715c03f1e09388e75880e51c45389e06f80e51cd90d2e1f5834a9c4741447ef8eb1050e0afc9c380109c2f10ec2dd4a7b808229ea709c1d5039a405a707ca910056087c1ab4e0b83aa07347b34dfd839a3a521b2c1cf06c937de24c848d1f5137ce0e681d31ffd37beaf580af150937aea8e956c86970d2c1278181026a070407984a90376164c93c867f1be637bc0c084a9063e0ecc527808307a21e2c84b8fdf1bd6422a6f7c34b026a06ec0e080f3049e12a493c867f1bdd37ce19183ad1bad37be0c09311084e0ecc54a808307a21e2c7d98f691f5637ae2e58a7c849f04d40e081bb01224c6c2da87cf0b06128c278956d049e11726ebc10f02b50d2e3c5834a88eb073423a434b87d60d2a1aec17106ba23a40e49222952b07cc8e0434b826a0c7c2c9834b20de3e84527c0e9084305ac54a434b826a0c7c2c98deb0842059c146834b1ba64f7c1b0887d20a62264920434b851a3e3c7bf836106951086899831f1bd6293c0b68593025221f444c9355061a1f3c98d8dd729ba07cc2104dd7a4823f7a527d355061a293c09a8f691bae49e40af4dd783e607c46eb8fa29bd74d5418687c3026a0d3c0259187229a1b7409a81c103761f3c09a8013012216ec2198a909bc31e3c76f4ddb8f1e3eba6ebc3f105d5374e0b6941d025135ae3ac8d6a9b9f51f49254dc1933e4e549ef4dbd870a559a298c469002614c26ddc013067e1f426dbcdb721a60a1c8564db785120a348514dab9b5636dc1478281218d36de6d590c1050a43526d5c28305220a348614da786f25c226cfd40113b5179e2f38a6e9b2f05c4a984ab5862a2ad2583c7f5160d364640285f89b134464af192e9005257fa6c2c30507b65bf417b4d819f76406c0e68f1283bf36040ef81c903b63bda6c0c5fb038e071478045318bae14c2446c7ab111a07140e58f0a8f57360444687aa9b033c3c7da81e720493596284854e824f14fc6b281272209359626d84d71da93586227802a9ab31db4a1b4d5580261a6440394348337061c0cd4d51854e1a5c3af874695db011c5764d4d8442094229bc73f0e7214da092c16d065204926a2c6b32b0653fa6a1c173244d34fe35986f90fa215fc62c4d3981e2011c0c08a009a6316048d64d2796d60e6c614488d838e223268ecf11203207347db4d198d1e0c1441187f92c361b9a687c5710ffa4cda684c467134e25048c84bbb9776279a18ec0210639341609c9273038a073478d4d01a0fa13747544cf9a24a513a678c6b328810c7600f831c99c3012c14b8082996332acb01845b1961336e43696c108c53356151965a969b156c2ab808292f31f6c3ef8b4c80e701cc4bc9122999b33343c7878b20793336815878920610c9639b872f0649331e0198031005a3ad265dc7f706d532c611186c09957009c014831c994f3f1c0e68f1c99470b8c9438746992f1334267802a941b28344ad49d5860e27540c3936911b9324e146923c991b1f442d9843f01553226a1c895c8dcf1b9c41f4c7b888e481c4c84c778cb22a72207c77d0562103c13c82ec98e70a6c14e835498df4cac20c8745150e09ccae84aa3ad0e2a8a4e9c30513a5268e372825b134531ae38196e2829f09e40a7422d845a16da633c34104a1318640488070279317615f94b898b3129c21b845e821b54cc319810d026d0d961b2922298ab13c422d4c51805a03948f04c4d8f1e03b42a84c258d22119c4cb4c218096087c54e41ab85624e14207892f03551436186835081fb00bc0b580e9109d0026140916710e60304003800901f9031e28680c688eb036cb408a50829f1decae6847501aa106417a82b3055e2aec015814f2cf13076202842498331dac8e740cd8aba033260ad507017109c6138870b2d7530463ea94571039303636c914c97ff1624495825e898313c405884c0978f128c5e1c0f30ad92e2e251856c970b5dec3414b798ad61a2a581c033160643ea583c651028246e45834b53a2ea582a59bc2171647264c4504b0d8cb61a12583c65122852c0e0168033005e3b640da8fa495f700c401987dd0d512be6199926f058d271e0728281247e08e226cc7f908ce1db432084b90aea271c2884127a222136476e400f801e049a576c00f241d2ba600791f087a3003c1e84ad7801e44d2562c00f235d2b06007971a8983003c2604abb801e599a55bc00f2bdd2ad600792948347003c0d14aaf801e5622555c00f2c112a9e007912e953f003c8a54a9d801e57c252cc00f14b12a6600795f29527003c9064a91801e561a546c00f29012a2e00792928dc3003c3704a89801e4a32543c00f236d2a1600791bc9507003c8af4a81801e458253fc00f22a100ae007802a8107003c0414a7b82d22e12037ca7b00de438c26c90da80df13740374a7b9d863b0426b8ebe94f30a0414690c494e71f2cbb980aa8d9f1b3c8d389b294df1f2c3e087c70f765c32535c08109e253dc1268462946701145194a0d904246521b2c365141927fe14389fe88ff05c423f40d381c6034a533c0df05f114e6071853894cb038c5c74877808a21da1e2c7f5078926a601889a894c7) (ReplayFast.packedGroup 6 0x4ebc0dc4ddb9d8e37aa639d201258a10a2275cccd1bd613ac3c58c7313e62bc2275cdeb049e33342758ed91bb53c2e639878b1bb53b1e763878b1e153d5e3c7806e9e573d5c7954eb1a03a3ac40e381c51e053de66f58ccd038e3d027b9cccd038e2bc26d8cae71b622b627abc78f1ee53d067a0878b1ead3dce3c490e89e57438c3c591169daf42ec76b8fac9e2b0a6c9754d1d9a3a3c540e381c51df93c5679081d91f9937767f4960d205934167eb8f2b03b24082514cf151a0a28a49394a5ba916296c3c58ddc9bd7453c6f54f71a07e071480a4ee983be3ba219dc33b25d53d6e7ed81e51e593c2e7859039038a3ffa709ce131eb63c32004c16700113dae0f994f09ed3024405c40998132035a7b3c7310e7e13da7b2ca9106a53d8e08396129ec34ebc0df400986c20022715c0411c553b6e26f8edb23c53d6e0e88f5a9e3b020478e4f5f80f601dc30e4f5d9b5617ec42d4f45895a1c6478ec07d0c393c566828fc49e271294788c4370c153c3e0bd8dd69d1b3a340e881c5205d3bee0bd8efa9e1707240e78fc89df720940ac931f1006044277ac73526492e8639796e488431bbc3768ba086ab0d54210449f893e1202168c2c905a13ba69f984f89dcb0a8c5cc4ee1aa3e54740d64edf8fc2506204cc02101325232169c78125750b2e16982ca9db7124c246910284ab55143f082549db34dac8be93ca9daf0ca487a4eb99d723de203acf7100ea415276ac3291ba53b367ca90d106524282764d3512c42303a75cd0670652412a754c0211d712bd657a90108e371c6c7544e2b808a38aa210c4211ebe059c7b94ec79d8e07240e28fe69d8f40a40e78fb69d833adc0b281711fca1e347fa471b81d21c6a754c71b01da03947544e7f805e00c40168e7e9c47414483790611efe0ca47114ebb804658f257ac89910fa226c01793df27fa402a579cf311d763f7a353c6a715ea1bb45794ebfa022073c8804ebb83ca41e2539c5d90dc5077e3dc8a72837f06fc0ef46a78dde1a9a3c1c7bd0f053ae601281ac8fa71cdc3e94eb782ca05c47f74eb5811a5a0a71fc4211c7d3ace18d947906b138ee0208e3a9d633c540e68fbc9d2b075477a4e3fa786004407d8fb489bf03ac108889b113a216c51984de8bf7010471f424b9f1a3e447c0824b1ec1093e074824e83bf17ec0ef8f0f03ca3ed271bce37049d3a367db81cb1fd53a167f981cb1f713a0e074959486ab05ac1aa4e81850e0a348214e3781da38da532c1d114c939ae73590dd090e4382735c493091a435a72fc09f0055391614482912149390e18e81ac9c7f01140218fe29c77010c01f8efa854b0714152445d80821172707d3911d3937be01f8f089b0307147444b21aa5e4e8474b4335866a38ea22ec03f1ded10860b6816b02c63f3a1a7c48f08990cd619a81c7038a3b9a19acf5f03b23baa125c21b164106fe0ef8d8103a6073c77a4065826a06fc03283ef2666092c22e81c084970cd4254813500ca0fbc12581bf2666004c3c281c1016e02cc2b6861b169a38fc3e0919704910cd609a806507de092c0df8335063e164c0e0861b0c32094c12784208497092c1d9834e88bb02bc05b83ef026a4c6c2da85830b0a383c22e806d1bdd38fe2dd822d2b1a020a578cf410f123d1a50ecec70f123b0238dc71b01c603ac760471b9d3e039c82d4065826a019438d46ab8d563c8406d8e9e8c7318e45788a1c88f711ec7954af181ce03847364a1d9d52036c795463981c603ac06e8e768627188431c406586260192441cf2b0f123cc2189c07900d604d41f5888306262a2223dca1d20e111d60e681d11e89019609a80650e350d5e0b2847486ab05c40b28f6284a7011c0778082849f4e8c9cf8f4080cb06fc1f5813503760244129824f066a0c7c2c986190c36019419b835501060364079842080cb04d41f5824f0c36004c1ab847b00ca1f0c3e785bb069638fc3438af10cb65b3271fc24f0c3604d400983eb06ae1f3c2dd834b0c3206fc19a831f0b26092404180d9084331cc2108deba0b61e248304c739f321e247ca4253826a004c1a793550f9e0c442dd825323ae114c7358a8891070fac1d993548e370fac0e0424f87d6093c345434b89460d2a370cf211f9a079c82f46ad834e07347f346ab81c6037473744eba0c23e647a389f320610d5609a801b00ce4eac8eb8a8884932afc4208ac8837f1e1437084ad026a004c1f584eb0e361c640df85bb0f9e09220dfc6e1095a04d41f584eb0e321df438d801314e64f6435583571cbe1f2471f809f037d0d2e0798dea866b0fac19a88830f0a0d2c1aa93f50ff61f3c09a824986ae1ab41248e4493f71d3c4fd488386961e14370c3eb0dc10cd61a58355053a4c6c25690cb0f0a4fd409a80130b761aac44183351cbe0702441c78506964f6409a83eb06ad0d5609a8e430f9e0d541a5878518e6220c256871b04921ab438c8e458f961f043e3877d1c8a2a14a83809f037139ce90088390e221cbcb024e6b80ce2a42721c3eb1c85397e3e187c90e361c64229877d1c8a541c5484e43869604d43c28e43069d39163be96869c8704d400993d90b75220e3c28883069538fe3e184a72d0e2a44219845325ba1b8a441c135263616d43e793d906a90ea60b68883075138ee7748f6b039a3d7204dc2b301360bba71bc0df1e551b8609a931b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe22765c01328693b1e06e96829d8b03cc7b44ec382ce3f621a8c2b107fa4822120c24106a10bbe13a82ee9d8302cc07a43e587ca30b275fc3b1075e020a75acb71175e040c5ae4deb855e37aa73bce771601274e41189d29d4b0abca0345618ace15840414e9581ba3ad2746c0f31829256625c895925113a0679781e51fb939de56a810315a50f4e6f983d29ce721b4a2691829cbf3aa475d810f1cbd39be3bb970b0f2d39163b8870b0db9390e72181cf039a3d2a721cffb03a63c22719c0e901c63b12716c28f051a43e2709ce1320ba03947564e1381d2038c76144e7980e139c6054df3895a12a43ce4deb84d20bba6f0c0ab0926121c7284dbd880a0ebc2144535808e013429a4d459eb2071c81f4d018e6a1cec3cd40cd819a1cd493846898ede1d5415194330d1247ec3d3929e94333d2450c9015039a3d62666d13714a132fe9148a50950f2a1c8cf4ca7922211b20ecc7ab1e523f540ec901e8f571eac78b81cd1f7d1eae0e381c51e09089e11387ab194e074474a4c9785160a446d58359213527de44b8899110e487c9e08144930704044fb42df81ba260a058c0b105bd0e4e3e7839298e7039c65f488d8b4a3c4a056c0e50159089e0c2888c83370fd40cd40cd8eea0332063c0e1018d042e085822693ef05944fb47158c8e1c524f4c28913d1299e1408a6698cf09fc9db4c5583e24c025f0c28d1c892ea614d8d44974b128c62a4b4584fe56c257ac29918cd11ce263847295e71d44a184ad982d22d12365c76d0d952abe4138aae958320145604a5b910e267a0d3cf3f034e3bf40e78f20943307440ea8f089353072c0ea8f1a9107434c19490a290730fac1e74835853608a2419c7b52d6920c674382bf1f95200e7778f3d06523cca23dce8120820a2482a4421884211ea27ac43f01560ba417184f48fff4fa40de478f82e205947f946738ce628623b1cecb09b6137487746e18e5e38b2339c6731a011b061268ede8d7f082c6de82068d5b05ac7cf46ab992e54ca31cc2cd27d114e629c8f71039607447e24539a0463f6c0ee90928993416426e8e9e88f72ea45d243cd89520f3223ac4f11715114612386c0813f027c92344079c26591a1e6c0f10ad90bee078868683bf077c37042bb9bc21aaa0efc4752c4e3faa08bce8d2c61027e0ef8117035e027c08b817f05761874ae28af4857716b42644255a0c23fb40e68f46813f077c08b81af013e08b639c87bf081620e204fc7850cfe045c0ef82550cd219947af92a10c7204240bf813700260c7c30e84a5095a4b8c24281b10cb651cc78e9505104a451c4188833084a503c35f82fb045a5aac0d68ea9013e1e3c3b182b91d9237cc29c42558cb619fc12a8be10d2e1e143568a5a84ab0954419847b084d095608b85a70b5e16b43c281df104a1f44334861904aa0f34739425583be045c2d388250b5e1f440d886690b5a1e1412a86bf05764d843b1883508a10aee0ef8669057620e41e6c3cd080e200a12ac1df022e16bc2d385ad104a1f440d8833f0446095414c842a8d4f121c6cb467389b6135c75245399e1a3cec79c8165135111ee0ef81b1022d11463e883cd264d0f1e19f829b27b90bee23d8adf0d4e220a08bc40b022d08b656f8ad91b621a9c2a19116822f077c08b81b3084d045e0ef81170cca56ac7af806515e5045e17d81df0f0a19a408b8673240207041e3867f0ce61ffc3bc8699104a13e411686ad0cca4ba2116c4f90eba1abcb509326822f19fc0ef82fb045a19a441281c109f210fc055865b08a220cc1e38ebb2c2e16ac0328ee9022e101c721445185f613e433292e90cb612940ef81c10cd25414214818108a2164c1f1853895eb129427c422d85f6134c8eb867f09f2129430e816104592bc674881cd1ced08b631c8deb045a086444c921f2ad238cc7a0478fa6b609ea356c4ad25bd0bee0ef81c10cfe54141f58af305f6102c334865b0f0a2bc47958deb1b621e3c3564af38cca56ac03c935b0816553421442fb8c32186c2c981df05f6196c33486651d76549c3c2867f2a0a333429c45479a9a1ad43a345398c7237ac11680f51dc209f4785816b2a06086444c887d0a724f7c2a38af495e312b4639478f8f1e1e2c75f46ad88f61ab4578447b95e61e2423d4e3787d6390a401c1151005389e07380ed01c239ba401c0651c85077e20581de89d710dc2c841df8cd213ac0bf867f0cca077c40193af09f216b422848839106422c284908e9007200c2d684f9036a109a401cf1d05a519ce2568f450e320a6c89344eb881606e40ef86650cd24ebc33f92010f0a10a43fd8a5b1006164c33984eb0b563bec0df4803830206ec1f58f1d0c3a0edc25288031c4d38ce3c78af085a748049ad82d29c4f43240dd841f107137860748e268ce7432433988389bb702d40de424f849e38da682cd051bb6071c7194ddb9e3207147834a1d9e62409c0ec8fde83bf077c205842683bf077c3c2867f0cd22874666c4ad081631ca50ed05702fe333430e84a51439333682b85ad143b06d46f58ccd0e36287490f8899042608646ed841f1d81287611680891e5654642cf806f1eae1e2c884422d943a1e2c6f041df8f0a19fc0ef865b0cca19a48a381b90ffe4ebc7a28f2b1bd636c47bc878f1ee5077e0ef85930f0a19fc8a387b50f8220cc11686650cd23bec6398ddb09d6) (ReplayFast.packedGroup 6 0xea459680ab087e1cfc39886990d3603448f4847d01a202ac21f873123d219fc34c800f0c223d1439c87bf106e054439f87cb0c5a482c733400f8e721efc41b8151015610fc3e5862f0b36050c0bf95c50bfa456400741438d2e1a6466d8cec81a31ce43df867f106e054439f87cb095202ac34b869b0f72034430897071e8213740a18bc3111604bc1eb41438d2e1a6466d8c8481a302ac34b8bd680170ea439c80c5034a1efc33f883702a21cfc3e5862d0d2e1cc434c87112c9e2d5c933807d0536050c0058d7b2eda1efc33f87cb015657142fe9379079e330ca42859b167d002e0d283970d321a5c3888731018a499c0a18b4f16ae0a6c39c964f0f7e19fc41b81510e7e1f2c316800b0c22482c06880ab1c9a368c3538e06801703441cb8b4f16ae0a6c13e807d2c9e1cfc3e5862d0e721efc41b927d015600cc34695c5077617f41f583cf14da48f410c84871b3637e40058cde87531ce40d287311b9615643cb80ab0286392c24380450f0a35d406880332c9e2d5c6f28e0104fa05c495a43638d321a5c2108ba306c62e9a0d2c687111e1ce439880c50f2a0af4055843f1ece069472a84d7175a3d040a88661013d0af644787390e621e546e5422d8d2e1a645ca41a58d2e1a6466d40c5845a1a2c5748e490ab21a1406287c51e261efc39c87cb0e62069415e867d0bf220e41f742bd834a1a2c724856916f21a1406287390e62070c15e83a907df1e5c1ddd64f08550ea639c87310f2e06d4342868b018a363405580330f7e1f34b27839707de0eec34e894b251e2d3c6728bd91ae235a46688cf4857b363405580330d2e1a646ba8e4b1cb20344022817323c609f438b9169057a398a0d2c68b15d239242ac8685018a1efc3e58d5d0cfa16fc2fc83a9037606940e043a9929e294c39883a92495253e0558d751cb2253c6734d5d9c9259ec99443a99f5e3634b27839707de252c5a78ce51ae2330c6ae948510320ea2724ce49045a0542724c6990d2e1c443e28f130156372c317859519b639726e5c6990d2e1c4466d8e62929f16644a78dca952f34b47d5804d00921a5c34c8a75152e2a841b182da9b9702ac2cc849101a2540a5ebc99b0c5e111c7a04b978d2e1a645cb8bd699cb02ac01980d124792f5e34b869917ad33462ca8a7a94a7294c0554a6d82d605c46684a538b2a166c6724a1f81561a5c50f8a53088e29b26c6ce4901552f66b348f629297372cafc82871b191a767d6894b1ae10fbe34b869d29360fbc5ec4fafa97e53025dacbd5176a2f8c5e88a5515cd3eb60ba81731ab9372eafc8dca94e30b3c57a46c98d9229c274ec02d1d393eae036806b21953ea614b838e9cdf51f47374fa78ee63b0a7d2d44d1d8539de73b8b0496f71d5c3ac93ed29261e725b0cb6116f53e8e54285b69f43209c8ad4f9f865241327cdc1e51d0d3e667b9950709a134165148eb109ae34127cac07f01020eda7c8c04500823efa761c79d28161e6a724c4870922392275aceb51765358637c8d611d8641a223ed16308f914ae171852a9f1f562c17e4c4d880a0eda49ac9351899299e278889291970a0453382611172232a7c6c84107c927164e28c288e6f1cdc92e4f898eea4d343cd4f7b86524122276c50f2741134627684d0889310b4243844908d91ab67bd81710d593dee835816d1ef52c967b8931289f74d3c27d8b249f0b3c2c8eb4f838f9e17e27c0c57f0bf13dfe143828d050242625eec17d17b90f2e41483ca9ef31264249907e9ee70b3416a87469ee31ed43dd85f695b3010456c4f6f890e122c8854f5b805e00c47b7478d82aa47b22a8c78d0aa13d6615f823a9db30a641db46f982e63b62155d3090df20aaa73ec29b04a127164e28be69c1f383c73e4f57892a18327a6c5810b6d3d2e11b8753058d3d2615188232cd926f630087b1137a2072506ca0d22d93cfe79f96528907127c2414f458dca3d127a3c7fd0071120e90284829e8b475c66d4f41975a21045d74bbb88ce2eea27ec5630eb213f2764c7671d913cfe1f88d849e7b3d7c2b64ec98fea190c58c42ef855e0bba2dcc8970b71336e7649622841b08346eb820a86d30da466d4f2fa2323cbc9bf4f3b88ce3cea59acb3502062d525b0cbe902062d82271c4e317953cee4d788150b993ce613b84389e672f244208bca9e571d747954f3189721ae635c86269e5711647954f2f82724e5a795c7e12bfd31be377883e8d97119c365414f829e31ba794c30507891ae641186b89e271efc7894d55904e16046aa4f2188125ba278dc77729e5002606f800891171ce4445853c992f2f8464b90af050e435270bd32d027a385a78cc2211499325e1478c969e2f41ac7bd8329209d3c4e3dc87cd0f963232360c43329fd126e43686c109353c16040807d1e093c3614c82509aa3354415394889e171c3c386808294f30a1c1468a79063642aa784c4a325f13c1e251960e9c5b38b464b90ea9e0b2a0c9f04efd8b6a128c98b4ef3894e33821a9c30d06a53ba62458ee89d2b071c74a423f847e08a273dce0b1de537f67578dfd1cf53bee7a68ffd039a41da777d22b2741390e7218f5b20e911463af84509db305a476c4ee98932422a770c29127f93b660ba8fce9ac305c40b28ff089ff1f042d942ad8ec23bd48e284ff055a0aa46b0439d80f60e72566cacd16160fcc588438984f2)) (q (ReplayFast.packedGroup 6 0x200431f82a1054e1c645598aa91426292c53e8abf13f61bb4411846722263d4c28289e68a6b19042ba85cc87ff199429a4193808e01241ff81930409372e025804705d5041602680490f863e0a006c1cd038e02fc082800c9b8f013402485872d0a2afc2fe8a13019620245054dc3808e0124bb34b578c222d5a6ddc7712b9907660268047009207623b9d6cb0ee64cbc023806b08164aea6d1c1bd2e9607026cfc6531e65366e79381d503a23c0a6c6c6530c92302a6bdcf33179935d674281d1038a40d2067d371095a46d414b88050ef65a1c30b8b4d019e020a6b8c0f3017135b624c96989523004c54886c89ad32e245a883db165535763b484b10a86144a6a8ca370d9134fe2b984b525cd34b68fc86690ee61a1404f8c28855b0fb405b962f025e0ab2691c61b255515de8418f51039a401a1c2c5f51ee215fc2bb92da86ff0e141bf90569a3305c468ac0e91925343e04d80d699f33d840dc41118222178c98f4cf58e4e519a62cc6b3067e28943d18c5899db0d3418d4795820e056cab3879489ff1ed427f4ce79b3e048a672c48923c5085607c821499bf0d1c18d453180864ada1bfc37f0a611b4e0bf90572572041c1e791710bae27aa296c6d30a5a501229dc53b130533461b081652749330e0b9849923c532de16b8ba11dea35423cac5d70f2932c606e8eef05bd32b62558ce0955715fc77e41f7812e14848c184cb25d207dc0c7942515551ce6219955e85c7082410382e305d21ce2653c51d25d1328e21993c6990b4ae4083905706fa0dd452485d70d91320644687572b9531ee14e8a7e982b070c2df905697af134ca534bbb82aa1df4b3c827906320c5c56082b315c52ede2b594f2974f0fe458c4ba38b2e1822409c1d30731173e1b688130b9d2e5e0a08a9a8223044491a4b958cea1994539c09f0d091de697b877914e52ad628e8ae087bf004c55a83de96af012493d4b538222057a1efc3df26e52d3e0c385730c964da259fc35123aa4a1c3e54b2d8dda295212fc25f15e724ac52847c7900e542a3dbc7b70f8e16da1cec56707392ba627784e90e212b9e8c1855311252b960b480f9133e165c9e24add844e0f5a1e4c3eb07912b6e8ea840315af09e437047a58f3a550c215471591be2a6a268c7a509a21e9438a86430c962b6a2c5c76d28910dce56b8b6484eb162c13a83728d130f6c3444ad79702032c6034a9b8fe24dea263d329153647520a7c667098e053a551ccf918312a6e2b585691d7d2a5e56a8b0115ce032c56946cb8ff21b2a543c3f91df5134638a84d094f70ba44a54a6d81e24a8252ec64b14b3191c56f400b80163e82295c00b0a55295e005941094a7002c7cc43cb80160f2a51dc00b1ee5289e0059528944b002c6dd4a2380163a9250fc00b280d286e0058e8c93d7002c76549c78016397a4b5c00b2a55151e0058546929f002ca1442cb80160b2a168c00b05a114c600585308137002c04d494b8016328a447c00b1a7d22360058c149117002c5a9434980160d22437c00b27a511a60058468906f002c8b747d180162b5a3e6c00b15c91f2e00589ea8f8b002cb5847bf80164d8a3dcc00b2bc90b9e00582e68f47002cade451b8016146a3cbc00b2aed149e00585268f2b002ca874747801655d239fc00b28dd044600581108e73002c9fb4731801646122f2c00b0bc9174e00585d28e23002c3a346c980161f42353c7671082450c5b6469d9f2a5d4c2b6469b87660ed4549442d885a11b234cc7670ed6307a34bc96b0a9d1a3625c87a28bf310043c0919c8aa325c4ab8454b82f22a0a29ec42117f61914605453795d6190c57744d1976e194456e43c18782309a1ebc3d71609126e3fc8bba88fb39ecb1644218c9657da1f7c65325010f5e57f884116010f261d58352877730b4b198bea8753125c2a84397853a3c121c9c49b11250dce29a8a8682a304540a8436581d20d921b1c7c107250bbe04a84d085b71df417742c18f762232085c37302150af62748f06845b1f6c57941a58f7a32c20d0c02d138d05461e48e3682871f7468c41258502514a068c4a1147503162458a7a8157193c68740578512049201ec7db18f5003e653884e80171efc3e586990016003c01e867f25e24cd406880570ac63d1202bc00b001e00f433f80d100ae1ce43df883702a2013439f80470a7a1f2c978862d0156031426e8143241632020a1c00f001600f47d5873900ce013439f80470cfe14f4036856d002e5ca405c40d18e72013439f80470a7a1f2c3df92f11f5601246918cb71ca248e473340578f961efc9788fab009a012c02486991cc6370c72582c10d9100f67d5804d009202ac3e286971a5a3c4c02b8563007a287c16d80d1088e2a6a068c019002e1a5c52c8a5d0dd2295a02bc0d10f8a3c4c7d5804d0096012405587bf0e722a5c6e38057172e06842ca939d1545015e6f08057015600cc72e8d2319a23942068cd2d1f56013402580490d32398c6e18e4b0a961b22007c00b1f561ce43988795001d031634b8699144e28943748a22807b01340248fab0f8a3c4c6968a1f05b6012c34c8a27144a08b4300939c801f002c055843f1ece012402b8fab009a012c01e804700660af4007836309ae371c6b68d15195a05940e68eda801f011c0268537015610fc7b38fab1caa32dc26b886f1435002e00581a5018a) (ReplayFast.packedGroup 6 0xf84155842281172d64615808b007a0ee434f8beb12f233f45998305077215cc269868f10420a8c07388f1114e50cc1e1935d07e20614582811917f6050c3fe8c2716de5a246c24119acd60f92073c2a3046e1d2c18289731182234457d883f058a0ccc56386f10de6047c08e408ba66200f6036822d007a4d145be406d96b21f7403686370ae6111c08c822d0116039c2ce88151859039e1f384470ea224ec924891f13224e0411580a305ad022e01e8b9080db00f44ec822c807b2ecc0368937123a046401e86a316b208d43508031060a08b415c87dd096a2fac2b9863727020e8c4e3859d09c2039c1958499158e215c90f94b7014a022c901406d97d62d6408c822d007a2ecc25a89570d4608c43508031060a0ae43ee868f104215cc31b898f2582229c0c4818b04ca17242e1887900da167449d891f2702039ca5b8ac72d2509965ac8119045a00f45d989572582062c0c483050fba1a3c4108573114e263c31b84b50d4608c4350803105720994036859d092e24ec48f938101ce52dc56388671202212443c85070d8a11ba132cb5902320c143ee868f104215cc453880d185900f65d98265007a1cac38f8b59060a08b415c81190fba0cb45f5435f909652f2196c68f104215cc22386370efe26441f49339114e1f244bd85c3101a248449e84e1138e039c2228f56807b00f42b98bea807b2d6418287dd0d1e2084132803d114d09964b98bb313222faa01ecbb312ae04643478821096a1d4442a8beb088e18dc4c883e926722c9c01e897b0932170c49084e101ce1e1c2858696845b04645ac87dd0d1e20841168beb0ae627745188a2d162a2dcc3a98237060a0f6c1518625065a49fc16282c7051e047425e80a7023e219c1998939117223544688189249223c445386a928661104424885f06ce0992196c3db060a08dc2b987dd1186234c4e9832d101e2ec208ec2a307b60c1411b87530ae61f7442d884f10ce22d437a811d13be0b1c46188c112d2234c4e988f1065a0f0ca19818b06be0994354886108822112132c6c704c9277e25e80a68deb0a8c1ed8305046e1d4c3ee893915f2062c05346258dea2ec225ec3db011212f431249dd97d615cc5ac84b50ea2111c31b89dd046e27bc99c803d12f618fc2ff89212ee927761168b1102322fac59886e50dd2032c59493fb161508b65998bb307c62d645f582370c6e27bc3bf897b030a248449e822c93b34d145b941998c8a06623f1c63f0d051af632f87c528b504665f58bb316b218dc2b987dd141e1af425a81190a7e1f8a4e3c5730c6e111c1d1816f0b3918962b982a3060a24e41e188f711f2492442991230b361892135c26b0451268e5a98933a63e4ae495e492fa0ae4c7c0af815d14de16dc2da802700fe4c5241dc619003908fe135823e900318043e8c5710d221fe468447c98fb647bc2ce45f38cbe17ca222c44512991066b9484ab29e50b0e3349284831f1dc42b482c2829f10642ac86670cee46ec8e6818f029d006e33088010035175688c84032712508c2ea84770f7a1f24192c2b306491f1632f80ce8ee701a4761471982ca48940a440cf88f2033a389ce3320be039475746aba3aa1e744d186e08d37114c0154017802e2a42156c01705590f7e00b83de898f005c263414f802e053a346c0170d3519ee00b8fa28ce3005c7c2466d802e3c2a2b0c0170ac119a600b8ebe8bf3005c4e34505802e1aaa260c0171ec9105e00b8b4c881b005c26043ff802e31da1c8c01707210efe00b8a0086a3005c5a14325802e1f4217ac0170e25092600b8ac483b3005c55d41bf802e2ada0d1c017034506b600b8aae8327005c5534105802e2a7a041c017153901ae00b8a9880d3005c5494067802e2a32026c01723cd012e00b8a8a8093005c5424047802e45a2015c0170055007600b80828037100441d401983a23c9200bc01d002e372c2018324802f006c023819306a2278c0e18019003a011c02483e32afe0ff400b8a87140d006e00e882b0491005e00b801d1056006c025804723ea0ff4158867d0a460bd200cc017003a00643218a7c8033007400c8651151e18fc6e189ec803318fc00b8047009229a46e181d913ba013450c4017802e0074415801b00ce2d5c5308abf04922a3c3f58ab30ab2158c5258a2b0ede191c00c8b1880cf005c5ab8dc714c100661f88dca802f019c00d8019002e19fc3318657020a06b41f192f480cf006c33189ed0cfe019c93c857f1a2620240358069076e007421583e30649019e0238049003606fc00e882b00d2006400b82491566158c033842b07d60fb409b8d710371019e00d856300d2019c00b841f037a5d0c05c43259416284c0818abe83b3007431f8dc31265013600d855314fa28ac8968b57077e2a3a00ecac9009a006400b80470092076433293190ce219ec200801c83b31dcc997801b0a7e006400b80470092102c2bd85f9223e491c31f865b035a06fc4ec89e113be27944f1868d13b901b63a88d3e8037006c5108ab280370924510868b003601b4192932f0032005c1ff8aa10d0e198432d866914ea278c0d6846703b10ffe04f866d0cc2103400c8017008e012400ec1ad044e27b200dc3ff0032005c00d801d148a1a2c92b809e80db01b4192c417125e0c943e2406da65e2094026804700d601b449783250f024d8491b95a70e22))) (q (q (ReplayFast.packedGroup 6 0x1a4c348868f09220e1c6698107055609fc6c7940f0b260e0422643878226386c24880571b5e0d6c34a8691050a0e0648688bd04cd0d9e34a868f065208f21a9cdf106b61a5434880571b5e0a0c13188b5112e357c13292411b990b5e253850d18b20a6c359954e85570d6c34a869100ae36bc13188b71212044c70d86930d1e04a624880d1889a165470e40578226386c61f86930d221a3c1bd8381070e37c4094859300ae05dc3d18e11092211344868907121225bc4888899069238841558a370d9215fc4b580d10386385423685c11c3e07fc6af8ca101ba2812155c1131c360dec6f881290b261a3c3498381070e30fc02b87a31c221244226890d12de0d2471089091132243c0198177070638341328d8f0512357c15580d900c6083c02281d705ae38542f68e1e85570a5c53f8cad1c2a386402289be80af04a41bd8df1070e0e040898e1b06b6334c1a9805711ce262c1558e1106923884b7c89e91b1d0d26348868f10360a4424c86fe8557044c6e8812880af334c2c98df1187e1a3c43e88ab00ae363c10f83590fc21b240248cd31c3638749cd8d3701220702094c37b1be2044c70d835b04ca1a4434781291c42206c14884990dfe264c47783a6850b1a4c3478599089904a61bd8df1070e0e041ad8c3f0d2a1a3c1428349070e0e0461f87bb06ce0aac6e6828506f637c40898e1b06b60994022848b0746386407681291c2210dc9f1850d1b1e0f3c0188cd3065251fa1d1c1131c36122c02282651abe03a40948e112c8a10dc9f184d309e2363cb378c6c86cf3734142837b1be2044c70d835b04ca1a4c34885bf0bd23854022848b08da246448888ed22ba0c7c1e78cd301fa357a1a4c6c913d628dc1e78d8f19a60ca411e88ab11ce27a2155ce15094228e2094c1131c36122c022835b04ca1a4c348868f0066533c03188eb1236243c236844d0c0216641d28cd3063e0f3a089c113025236bc142c37b065504a60898129187e0a0c13f8285055637c46c78e211012175c2f08375095a0d22155c283050a37c4aa18e20822704a41558cd3005e05ec1ad82650d2a1a440898daf0086098c45a8d5f06ce0e8c65080dd109e121430e43a386ce0aaca9081ba86cf0d6c34a8691022636bc13188bf12360aac34985bf0bba05542f08e1f1c2a54e42388e190a06143c65093af14da06da089cd5f07063834155837b06a637c40948cd306b6068c0898e11094a0e842ee8e1f03ae4dac44b889b122223a44f48d8f05620d9a1d0c17b0c39044e08982ab19a60e2e2cd8e1c865b0114a3a8e1485af070c0e4937d1a6d068e0748dcc82270dec6f882ab06a60e1c1c0812919a605ec1ad8c3f0d1e0eb46e983291b1e044c3648a370d6e51d47108e111c2a01144ed8907121224444df82b12b8a3862089c293043e05ec3dd81130bae25acaa09545094a10dc97c81a30b2104a61558cd306b630fc34a86910b26357c09485ab0b4a21bc5138df106a638341d08dd30652363c16b8263065a36bc1b3d6f91c410b5e45b88b510fa225c9e58d372a0a387c0eb82128253357c2c982ab19a60d6c34a86910d1e3844094837b06ce36bc1a38263116e21f448495d513b603dc2808e148253384416b81291abe164c1558cd306b61a54348868f1be20e841d187b50f7a1f841d68daf0716098c45b887d12124f2c4ed8d371c2a17847b543ad86b60d6476a8d8e8747384416b82ab0b750e8661f828305220a246d78e211b1e0e041c38d5085af044c2eb960706ce37c416b85d70226581c1b385830f821f3c3dd8d5f0b260aac669802f04ca1a4c34783a1089a242448788852796575469b800503e2215c06e8ca087430d6c34a848f0926121c70c8e211c2a385caaf86db194236bc92d8bff1a6d0d9e0e18d5f0b260aac669835b0d2a1a4c348868f06f636bc1a38263116e22e443e890910e64f2caea844d1a6e001c02d81f1018232821a3c2811b9904a62c982ab19a60d6c13286950d261a44347831f06a60dec6d7812910f6220445a890b04c60184226432d86b630fc34a86910b5616944378df10522098c6d78381070e1b22158c6930d2216fc2f08e15091a11b2155c2ab0562357a155c2ab065737c416bc28d1b990ac6083835b04ca30fc34a86930d221a3c15883cf0b2616b470882d71b5e098c45b88b51212225c22689db00b6385410781c30a010b5e1c0838708d10ac61558df106b6099461f831f026a0e8436988e90386226c10942ab82f6099461f8c8506ea0dec1be81c302aa11a46d7892d075a0d1c09a80431ebe38441e88d8f2a865714019827f1c32137c6af4265987e1a54348805d1abe05ac0b9817102ca334c70d8df11a0e0aac1ad837506f60df42348daf277a0992155cd5f02ca341c0b58cd3020e05c46f881731c36017c0b08c3f0d261a443478f630f2a51dc2df85930b5a3854a778e1084cb1a54347831f068e08f46c742358d2a5c9a118c31f074908b63b387691799050eaf4958b2481047e40383190d91047620e809f2291046620e8d2c81cf45ec64e408b87ee1a2201ec03d167a022c5c8811d05622d645f5803d18562f3407391c7166610449c28185160a103cb148c2712ba492437340e797d600f434f8c2d02321d84073411d905200f43df82b116b22fac615803b185a04662b9868f10421bbc5b78a3f12e620fc59940e787fa) (ReplayFast.packedGroup 6 0x3852063c0ed01a234dc0fa8e1f03e232840638e11021e386c2488d5f04ca0a14484889905bd03460638e11021e386c2488d5f01a2334c2cc828528024f2a068c0c71c22043c70d849100ae1a4c348868f1ec616fc0a68e15085a244c48480d0829b357c0d180571ec617a42f885bf018e38440878e1b092203b40e18d5f04ca30fc34a868f02260c7c0098a250e7e363c19c8df10512564410b410f81da357c0638e110066015c132817b021e375c69b814d1c3e07fc650803f01ba02341a5414d82f6015c0878dd71a6e357c7b18cd302b603dc07681c3018e3844132814d1c2a4bec2818cb101aa32820a6c2650d1e0e2c673410f82f603b40e18d5f018e384434986910d1e16fc2ee85e30bc2387c70a8487085a244c480890910e625b422584d301fa34dc0878ca103fa38340a6882d0ca905367068d371c2a1a4428185071c320f3457692531c8a38743378621105a300a087c0dd09d903f60638e11090e1a44216890101da357c0f881f31942383428782f281db357c02b92b901da386ca6e81ba81db015c95c8cd3018e384413284910b320a14484890f129a221430493cb0b7e470469b40c79b9a09946af80c7113a4902063c0c701fa386402b8693122e03b498f8a090b7e178470f95391c2903b648b8057018e4ae46698d5f005e03f470c8dcd04ca1a4c3488e1b092a03b470a83a508da37c42df945c81db03f470c8e1b092a24c40768057018e4ae46e6810f0b7e4ba428189aa821f386c6698d3722aa3872076c057018e4ae4669802f1b9a03f470c80ed04ca4b34a6e91c11abe37c470d85bf051a12541be895312a222c44b78a3323c20d9c1a48e150086363c7108daf043e5352063cdcd01fa386407682650386043c0f881f51abe328470f9681018d043e0e18dcd01fa386407682651a6e043c70f81ff1abe15f4650410f81fa1f8c6e680fd1c3203b402b8c3f02f6357c0878d37029a334c0838f630b5a0f3ca3b95670bae1e545128e151be2363c02284891b2d043e0e180fd1c32015c3499505021e3c3c0f88e1f28ee16fc6508e152a72509c180414d805e357c252817b0386373407e8e1901da099407d814d000602340448ca118da094c13e91e329a61224155414d81f6357c01781c31b9a03f470c80ed04ca1a543498c9d29a6225c2c9832d108903f66af80fd1c36015c61f814d29ba48d408892b9004e16ac5d281b6829b070c6e680e901fa386c0bd805704ca30fc34a868f029a334c0838f630b5a559c2eb8795079e37c418f8a25051a0844ac88d8e829b070c0a68e15008a373407480fd1c3605ec02b8265005e084444b8911116a05742c9867f1c3e0ac40ad8dd70696009c69b8ba5011231b2158c17b0d261a442df82b108da11c471080610a1e08d46508daf052e2bb20aec2650386084444c887d112e24440bd80570d261a44a6993cb01ee34dc0ad950503e216fc70f8ca10a1e11c20a6cdcd01d203f470d817b00ae51dc2f08a3d01ee041c0ae859319a6070ca6940fd8946373402b82651abe03a407e8347029a4ae4669839102f237c414683a309e20e9470a8a670b260e1ca818d8f09321b0471043a581d201142458c928747128c07e8347029a015c95c81c0801f1a4c348848b001d0e4602b92b9003a44c407981b6868f00bc0168cd318da05dc079801c829b0d1c71084991b9a0a3c0e180fd1abe03a425183a51c2a10cc1c8814d003a03c4650803f19850e46132955f194200fc8f143479abe373402b8c3f068e0e446d781571c2a0e8c1d2828d050e37c46c78179043e2934606888f129d0e8e61f8691005e00c455283a319a6363c36c802918b256921d2c045038603a402b82650d261a448f0884f113a244423685bf1ec64dac66943a3806200b46c78a4f18d9055e21994d92826055a1c8c28107210d1e0e18dcd1abe03a402b8265187e01842458e1508665364a098157068e36ba0abd4d50db60894945871081fb37346af80e904ca1a54348807900fa09f407e81c30746388465681571b5d0e8e0e1827d01d209941c88daf052a37c459b83488723070c0748265068f1a54348815784c222ec10b40fd84fa01f403c8d5f0946373402b86950d2644c40ab815d257234dc00f80f70b7e334c1a3802f1be20e445418e211b5e126402183a301fa3284046884487471a5426586231c290d1e66986910d1e0e8c710829b195a363c1a38dae8747334c69b8349131621f49cd8e1c870f0a241b393b92b3d0df61328379974638721bac81b093215441a443538692570c307434b8d2a1a4c0ad815d01ee070c4229556868f0ca45a042ab9c2a164ca3a411383860f3c2c98d4280af015c6d783471b9a0d4c1a5829906b61a5434880571b5e098c45a889706ea334c01782ab1c220de470680430226386c13295c91c32128c1918d5f01e603c46368ca103a64e621a5c35b0d2a1a4402b8daf04c622dc45582ab1c220d4c0bc81131c361a3c6c78b4505720df424a84991c32388414e8dcd06960afc63643819156487c3478a67112631b426989fe86fb0d6c34a869100ae36bc131868f06a60dd445f8993117a334c01782ab1c2205e402181131c36099442c80d90722388440a86fe86eb0aac708835306fa0dd402b8daf06b630fc34a86910d1e041c3d183cf281e0c7c6c7827f277d0aae1a980571b5e044c70d835b0d2a)) (q (ReplayFast.packedGroup 6 0x34dc71080892eee0d2207fc32b01fb503c08481bc81df03bc1438dcc81df014c13280ef1c42126407e89512ab903f602b8d07008209946288dcc81df03bc6f88d5f00a6014406880331c22015c683804104ca30fc06180e3001e1c6470a835b06c2055c6d740ef81d6014c02880331c22034425180571a0e010413283511abe03646e680c3001e084470a8381113103ae02980d10066384402b8d0704ca30fc34a86910d1e164c0778c6d1abe030c07180eb1a861c641088e1500c212641ad8897113227dc2198e2102ae22d445584d329fe36bc6c78c67047a37c418f8bdc81df164c02980571a0e06bc69b80ef1abd014e2df805281df54dc02d80fe81d7122cada812881cf03cc278843325d2561428f851705962232029c0d10066384402b80eb1a0d014606880331c22015c683802f006200b4029805500a2334c6c78c6d1abe030c0708e1b01ce164c56c85bf01d717142e38e1f194e3852073c0331c2203440178cd30062363c0168c6d01c2386c07984f10d222a9425180571a0e299c5358f09275238540238d911c42171c6f8881b14ed038607984a302fe16b4535801c81a300cc70880571a0e38640688e1b094a357c07580e1005e00b46698c6d02fe16b40d78d372aa654da070c0e101ce31b470c8d5f01d600cc70880d11c36129402b8d0704ca387426d8c9d13ee07042df817f0b5a1872070ce1d01c2357c02b8d071b9a034470d80331c22074470f80e718da386413284db01de334c2d681092c16490400980d11c3600cc70885ad02fe38646af80eb187e226444e921f126202b41d48d8f1c420cfc2e9954081df357c6368e1909b603ac0198e1100ae341c132933f1132227490f887d126231cc056812107520ae46c7831f19e23882073c0e101ce38646af80eb01a2386c0198e1100ae341c0208c3f035e03bc66980fd0386073c0e893af1c1a387c17284f50a5607e46d78dcd1ed21d7c70a8281243612242c9821481fb38646af80e10066384407380d11c3606bc66980571a0e03e404b80eb04ca3274a698897113222742c98887115624c4a5194b30b7e03f470a843325d2224c28184d3248a4b440308e2127c6550c0a440e781c232840738cd300ae341c07c8d5f1942073470c80eb006638440688e1b094a099464e94d3112e22742c98911110e24c4a5185bf021e385497488930a06421426985490cca199c3c283d6821f122408740e79abe015c68381cd1c3209940d78c6d1c3a039cab540e19abe386402b8d071a6e04040e281451942023407041459abe015c6838d37038a386407580331c220514042953729c216fc07e8e1529a21a1a07ece191abe09941ad80eb01a2386c02b8d070082339407e8dcc828b015c683810100821a5434988471132357c02b8d07038a38641328c9c81a303446af40e181c200cc70880571a0e010413286950d26211c07688890a0614240a28e150b7e4ba2076c6950d264a9a068ce19092a015c68380eb01a2334c0768e1f0b8a07440db40ed805e053463680ed03e2165c70e41f180ae548c68341b7a9d23872076c0571a0e070c0e680ed1942246c9d781290a5e38520a6c0571a0e00bc13281b712aa07c40e68ca1029a0de20f8c0571a0e03e4017804104ca1a543498211112e221c422899f010e053465041b784ca2284076821081a3386424a80571a0e03440e28d371c3a37340d78c6d005a136c49a80ec829b00cc70880571a0e16fc2e394d11c29034670c85ff0d0603ac24a80331c22015c683814d0b26350c2df85c71c2a53449748ca10a06034491488971409034602b8d0729ea54bc068414d81d612540198e1100ae341c1328211112e24440948e151126134c922850325d216fca9b89f701a3034469b41298d261a442e3846c806700cc70d868f0d26053409440338066357a0a4cdf106ce363a019c1491c32015c683803319a603e40a686930d1e030c70e859b2b32016c22640c380ae030c68341498066334c0a686930d1e0e2c1a740338066052471084931abe015c683804104ca1a443478dcd051e03a4031899303471e2c37e4149806605246e681a31be2357c02b8d070082099468a41a383463864349868f029a0524225817f077e03cc70e84dd18d9068e3478693029a052422584d71c390526030805b091e121c70c8e151abe002602b8d070012030e0e281cd03a234dc65095ad1c3d00262568009194234e40788df102ba22d42dc400982fe373425680571a0e030c1a88ce11be200246d740c38d2a1a440798c6d018636bc5798260818703cc636808700ae341c13286db0292140c2ae80c30ff648a42dc8df082931b6cad7849f005216fca6a835b199a05220a6c03300ae341c4868907121222f491488991abe0534242806100b612442478493090e386c70c8e211c2a068c669815d01e203cc6508c6d039a29420d1c0571a0e010434a869301f24dac42281c3039a02142658ca082bb015c68386950d2205fc1a88ce11be24b646d7414d9abe068c019890f1abe03b4484889900ae2e3c683410f8d261a44284846a81fb30fc1468281051e0a1c6f88daf1c42363caa5821f146e550c606833700921b22076c0571a0e010413281cd039e32847068dcd01d2018c14082e51b5d03460d78c6c818f0224080884480af03b402b80d11a6e07d470f80c719a63d8c0a685bf01fa) (q (ReplayFast.packedGroup 6 0x13c40118021003e021404a809329261f84278949302de03cc0d984a3005e1a5434980eb014603b453880e701de00141af8045007e32a2002c16f005e001407d8d25191e352c06e870081df00bc34a869301c234cc07d835e81d713c4251802f01e61a54349822b070e04845c580e106be03e407d8d3319de369c0bc91a102b103860218041007e322c64f854b1931013e079800909e206cc25180330b7e00bc34a8693009e55b49f491812b96008c010801f010a024c22d810f0fc2016c1c380e101d616940a4835f02c205ac0b180ef19e619a40ad4149808200fc6458c31193e05ec437815a8243295cab7404f87da0022019c0090066013c047802f0d2a1a4c6b181b31a7a03ec9e5887b10fa221c44c89831a1a048471e9499194a03f601f80fc8243072c10940fd811a0d7a047c16b1ac5013e25184f1036603440118021003e021404a8093011e116ca49804f021e03b41c380e101fa03ae01786950d2632bc0758d6e81fb007c04a8093011e13c4251802308b6524c04280ed070e03843f0811b005e03cc34a86930b4a048407e835f0492535c077412189e2128c011845b0b4a524c047801f023603cc39794130eae2e2c33f82490c22186c9a089b7024234cc6ad89f3193d048697b8a83072e1f1c35f815b15b903863f084f101e603e407d8cef186a351c0708d330b4a47dcab7886f0e5e2e2ca3b944a821f13c43f081b3005e1a543498af50d6a03bc07e835f01f203ec6778c351a4a351c647817b01ba169433f861106960564084ca27041503f6022803f195e30c465487110a3e4f9a077c16b02da356a076c02f0d2a1a4c6948c951a9e03ec075c03f02d60d7a051ca4f00b734a464a89f31a9d013e27880d10046524c251845b011e021407981b3005e1a5434982b9059e3b7c0278d29192a03ec01f80a306bd013e02d88af110222a401786950d260e1c07080fb0246013c42240e19a8e34cc30d83be81a30fb4ab640a385721a5434986910d1e058402e805f02d605b46a78d5b04760efc4548393122211b46b3405b8d2a1a3c1c3823b168a0a2c1438da91b9237b45408dde80a71a543478e39036635cc6a4816b00a500ce004816f006638e434a868f036635246b9805381f64f2c44088af00a655b415c82cf1bc6368402bc2870475014e01786950d260214047835f007e32ca019c00900a600cc6b18e2f036634f407d915513e6016c65294d3011e070c265405382de1a4c348848b08da51ec5d140338bfe1a4425184f10066299c784846317c62f44402972d0be62f0a019c4f1094600242ff811b257a1edc01992fd00ae2f0c32f85230a3a28ecab68a1b0046504c36e805280af03cc00484f10f6e128c348868f00a21dc40298aab08a6303a029c69117e9014651d8c80806713c42518435262e160417785190d0900260198e1b00a6015c683800919a601445728e1c8067002466980d11abe028c63680e300a200cc70a80571a0e099433f82111c3e225c2e58a5a80a303ac0684033814631b402b8d070012334c07c805101a200cc70880410d2a1a4c21995151c3e0384a9385bf01da328404381e70cf103b607780331c2210cc0518c6d01a2545470f80e12a4e16fc02b8d0727ce134c07681c303ba29b469b40ef814603bc63640ed80ae341c13289f70291038602b8d070012334c07c805101a2010428185211942036c04381e701d9030e3498691091a11aa051c0c300663844051859301a213c40048cd300ae341c33f8d5f1c3e172ca9d8e1501ba4f9c2908ca08187028c2c9800919a6034402b8d071abe030c6e040a381a2002466980571a0e028c48d889101c2267c075c0c31abd038606880331c22299c70a805701c2341a051c0331c2203445338e15174a008c0518e21091a015c68386930d2211b4070c5cb021d028e06880331c2255b415c80f30012334c02b8d072a12363c05188af110204841948df103020efa051c00919a61a543478b45285636bc5408df0801300cc70880d109461a5434780a302fe16b4075800918da13c407980e1174a118c00e8d8f004e53dcb0582b9266608ec9dd815c8013373407e805b0066384405185ad01a2015c68380091c42123470a8433112654542698e1f0212487c44c814994ca357a084c0d1006638440539569011232840fb8d36801303ac051817f0066384406884a30d2a1a3c0848875001200740ae829b116e363c4558f58821303f402d80d100ae341c6af80c30212051644b8b8e8013028c07e805b01d60024068410981a200cc70884a301d6028c45e815d01e232846af80c3197d03f607580a300a200cc70880d10946015c683804104ca03f491488b51b9a039442c896f021238840ae800981e2357c65080c3001254bc70a850f021f19fc70f410981d603fe348868f034503f6075805100ae341c0208265109e03be0718d5e81d700cc70880a30b5a3734146828f050e37c47108d8f0d66275a051ce1b01d6028c63640eb81d6014c06880331c22015c6838a67035e38546af8d37091614ec09440a381d6028c0778d8f01fa03ac05180ef1b1e03fc0198e1100ae341c61f86950d2237c4084810f1c424f8c3598029086e10cc1e3971f149a385436482d7091604a460689191b5e22f496c410f80a609941ba410981d601440198e1100ae341c02086950d26009c07b810927c6) (ReplayFast.packedGroup 6 0x33ac0608ccf06820a64a31854706360c8c6648cb906ca0ba466b40c1ab5a33a407881711a32086444b8887091a337421985212abe56dc2df950d1971025614d86b32b064f8a047c89914c5016e5318cce80a3313c028808f19ba0344665805b2392338c2278593005a30cc07280c119d2147465393c70f2e16fc65c804102d20254bab8cea812b134c61994d9012a2ba2060c0e100b6472431f80df0aa6134c2518c3325d2460c3cf94171992039c64380f101820c8a073c4d30d2a1a44130959d116d038602d8ce3089e134c2c98c33199e332c1a98ceb29b22ba42a992e92626025678c809481bf2c942a992e880b7113c06f805b199d037e06f8ceb051e332a06fc4e929b2332c619828705023314664834105a20c6a068c051011e33742a9861125d1030614c809580a63312047c05108b213a42778c4f005a1a4434780451982038c04a808f199e05c40608ceb091a0a44061c0631326205c37f40c188b213bc2748095011e333c0b880e3008a00b425180c10186338c2458c931995030e2698ccb051a014c662829b0c360072060c4590739023e48880e309a6128c0478ceb014603c42b38c8727ea55a4671921f02e65492051c29d077e0c8c0c08cb919c6122c094409589a6225c431859f2ad232f464395ad01e233a4a018a65197256e41e58c54811f22d4665828f0d2a1a440298cc506820d641308cc880a71a54347805280b70a346654053857e08ec4568867015901466278ccb005a128c61980e500a233ac02d808f00a6337421980952b0a140c2ac85210a3e147428b8837190e33a4168822115ea333c660808702e207547634053851e028c2b685030f16014a051c48d008a1a4434787850dfa264c031816100d20a6466781711981023e028805b19d60a3c072802d186601e403b80f10ab63304643803f010e025466e848d011e34644338873199e02941a082b91e1a4bac12c80250fc24ecc06083570a1e070c65c874719d1025621992e901271844555408f920203c46438cc101864ff4287817319d219fc671405b99d60a3c07286950d1e331415f823b115a219c02d805981e2016202dc6950d1e331411d88ad10ce22cc4c988a9122233ac348805b19ba123406186fd0a061e145c5405b90da1f84ab7874100b3302464340538d221a3c24680c323161bf2028c01118661a543478053198a0a1c028823a80a7128c5d486b327b21d6c16495170f221c42028c0e5006722ac46482f880230ae415f8ba919890016004800500a600cc00880f309e206cc0da8cbd1866128c02c872f0e6a0b549d38051190e2f0c2818cc1038e037447e4059836a332c0da84f1012a330407984a32b961f846198093190e06cc65e805919c6169412494d7199e05c44344059836a30cc0498c8701e613c4047805b00b1025607984f1036632f46198093190e023401f808f0d2a1a4c34782b9059e332c6628059050e00c4671823b0b561694454884501ee040465c817b0c2219fcb03810902b5024e07984f1011e4fa4293851b171648643bb8a52811f1cf4166888c80b706d427884a301e60b3c5d48ceb28362bd41a98cce80b3037c01f80f309e206cc65e8c3309461a543478cc500620a1c02c823b057255b4ae58a1b004647dca6c8cc119ba05cc0e391e480b3331401884f101e622ac02c843319ba122c660817310ad016645489111156331401885ff257a472461984a30d261a44a498aab0fc247dc02c8cdd091611ac42b850302c219b45c54059a52e1c0c41b40538b2600ce02d8011836a3362002c009000a164c02d80530022023c01780fb1ac6016465283ed1c7237546b180e9006654dc68640339ac64e9c01993e909a6526471e8621042222644b2863a80b31a54349803f011a211444b80588023023c0088053836634f2008c0530cfe38f42df8d63005e1a5434980fb0022329401f808d2dce0b7a02cc0dd038e0842008c5930022014e71a85971c71004634a868f1ac6014c15c82d5059e37540198d9500220a1c9ff4053a74e4fa42548185188647a49d7867f07420b8a019cc4303860724add894b1c4900460748210800b002401985bf000a00440298e35011e024c0d98d3d01f6048c44288ff00b232949f484d3062619fc71e405981f600bc34a869301f900462df802f0d2a1a4c348816f012606cc69e80fb024621ec43e88b5113202540518e2f002236d4021835f010a023465284cb1ac6070c502805904c100460518e2f093a05bc07d8123110225c42df80f30bd6390424c83491bea0a541918d0d1ac6375414780e90021028e07d816f005e1a5434980450b8e17041af8d0d1c7a0234a4c8ca4812b05bc0d98d3d01f6048c440897110f622d4443835b014636d404a8df5070e0d246ca8e41043e39f418f8dd5051a507a051c6950d22099a04ac35b06f60ddc6868e2503b652ca049c6950d221a3c15c82cf1baa36541438387047637d445488af116a22049ef81231a1a03dc0bc8e3102b6013e9ea8db4800b002401985bf009e001402dcba500460342002c5ff09e2128c08d87b7000a18e49f482d50a4e146c5e1921905de1ee2002c16f01e606cc25186950d1e0014ab682b9059e016c1c38093000e048c44088af04760a1c697808d1935024e070802f0d2a1a4c077835f01ee03e407d8d25191e33bc6d388131a7500162ff811b0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x352c43781732482226490f8c5d1db23692022c343079e16a42d881070932011461e8d5710de038c9658f630b7e044a022c49906860f3c2d485b10b2606c4348868f051e01140b98c3710de3d8c2df88150dfe570c3034045851e039424c83cf0b5216c42c9802d012a30dc4378f630b7e217402280431ace354c085873e812b0a3c0728499079e164c01694172482226c44e922d27fa14c439186091b7232642df873880a337247048d5b01ca014202dc4990d221a3c37f891512e2226c4a88211182a1832028c5ff00a20a3c24c86910d1e205407686fe804f009c016805b036205f404a80c301ca028c6908cf319de1264147817317b6478c15c82bf008633dc66f8cfa81470394016804102d2028c6928d6d1a95028e0b4804101ca00b434a8693011201640808897108e28140518d7e8187355c6978cff01c62814060c059112d025604a8d571a5e071467f40a799e633bc0e58d1e812b02546798cef0392107c685409581ca00b434a8693008205a404a8089038a04046bf8847014712641478856812b05a42518d251a9607341478c8f000e03c46a083270039016e0168dc91c12340c37c8d5b01ca0a3c24c8041109e478c02c81d1039a34cc70295ad193d009e02d81b10cfe009c6e48d031ab634cc6ba816500b2225c0728210804f128c33f85ad057a06c40bf83432c16009cb0e845f09de13f42b2810529ae2a0c3da976110662b9c2ef8779040e2b7202dcddf1a2e35bc07281650362351c029c059038a555a006c009000a000c02980a30bfe00340168d5701ca33cc02080e6801b0024051809500b60024016839502ea038c05380c109a61a4440c8553001a030c3308ca7136a308a061c0e302ea00b400481b1018616fc653867d03860844a53889b1a963e44ad140c382ea0dd46908d351a950036004839502ea029c060855309a618fc15e84a30c3e19740d886330f763c4429f80090f5e1c8434a86930e4e1e843d6822b069a2d5419988d511ae249c31d8abd17962c0447f800d0a25030615e88931e1220645d780c1036218ca060c5ff0d2203046c880c30c6e20645f440c397aa590460340c1980218dc5f1405b81c603cc0718175005a37b46908e650186016c2e28a651c9e3bfc4fb409581c6028c0ba859306a6348404a8218814f030473040a3814606c406f85ad014d037e0718d171a8e031e02c81c50289029e0d880e30d221a3c33f8a63113624540538d4b1a5e0a4440b878b0df5029e44b80a700b23482053c17101c600b444b889b00b23b8406340a3872a00b40d88d2522d635fc6ab8d6f19e6022402c80e50b5a01040b38863109e029c24684d31126359a029c053014603466b785ad1071028e06f8177005a128c0ba81b11a4a35fc6ab834901ca262c051921f007e52dc64882bf01e2353c149801c818701142458d1880a7037c0d88053018605c407182191132226c90f891501fa0d246a58c5d01a603446d240fd9a8e31740698d9d01a30ae467640c382e2038c1ca802d1bbe37b4051881b052201141ba80c31bb216fc653405381c605dc08384a30b5a0f3c18f8013069a0cf43058be105820344219801d01f637b40298dd881f705c434a868f07aa08641ad88992ace22ac364823d1871037e06f8da91b8a03946a98171036234ac0798dbf0b5a0f3c1a680d301ef0afc6c140f382e20d24076cb230431037e1ca8dab005a010c06f834d079e16b40768d5701ca039a076c0e301d903be0fe8a27257103b60b880eb8d2a1a44b45821881bf010c0bb8395005a128c14f801d01b203c406880df01cf35fc6b781750145037e021802d0d2a1a440b880e1014637b46d280df1969038634a86911bbe367465780df857e232a068c0f1020e16b416081b10cfe0f3c2b28013067a5aa435d87330da61afc36440c79a22347c44981cb17ad014e016827d01c605c402940c389321a4434786ff122a264c44d88ef018605d41ba83530b7e164c7b183cf06b608c2061cd5b1c0a34cc07181cb140902b66fa80ad1a1903066ff8d1b015b0104051c4990065025644b80590362352a02dc1d1038a07347328d4b2b5a32d202cc041005a1a5434980c680a305c40b98dfa80670a44a4b8348802312340228c711bea38d4016829102ea0d244c9806301c6358a001ccd9189e128c02880031126116c66e80270066333c0088ceb199600b40728cc1051e011434a805919c605cc003800f197216fc0bc8e3102b633241ad94e280b312343498691030201644c489112aa9016614780fe802333640198ccf1126337425186950d1e4ea46628cc101c6332c0088287047622c448c886b00b2028a019c0331995014e02286910d1e1234061403391263374022802d09461a4c348868f01ca0a340298ce3198205c40198cc5275233ac24680631236264c235846d0dfa140c2df87851e7900ce14680e50d2a1a3c15f80330475014e14680e511263374022802d0d2a1a3c245817510ae018c4558993069233ac9d4801104763312001c051189e332c0018cc0800f01042e3800e8007134c001921f1132014c675805b199e0a74003405b81ca298a029c4d30006487c44c80e500b6134c1478053198a0a64003c00719d219fc67181732481001e5328cb902f20412001c0e5057a00b42518c3326be167c0569569014e0ae465e8cc5190e000c00380f1012a) (ReplayFast.packedGroup 6 0x33c2019c1b1095600cc6998d2900860d0c1a886b32b4a22dc0788029243e323ca1d84d30151010e34a86911a520114695803f85020982019c05910c652e2007c4ab1a06314c0d8834306a233bc0788cf319fe322c0e3800719ee33c415c81a8800f1a543478287057e4f4462e4001804e00040038cf31aae05dc34a868f051a316c007831f01a2016c0ba80331a9e0afc11d93cf047100ce25586950d220a6c35995a5008a33c400e80291aa60ae4078943b0086068464884d32791003e348868f001e353c1a686b32b4a088c11083cf169200a42d885a9186e50ec36486d115d1003e072828d02ee1a5434782bf047a22a445688b510ce01446a98ef301e23024648400782e2001c629817718ca00cc0288c631de603c4625800f245206c42c48c56806722d4007c8972481001e0b884ab0d2a1a44347802d01c6001c019803f00be36a4141800f1bb210cc6518de9036234bc0e5821117b6529c44b889911360ae426988b5115648b45d4845b04c6361c2c9835b047a3d8c1cd85bf0c0d017e0b89241112e226445a921f00a206c469580d318ba167c15c8d8309a62ea2028c28d0469012e1a68cf0801f010c34a86910916003c42c85bf117a4f547b1403f82e233ec14180e301d500ce0038045009600cc67f804519ee012c34a868f057e08ec4568867297206c4677403381c600b40b886950d1e05dc77980f1006606c401f82bf047622b443394b9009f3024647403f993600fc69781c7140a478c44b848b2452376459084330a0656ba019c1771de603c40228c95009e021c61c80e3005a05c423f88131136364c43b838302ae3662003c0070506017c022804a800f05c40288007008a023c2d68032811f038c34a868f1a2e36740bb8ef31bbe03c415f8caf0476021c9e640518d2a1a4401985b10b5216b468b81771bbe06c46a3808900a2023c14d8cf1009a0ae407888cb195d023e6ef8d9d057e0492028c1b11a8e311c071831f069a0d7407080ef1c5100ce0d882bd01c600cc6778d47020e0f3c33f831f00260d3419e863100a234ba019c1710066345c1e7834d1bbe3674031c2bf01a500ce15e81710cfe18c40198cff014e529c5ed84d3057e4ea467b403381c6041c1e7831f00260d3419e80331b0e014607d85d709d500ce07186950d1e08f4455808e800f33ec61d8dbf020e16b40d8960b0da634ac1a68da9038603dc5ed4001804e00cc000800701c601440d88d2b0182298a02fc28d1b5101460138001000e059c022804b00a2018c0e881cd012a017c92040959a5e37a4ad68c9a80c7059c022804b00a2038c108805f913222ac0d886950d1e017c697405181c6014a027c1b11a51012e144828d1b0d001e01980011aa601146a78289008a353c34a868f1aae0afc11d88a900b2016a000cc5b0066318c14b8139000231e40bf85ad15da041415e81b10cfe18c415282071b6231f2000c03318c6011462f828900623194617816701d2001c0008c7506b6055a022c34d2df100062ff86930d22011463a848b000e171c0008146808b30bc09c84330db653640ab9413027a4a2c55a8c6129c21c442fb8c57013a0894025403382ce00cc45a8897008a013c9208c5a809f00cc45e804f00a2016a02fcf591a51016e0d88d2480a300b402086950d260224080884c809f00cc45a889702ce4902022c033116a225c6328d5701c6298a013cc71004e3752019c2830065009e0138d6280671a5434892d8804f01140138df5009e225c44c88b5243e00ca027c171248100ce0138df5051a039434a869118ba52dc6ca82b9069a0c6c1308db4804f12ac0d8834306a20a7469e80d901e2358c6ea8ca5038e009c68695bf006648a42c440339886225c4318a0518ba52dc71a8d9505724bac2344027807e022401686950d260404008c84710e21622006c009000a000c0068c711baa03940088e351ac6009c0d883431a7a00cc0638d0c8067310c08383cf1492169c43786111ec5009e7208dd51ac637d40138d0d006601160d88d3c8067041c0b8828f01ca00b434a86910066225c44c889b116a487c9fe8c5d296e38bc6ca82b928ee0d3418d804e806705c423f9177194a072c6228e3c804f37546b18df502e203940d880531a7900466b18e4109320a3c63886910d1e05cc0088df503620d0c69e81a31c820a3c072802d1312262c4c98059243e018c6868c5d00860f3c6ca8eb31b6900460b984990bfe31c4072802d072a0d240198011015a262c021803f1c5e05dc90f8db5194a12740788521003a56dc1498d3d18ba3652006c009000a000c0068c8318ca009c63281b118ae320c1478c5b02e603a40228c53102a016a022d5370b7e17142e38c7f194e31d2013c28f0012001400187af0d2a1c743d087ad0d221ca43478c790b5a06c415e867f18ae18c462d8c7d18fe03a43c586210396084c5ea8899113622742d088ab122a233449d893f0df60bfc46288d9102e0b1c197823c801b00240028003001a009c083804500a237ec2d683eb2c15014608381b106860f3c2d885a90b5a35bc6238e5b1bbe351c43792cb1ec6070c04a805f042616fc62386930d22225c44c8911243e11b4a5c8c5d1c8e0ae40288d9c812b0a3c0718c47005a08445ed889b05720afc9fe8d9d1c8e014614c833b0e7d01160bb805103620d0c1e785b10b5201146248ded1afe)) (q (ReplayFast.packedGroup 6 0xc1420189a50efa446413c8b3319fa003415180e126ba306c47a88f90fc2214c0648bfb15c611dc3a1832481931fbc2ba96590331029e420801b16de027c2078c26804f070c00d884116de027c61380270f0a44fc6aa8581104e100c4d2877d27f6446413c80a728d60ec463d87e10192047c370942515823622053d1190806209c403938d0712029c39885010a0a48140334027803621045b7809f184e1e14003840308524fec88c84650dca100c1ca9425010618fc32b802717f503f61d5830d100e100cb32409f803621045b7809f255a2e4204fc01b10822dbc04f811d1082006c605818708061d9434887850852109c1d583d916b20c1407e96eb0ae62ccc003874f1dca4a6c25c865f17990476420801b18162fec2ba80fd8806208c1dc87ed0d225b64b758b59166633f43ec8305054645049ae409f803621045b78403013e196489f912d22560ffcbb087c1014d027e00d884116de1e146bd840310460ee43f6869110825b64b758b59166633f43ec83050e9e0a8c04f88f712060ef41e1856f030a078ca2c863317f612bc4f3409f930a59ccb1b84af22362fea00dd257023a03f400d809f14e6196c09280cb02520fcc1ad88250816451c90087b50f8230045fa8be3134616dc0c3814102723eea094ca730036047407e812506b60fcc06586650cb6027c3c286c30dda2ed420591470f6a13fc95e8933090604e409481872d3a2fb45de84671ff104e60d88426825340e481b887f094e20641a8903281fb03f4330813881fb006c1dc8129152e03f4342413995d6006c0948ad3060e1fc4411863f0cb619945778adf0aea59443b486910dda119cb1b89b1130220444d341298036208c20d819f05b253e4230865b15fa2bac5688adf15de1a443f696370fb20c142ba93ee803704a400d809f0272452456a841315a504e6094801b013e1fc48a48ad515d6100498c920115be2bf434884672c6e26044c391ab128e04e431f865b15de208425c85350aea519c40889a7030a0c0c1878ad0827304a4539801b883a006c56a412988164c642bd9201013e26b45c38b7716fe2cb45868b80824b491c92b840b26b6196cac08b6324022da45968b6482471c14383801c80e31a3c3a7807111461e2c4b4883e822b1f3c18b8115037d04860cc885123a502de05b83ed0379044e0248249026604bc087c7e10056012422985b328da20ea084c3451855001632b96c728b2042432b80830b0e44acb42810b000a1a1c4e2856b22361cd432b95ed225a161c087861700d2044c3e18a0315c217f2089c7452ebe32b441a40d3803a0344069410b8cae042c2c3912b22361cec04196c70f0a51548d9810f0c2a13941e6856d07ae077c3c5840705b621fa087c6572bda44b42c397350bea2b84340410b8f0a5b1c32b9455225a5164a6e8b8522610426a6e8684820f20243e640ff83223e7207ec611013d03ee18383f30aea20f40cc85752c9503de60b92a3175d03ce25c84670c823224a3340ef889e00aa076c0ed229a0eac334870d06b103b6384870301a20d62075c1852461039e1f98b9681c30c1463782a307b65bd206fc3db00124aba04dc7770135034e188824081a30ed41d9801c818f156433e404d809a3ab2061c0e505f9030640586c8815b4c747b440a98152206440a8ed281533b3c40b8ee281370acc04d82e705e1029e18b96e081470bacadd82ec813b0a9c16e8733196d0256b168e0b1dce074423e408f96c20f92046c53d0a6e2c12036cd9f1af6017e3278bfa80bb3d045d94041808237ba02dc173242d01667388e8b039a3a8a02bc3f51545014e05f813a80a315d44ea404f8dc6578436f404d9d2607340e28e792b5a3a6a025c7670fea23ea022d43f2d521e72021c59300d900fe1fb8b4e804f1fbc013403d8fb227f2019c1c519a100b6154823e804f1f5c4de4011983600f4605400f8782308a006c57f06c5001e3178bea800b18441c240038bca536a000c0050012000c00684ab004e0004007800718ca355c6e481b106860d4469783cf01e202242d68c9b1bbe071c0b98398800f003c0088c691ab605dc0168c9f01e2013414d8d8b000e013a016c02d01ca1a543488087014a219c45688b90066362c022803f1b5900ce34a868f00ad00b615c82bf0096362a008c4ab03620d0c1a883cf01b203c42d6802d083e004469d8c57191e351c0438173102500461a183cf0b5a16a42d8801100ba0a1c14080330392083c44b92290b1232540228c988067107c0218db280230d0c20f83cf0b5216c408381b100660dec0088a348067014496581c307da33c4029803318c6001c6c140539896001c64a40518d2a0d6c4378c31185e30ec0e3825e80870d0c1e7829d2b7e06c40858c8d083e3102019c6950d22098449594cc805b0d0c1e785a90b62041c0d88c3710de107c96580119ec6198c105400f89561a54349800f008200446ab8d5b03620d4469280f118b602240808c91005a212443989c28023003c0088c650956038c6e481b106a203c46978d1d00b20512008c6950d1e03a40198031050e004415f8007047622b44338043009f06c46994043895606c41a880f1009d004602084ab0d2a1a4c63481b106a2315c0788101189602340084033895600cc6348c5f06860d4435995a500520e74a1d403381d205940d880330572014c6998d290686) (q (ReplayFast.packedGroup 6 0x2fe4212812107f62e32065c785000202ec342863f00da1d9c0688b19019618bc0328b5481a312d43a68767103e00043d487a70fe6308c06889232356448431382a1030e00ec5c640d1ad7a1352065c00100da1d9c41789c911e655fc00d8b8d2df62cba05fc0010f0a0f5c5dc805d00da027c60380bb0d0a18fc34584b50ece2db435387f7139a272458c89270c5e019405f865f1af6029c26a92b908ca3e0427f96d3171502fe8d5863f180e2fe4090946725aa2e3205dcbb9017612d4000806d0ece1e1405f8bf90c861fd4764882f0c5e27344e480650c3246ac5aa9467030a4e3c0de8b8d0242037c5808b2f183a02cc33440bf8176000405f8027160102fe3c280010c22001c03687670c962c643f985d5184502ee036876700021e145b687f701762fe430880072bb20f5c3258ba6817701b40008b6d0bfe1d9c2ba8b07160202ec5e78b8c8177000403687670bfe2db42ba8b071602190c3fb881f0f0a0ee41fa8307078a3b24417818516c2272c4e480650c3623cc5aa81bd037650cc7a3812f0b5a16bc597899b01fe02cc3af8451021d027e000878500ba1d340368767103e47ccbb18b8d07ae0fdc04f8b55019603449a986871af6367c32b854309621a245fc8b2f0fea474c49489cd0176126c611801b08863e540c080be81a300048f98b8d0f0a5d8c1eb805d013e032c5aa84a901a2034c89686111786368a069c00100da1e141eb83f70ece2fe48e989c911e650cc00d8b2e81a3000403691f3171a1e14bb183d700ba027c065867f0106009425485ff16aa1d9c5b6810b246a2fe43288141160e3fdc2b783db225618b45978bc31de9032e0008b5500da0fdc3c2805d0e9a207c342868b0c7e196432b853f1af65dec5fc84b10d1226cc3fa8b2f139a24a424d80bb184626942218f95017f5d4c5419152813f01b400087852ec60f5c8f98b8d07ee1d3440f809f0d0a18fc32c86571af62fe425889b30fea27344e5849b11be308c07e8b6d060e050458b836c813f1e140008065000e01b4bb183d723e62e341fb874d0ece207c2ff809f26a61a1c6bd8d9f0cae12c45fc89b30ae22734583849b16da03f4611409f8cfe12a4af68083013e3d7c9b68004813f008406980d102fe1302036c001185900de15180371e7d006e20196ea801b157c2b282c28003210400d800d160a0004331929b06e22f3c30a8f8d0f1a1a1c07882c2804f1014213400180362104013822d0f0a35ec0068b0517f61fbc036806524322d6493e8c0b0fb212e43208575179e2e4418280010d0e1a14254809f01922ccc15180be81930ab42b6842708561014ba940bf96b22e441828b3319fa1d3c0049448813f2b1c56183d907da1ae4599818b03121d3c15194490d261a546bc40019082006c0068b05004e01b43c28d7b2432302c25c8bcf17222fec2ba864100ca2d643ec927d0b261fbc1168ac71586027c2ff86030c0a1a2c05f83d907da1ae4599818b03121d3c151807128921a4c34a884506be241c2268000817f210400d800d2bb22c1204fc84100360034582802700da1e146bd921918162fec2ba864100ca2d643ec927d0b261fbc1169005077212e45638ac3166633f43a782a328921a4c34a86b903160624422889712c6084c6b98d6f0c7a19fcbb5406d9082006c0068b0517f61e140138d7b000e0eec5e787d717223e3441184050c6a2d64182806d0c7e1f44613809f0762052c1c4409f8f0a210400d800d160a01b45e78f8d000e1f5c0138d7b17f62e4431a8b59060a208c1dd863f0fa2309c403865d18161fbc04f867f0c3a4b8425290c900ba48842a18e531419027e605868b013e48846de8104813f395c506406d9082006c0068b05179e3e34b6f84052dd9009e420801b001a2c14333806d179e3e3401380d51319009e420801b001a2c1433380272dbe01b6420801b001a2c140138667048a1a14254855b0c360b0c06a84090419009e420801b001a2c14333929b1082006c0068b05179e210400d800d160a19dc7c6400d9082006c0138c0b23ea210400d809f16b200341ad80271816042c5fd81410f0a3e345c8913f07e635ec0368a9b11c22374493898511e658dca1983c116660ab402e8d5d0176110c8a997531f2a0a542b6954d0d15027e006801b06b6027c420801b004e4c1460540a78b6a07042788bc6807b0c0c3ec88210fe205042ba8a9b11ba46ac67a89a6804f210400d8027006a2e42013c00d06b6210400d8ac715861e141dc8f8d004e18440538b590d0a1a2c31f865f0a7e35ec116803d19fa4cc434e8442807b12e41cd87d907e60c1c06581870fe24c8447b88f511f2249c46988df10a6144c01e832f15360dac25d80bf043603e44fa40a7801a0d6c00d83b9013f01947c6402787e60c1c0c388210c3e1fc429e8bfb0aea03ec9b4881112822902006c01b10822dbc04f8c2701fa210400d802718161e140068007013e309c5b780c9238635ec0538b912cfe25848fd8b59060a26945998cfd26e9032600d884116de027c61380c9081e2e42064c84100361e140068007004e302c5b7809f184e201c0648b272cfe2ecc5e685530ef61a2c970817b0302100c1c440c99082006c0138bfb0fde00341dd87850a7a001c5b7809f184e256c4a196bd2321003603288410036009c60580a71722061c93e809f184e2dbc0e18b590fb2) (ReplayFast.packedGroup 6 0x5f408640db895a060400e40d5884e10a41f583b681a7366c2bb40d1904e287c3dc80b881974ebc5d040a5852a5532016c3170059021e04380db10ca0292064c7eb07f24cf449489cb039a1c5205fc6bd236a11e432f82748177004c09a80490b7502de3bb8dea81570c6ca20925081371dc400e870b2e51022ea9989f10e6a5542038d2a1143101b641080fa80d754447d4871680cb1a443f6858a80bb194c045405b899e1d143de80050c2e01a4138928b1066054c135802a80a3026caad404b8ec63b44879403fa8b2195c08a810680773c6c9f44037806e36345de8a5d179900de5778a59160900360ef92a1022d00263ce84a10db60a5c36a8ec2800f501424085690f39000600380010012495c5fc4009800e00040048b8d0802003498c8bca801b00040258b01000e00245c684012402308c01d92472716061432d8c0714aa1e2407940098002001c92380370002001c9ad8b6d24ae2fe40258b0100120c1c8a387e9248e18fc01f8c2315722af40c38575001a4da44a080ab172a2f2a025c0010232001a01fd2e5000d00ee00380010eca4b9461140378cb6301a006c141030e01442ba936904ba22544a081ef03da29042e880dd00b500261f9935b16d9001e000878500da1d9c02e803b006e001c0258b8d001a301ca2a966117f24a0c1eb87f50ae20fdc8e989c911e600240328b5507b600fc597872901d602da032c00100da1d9c3c28037000e012c5c6805d001a301cb30803b28aa4a0c1eb8bf90fea15c41fb91d3139223cc03289cb128635ec9988b2f228a2db40558b0719aa308c2ff81850efa1a2c0de84f303590026000806d0ece1e1401b800700962e3402e800d180e598401d945525060f5c5fc87f50ae20fdc8e989c911e60194004803f16aa4cc4597944f228a2db2032c3f707b20facb4a8b55007f1f7c969400d800201b40258b8d0f0a00dc003803b1af601743b3881f0972191c2b9803f07b20fac1f68b55165e1f7c182874f0546290c0388c2313361d740328b0100d60fd45b68bbb001901ae15184b9103e50ccb5f91fb13921cb2032c3f713710036403911904f24ba421c800d09ed00fe000806d00962e3401f83f72bb22c0201fc0010f0a00ec6bd806d0c8e12e40258b8d006e001c02e8767007e2db40329289136630643d38bf918462eec1eb967f12ba4cc49578b2e80cb1e140008037000e15cc01d8d7b00da191c25c804b171a01743b389cd139246acb3f86271602061409f95f516aa037c597403f8f0a000401b80070ae600ec6bd806d0c8e12e40258b8d00ba1d9c40f87f7060e20bc4e689c9007e4da458081852e7657d46ed81bb165e1d3c15180df2ce645cc5aa8c23133604c409681230325012e3c28001006e001c01d8d7b00da2f3c1f191f3255a0f5c6038b6d267a27248d58039a60658a201bc0010f0a00ec6bd806d009600dc5c683e323e6301c32380390d4e2f3c580403980021e1401d8d7b00da00dc5c683e300ba47cc60386470972012c5b687f7055a2cbc0328b550b26134c3b3881f139a272c4e49249124e46ac03580390dce448c41f857508925182035d1f3180e134c4cd80f71e562fe4a349420806f01b4000804b16da0fd401b404b800201741568b2f0e9e01945aa8785007635ec0368767103e4ab45c682a307b600dc41683f7160259844d08c0717f212e44f3807118461c944cd4037800201945aa805d055a2cbc1ed8785007635ec269806d235250cc47b8bf9118a00dc07b403b80ba000403687670f0a154cae982450d0e1a2c60383d70c7e197c2ff8bf90fea15d45838b6d009601948e58b55182e1f7434792d3171a0f8c01d938507f60ad415b87d3032e03ba025c06d00021d9c3c2805d0aa61a2c2ff824507ae1a1c32f8bf92ba6301c2ba8b0716da012c3ae91e908aa24b430e83c916aa01ac5c6809f87ee061c794406b87c60fec4ca404b800201742a986870cbe1e14345806d0ece17fc12283d717f2574c6038575160e2db43fa863f182e1a3c421806b0fa600ec5c6804b25a60f648a28b5480d700040368c1710861a3c02e85530d0e197c3c2868b1e3a4dbc7af87670bfe09141eb8bf92ba6301c2ba8b0716da1fd4aef8b2f103e51c449684a52c2e5a5c1e486690052308c66d8b5504a21b9c11b89731f160c84857405d800201b405d8b01013e0f643c2805d0e9a1d9c40f83e307d60fb45c68b55165e0a8c05f8bf90fea03245b684050196033c6bd8c251846578c88c802908761194974806b09aa265c603892512461eb44a191ab1e5e17344c787bd0bfe16cc31740cf8cce3c8406a814b148e105c34340cb8c8619346039179179503263fa944f07ea47ec8d489d1179620bc8bc8643180d02fe15183050cc60dc4b63929b180e001c25a85730fbe480c52181851846033c6bd86470d120fc41fa8be48177027c000878500ba01b43b380bb171a0fdc05f83eb07da2d54597808b2df62f2c8fd89d10d4e474c60c8bf92386308a05fc64b0ca20c2c6cf40bb87c6027e000878500ba01b404f8c07096a02ec34586850c7e2ee405f83710cce2fe46bd87f50aea3b244d98bcf0c5e272c4e48b8d00ca46ac5aa86270d12274c0c28b2f133606f406480b30ebe11d425592a4817f2ee43c2800100ba01b404f8c0701761a1434584b50ece0f5c05f80cb1796155c2ad865f0cd2)))) (q (q (ReplayFast.packedGroup 6 0x120e5cdf30009071e3c28bc2838b35ac00241bf9b9e00120dbcb79000906b6ba38004835709c400241a998d600120d1c4bf00090686baf8004833f5aec002419ba7d600120cbd6e30009064eb9280048323168c002418b929200120c4d749000905d65a3800482e708bc002416fa27a00120b5d635000905a6a48800482cb47540024163ae7e00120aed6ef0009055eb4f800482ab1e640024153abba00120a6c7b9000901a60348004829753cc0024149a4ce00120a3d24b00090516381800482871c3c002413f8e16001209ec709000904ee3c98004825b1e4400241258eee001208dc775000904563b8800482271d6c00241098eb2001207ec757000903be2b1800481c3155400240db8ab20012064c56b000903162b48004817b1e6c00240a78f3a0012051c3eb01c102763f092a880cb1864096401983d2006201ec29d01b500e60b88142804f1634af14005807a00e401383df0072009c6148005180a00f45c482d9071a30ac57f87eb228a03f41ec869911f5009e0028c05007a028c3088be70ae630a401c82d918561fac5a887d900ca029c57f8663179e0554202809d04122e240138bc9030a0c141ec8f30814f0014602803d014618445f38573185200e416c8c2b0fd6019401a8b8907ee061c05e89591791028e01c803d06e22bfc9568039185200f416c8c2b0fd62e240028c0508065bac3428d690cbe23ec3b78bc880732dac01e8c290fe2028c61580390cbe029c57f83f90d0a02f601e865f00ca001460286110f8a2f9c34c8b1925622eb2053c09d007330a40518109179e00f45e480390c22164c0518c2b16d62bfc99e89cb11be234c4e6892707f2001460284b90ede30a408487f100ca2ab493c83e30d162d44053853f06061f646938a9b02360324494851119760cc405e827f07fa03148394039814630ac5b58aff267a27248d58005180a30a4084803917cd028e92b803c80cb019457f8005180a447c61586471792027688f8c2b007a30a45e78677068901960028c05007a192432580651855001601e8657007a001401e840301dd019633a8bc8807b00f45b58bf70806019457f811316a204946158651027604f45c483f7027e027460f89a522322cac23296fb235223d45e4894318521ec489f8be6813b2bfc1fb865116a230644e488f32df62cac08a82a70146027209fc1251856019457f813d17120fdc09d8bf7007a2dac12d827904e6307c36783ff179104f68fa813b97ee019457f81251856044c5a8803d16d6301404f92ad1711044e01e8b6b0756100c212831f0225019601e8b6b08065b6403241398d1e5ae2032cbf716a2049461587f5007a2dac8df8b89060a208c61487d9027204ec5e48065180a065490c852917ce200460f406597ee00f45b591bf16a2049461587f518521f6409c813b0386100cb758bc909722fdc2ba876f16a21f643fa8b89060a208c01e8b6b165635a415186b90316062403287490e3a1d4c4818905182626144a3813d1e76307a09ecd890f7a3cba032cb6b155a2ac4a2480650d261a5460f884d109209e445e889b04ce084c6a9413b97122d441829179082a5ce49b28c05175a06146b48575096a1ae2092c03d26b62daa01ec125007a2f3c57f41398c8619346029179179104961ad8125007a447c57f403d807a01ec615403d87f22fdc3288141185204e45a88b9711c6237c4a389cb2d4a26cc5f38bc9227e00f209cc35b18524d0c1a2403d97ee30140cd8b8907f219449a1895f16a2061401e8c2882631fac3fa8bf8825b15a4345412996b22cd459c4125821230a2091c6871d8a368a021cbd317de010c5f9412186fe4ae208fc8311f9904762ac940c8233205426c411782e205d4848411587da2caa089c3eb16a1043e1f78bcc8217285426e84d71d2102ceb30965c815f0a9c1f6875f05c20b74123824d016602bc08941078e8a5c7207fc1ab0f9503ee07d971101fe00d456a40ff81f65c941dc807b01f62bdc73b8acb01fe4db456840ff96023cfc37493fb15f903ee07d810b00f639dc08396710eee26945db841901fe1c5a085c1070eb62cfa083c07b160a2c043728acb0eee03ec57b810715a220fc4b9897d12fe236479f8ad507fa2cfc21383dd0f260f648ec86ab098a2bf488c8ad2820f01ec9a1936d1ced03fe3bb840304da291c37091d10e86343a07dc07b07ae1d5c8ea8b3f0ad215ac1618e7681975bac1f680ca81f311649318d23016a19c207bc65f06d211ca079c0311d3903c607890231e5a078484940f193523512076c06923a902fe2ac80be81ab41147f081cd1e6d02663ad9267054e1ddcb9295d905c226745db80ed2d9101ee205807a81030dcc5ea407ba6c203cc9ad800101aa271403d935b223e480498c8e6f01f203c406b8021056654fc8ed407ba23e4d6c3c09201263201ec040809905a5035621480f726c24d6c95e87c10f02447c98c882502fa4c6c06a9753052a1b8468782ea81ef03dc6f992370cfe03e63c092010f363e9c3ce82970dc103de98c911f26b61e0441280f70c3603e421480d500f20a543708d0e81f310a4b2f82d281ef4d6c0009361138a03ce3e183e3253903be2c380830b7a18b2075c19d0a0903868ea868d085500fe01f800481bf115c099801c819710ac17a875b29221dcc9338069003a31340658ec08033079c00c40dd8362) (ReplayFast.packedGroup 6 0x1aa44bb85d10a2a151411986eb00a5009e008804f104e201c022802713d50116000802b0036164c02f8263088e201c00880950182081c0f48275015627bc4b988f1255a0114114826b02da411a02fc00102ad013e03f80108057004403f8001002200ac983859301de08840d982308057000400881090b1e163402780e12e66078c015404f8002083c06085930022161c139822f0b1a163c3e0856f0f76090c104805f009e089c6ac89cf0dca098c0cb81e300021034110404f8002042408a804f04ee06a4058802a841f0254008c00104861f5c956822903e215cc133859326da07a40088305035a03f40ae8209044e4d9c4ad967f041e0302120ccf9018102ce0598b8281d7056407541138c22090201fc3ed022600fc062823183fe1a2a0b8c081011d044e00081130145042e08581cd0462135c50b4159802e19fc0b8407b80f6056202fc07b00bd019603d8064825301ec094404380f6010a13ac07b2c75023e03d808e806f01ec01b408d80f60232063c07b018d003e03d800e802301ec008427380f60eea138c07b09cd09b603d8acc84d701ec67e426980f61342133c07b24f9099603d8ac684c701ec60d426180f62b0a12fc07b1015097603d867c84b301ec5f5425380f62dba121c07b185908be03d8bfa845301ec5c8422780f6309a104c07b1799081e03d8b3283e301ec60541e980f62d620eac07b178903ae3f08f4d009204bc07541558a7e05520d4c14503524ba40f4414182822fe20e8c0231d7602e40dc41cb803600ec02586730e3601bc0e4d241051a3e3a0e3c0010302072c30e40339d7a3a640198e9083834fa40f841bb98f614ca0b6c16d286506563358d3083131b940a3416d83924c320b1c07b07c9056631f80170119048e25884b51779006e00d807b176500fe01f8442819f0fb404c84428037048c5ae801b26da2cea00dc16316e2033c06083f702b22e740918b5d013e2e7c0c38b93003646a458940cf8002048c5ae80cf0226083a067c12316ba05b40678b9282db048c5ae8095173e12e400084b702da0ec41d7806882db048c5ae8baf02c62dc458982a302b22e7404a8b9f0aea12dc107820b07561d2407e8bab1676094c1828a4282c7048c9568b5c82b3000403f8b9f02c603045d787eb02b2048c5ae92ad16e223ec1ec8403084d058e0918b5d0cc612dc1d883af00d21a1a0acc7670ed61dbc5d580bf1725048e1ad882b006a3ad2083c1230d09034e09980c125361a140ac892d143205b426e80d2820b02f405380fd2881032e1f880148167040c5b340958cba005a03fc657002d01e674781cd1ce9016e1438086807f0ec40654025838210ac09a8bdc803301e409281f4802f005c01f95ed2236020c34386852d36185c3f3800100b6090c0344017810600840c380b3002e0bec06b4017804a02cc03f8083002e00640838269012a1cd400080ec812b03041138a1900fe061c8ff862d2c9a0254343868500d2041478484a901a6071c0ea4107855e08a408395e680330094059807f1842041c8ff96de802f0094af68083004202cc060801900fe209c923840305b6202c00b85812dbd01fe0c38083004201dc06b80c1159e02541138a1900fe57b4342861b030200040b1845b01a6166c5cd81d1085502ce04182af004a209c90c81952cea082410387bb0f9e1f041728229016606244458684831357ac1a6822e816706540dc81bb059e02ca012c02524321a1c342817b2b89009604180252c0e1a120c3c001031101b632281870aea1fbc183806d02820fcc9b488dd1282173a129c7d90faa2d2a126c01f1ae102062c98637010104f609f813d0039092668c804a83a306cc0e841d58b362e6c0e8c4dd02db58ac6fe81d103aa39a200cc01902d9091e3f386c8848b41547508f2320860afc043410f9f1e4cfa02fc10f07de017a0ebd28703c100660eb801883a7074c7cd4241a57a16d47c08433177d006600c8f0103aa3f420b6c16d1df508fe77589c11eed08f62e38bf88477161498b41af980e2ebc31b8be882e3209c0b895330e7600040a541718c5600040a64117822e1e3c836416d94223a020b3c2270181048606092b9035e089a08bc17102ce045c0b68d7d1fba04847be409b8226063c04d41eb827629ea0ebc01903ae07ac77b423981aa074c0e78ef8846b220c7cb423195e208c40e68f4f09ba3d52118c10b201d08be0ca865d2cc21ffc10340fb96122c3c0818b2e8183000407d40498cf60124097869b0b6501962c880c0800b0194002411d823a001205fc0bf000903fe07f800481f303e400240cb8196001207dc0fb000908b659e800481db03b4002409981320012115d21d0009028e0518004816f02dc002408b81160012068c0d1000908966dd80048137026c00240ab81560012028c051000900ee01d8004800f001c00240098012001202dc05b0009088e4fc8004818f031c0024045808a0012110d6a30009063e0c78004843f259c002421b8ee600120a7c14f0009085e9878004842b32040024211976e0012107c4c7000908368e8800484172b6c00241ff8f4a00120fec68d000907e678d800483ef2dec00241f59d8600120f9cfa5000907c67c4800483df1cdc00241ed8ce200120f4d57b0009079e336800483c7288c00241e19a0200120efc56100090336066800483bb39cc00241db87a6)) (q (ReplayFast.packedGroup 6 0x1a1c345842908064ca450480c103de078400d802d00ee058430d861702fe50fc12e8ed71e2e08d40e58d05033a0344713810e8053000401680c900d200a433f817b265203040388538805300040348161005235dc6f38e0301d20722014c0010d0a01a40b0813b025a10ac1f183d9088610a4016831f143601140bb8133025606c49428049038602541b882030082017c58180291b6e014c02780072a921b5c9c181451956091a014c00128823c5412886b1028a00a4032405f800204ec06296a91e12051435781a504be1b22029c001269e3cb4756808720b9013e70991e31ede42e486f8edd00c640ea024c001018207ac51440458002110c09d812d14361a14034842b07c610a40c181b9040217e403f92852381010e5178c18805b00040c380db02361b940a5814901fa010c956802d17fa2c7c79f8b80805b000401686e501b6046c0a581490e9203f402180050fea4ab40f0840308525bb41ca8045013e030433380cd037501165c68b83161e08dc2598c10808700040a480fd01b6046c0a5802d030e1b9418f868b2a9610a421583f107c6099c1388011004e15d434787dd107e594c4b9945f16b500b600080db02361b9418f802d00861a2c0a581492a962c6c07e842908562fc41f883e32ca62dfa021c001023900b600080db0dca00b4021814902de5d3c07e80c1000a2c6c5f8883f12e623c4b7d92ad16fd010e0218001062a061c06d811b0dca068c0a481ef03c2006c07e84110092197c05f87e7008a14ca024c08d009d010e000802d01b6046c0c5814903c2053c00080fd0036061c372831f018201240218421009f2f445f88a0f17d9012600080fd030e036c08d865f017e03dc3f381c1269a14cc022831903b24bbc05040458002128440480fd0e661cfc035402d8002036c08d814a80574b5c5c64027800a02cc60b401181f600160028045006a000400880fd02ca0004016802b0486004401380c1009e089c11780010a7e025406d81f10246082432081190d95009e0008229005a089c015822f0486009c103801101fa0014129806d03e203e406d80a30036082402f81e8805700140158045806a058a016c00102ba0042015c001002203f43f0802b013a1164309946d03da077c05a84f880570004121801100560574113402b8002001412987f1002203f40c480110fc200b401582b3055e1844024402d804e081c1518035045100ae000801b005a009c10387550d2200ac0028253008a08243b68fd3224223dc4c086cd04b60834111803507e24fa4114943319aa07a40c281350371011600081ad002100b625884b5041206540f8402b9046099c8fa8228804f009c002934502c5009e05780118002033c13182430faa0044103800107d6001412982430fe24de49a18427072a07f4114816307e21a2c05390ff0bfe1b940c2881d26163352008c011045e09d41318027006a09aa013c001000a094c12187f103d20e6c3ee8303040e1d4c347826504c2131403982f711aa234437286f70dd2231446d88f1044e05ac12d836f06d6032c114802710460a8c52f8101114e3d2c162821d05fa10bc044948e8023098c015802d00020014129820703d2090c26288d111e2236c46a88c506060e6c17b86f70fba1a3c0088229004e208c15180e714be517c7a580c30af202240c688c6805b00ac0f883d923e609aa015c00504a61ff40f487dd0606081c34788210aea517c3d988d111ca090c262826b0023032c5cb8bcf018100161218005045e00b40f88575255a08a402981e9060a208c3f787d900f6089c3489655120a24944a38011041212e4320876d08ce14444cc85cc8023000402981e90fb2001411787ef005a07c42ba92ad0452208c182807b044e1a4445389732caa256c00882590056006c25a8199008901ee000805303d21f64002822f0fde00b40f88575255a08a418288230022096408a8279033e0894372814504c61a3c4538973107e081c108809b1a46186c0b9886c805b00b40c38208805b0004956822900a607a418280050022096428182430fb200b41138115035601eca99818504f2067c112814525d2098c0c88d23003601a43a8814b04d609d4aeb802680f7000403d8807022a1cd426184cd0c5610e413b8505031e04bc045823a80f7201c0418f3923fd00b6000805303d20014117802d04c61f944c08975163a081c10b800100a607a40168263000a08bc3f2898112ea2c7410386e900220964413801b0ea21a9421f809502b2348c0db8125029a064c0eb81f9195a5da2016c001002209642c0805303d2001411792ad04521f844dd801b00be081c0ac80eb0b6e16cc0db802d01bd017e00084b108ce1db4348830510460a8c1ed875517322294451818523fa46644f89533135e18fc39d86e502aa1442029c011223a0962027c0f9003501160b780c0807f0004116402b800205d40e2815304c610fc8918206804f07a4114820704d64c32002c0010022096430881b7000a0b0a008c011030e0004013804f0b2600fa013c001009e08bc015801b04120044103809500f6009c113869108ce1db402280fd04861ec44a2970501fe08a2022c027044e004404a80c1009e01ec103822f041200ac00d826104c601149568228808b111c3ed876d08ce1fe434887550ae212c441182a31e925c145ef813912e625148fe84310612) (q (ReplayFast.packedGroup 6 0x76000819b0446006415d814701fa030405380c50192087c00d807f0226074422d817109f601347a182192b16030a00cd2b9037244c454a807d00fe17b4754945104f5003e0008007028e03f4399812507c60fb406080a70cfe0314064821f063e3b149f481b51ae2085400f831d0b6a1f9c00785e702be17bc364400f94520cd4758859b011d002e003842b003a000421580a7018a032410f8a89008e0a540cd814704464e9cad681bc800f0004003801900ee06040be81730016107c00e8a88801700040168007003206040b9801b063e01dc0b083b102f205f40058123000a1a1431f868b0a7e1b9400a84272dd6004427183d9005e009c0a2800f0d9600a41b88b6300ae2dfa014c0c1048256ac014402f884e0f64003801907625bac00a8011072a1b9479f82f706062d6a014c0010036070c72180c7022605c2005c00102e61a2c09d812d053a1a14413809523ea030400e8a891436107c0dc805100163534014805903a639a40e78e6c805303040d38029005e0afc11c8f1f03ca047a017c0c116120fe413640298002035415f828700b63a0c792401d80020fb404c401980020c7c003829d076e01a434584ad007a0064105821a800f001c04a80c1007e006c21583e3088600b4002801d17962e3402e8b2e803b001c03f8005012a030421583e308520fc4016801d16ee2dfc4d989cb0806237c5cb8b5a803b001c0028095018200fc00d842b07c610a4221802d0206100c008805d16bd001e942803f0036007421583e3005a05c4003863f2536482c00240099ed6056c12681b8800f000421583e3007e006c00e8171000e03242218029005e07440498001005e10ac1f1803f003600740b88007018e4774004402f805210ac1f1803f003600740b884290012186c0c182010d0900260008009000d00a6000842b07c600fc00d801d02e2001c0998009808201a2003c001007e006c00e842b07c6110c214802d063e078434586870012001c101803b0e3600a401780d708060b94018807f1ebe164ca9981b106aa00dc10c8eb909b6383a01bc71b112e226444e88b510fa23340198ecd0496136c9ef8e88806700047bf82fc806309743088170805f080c00f8097037205fc09b810d0c220972014c001024a0412003c001005a10a400e81e10d161a1c004803f0036110c18f8007288233c414d8251020a0084014807702fe02e40dc80450ce500a6000801903cd00260bd8036800f000418f8443000e0024014824f003a1a2c01f842b1d6e086444b889d110e233401782fd1d9900be00084ad003605fc0da81b1006203d4025806f19c200e401984dd057e42c2004ca7921420a248684007800200a4127801d0d0e1a2c0f0803f003610ac214802d09ae010c0298037000e38ac0048049005e06d41aa804e805f331c124400988560184244802f036a049a003c001005a10a400e81e10d161a1c01f80290086014c01b801b09ae093c21583e30dca00242ec8e3b28e6001c0a2813d0dae03d40d981b51d620d542a6878304260e3c44e88cd00aa48f42a0805f05fe018c79f8b7680c72dd45b381d502062f0202fd0cd1f260ca484e405580c23dfc02440538002093c343868b0036110c214807702c2185c0bd817f009e57842968023017a02e4292804582160112027c54d09ae38ac01780610092345414390a6809343346cb909c8087000401f801b003a136c014824f0d0e1a2c2218429005a0774021804f00ee058430d817b02fe0864b0e802f100622740118061126202e42a785090091013e000802d003a00fc014804303ba093c343868b03c2006c2158429006e00c47158355005e200c10c8061113a24c42a78509219e365c84f40438002077400d84db049e1a1c34581e1085610a4021803700620d54017821900c20a1c146889d1e6a42a44988d64806300040da85ad01ea079ca1f402f80020d5410c889d1262013c017803100aa3e1c6b28eec809f0d5410c889910fa227471584db08560f8c214923d1466150402481b30f56030404a84b70102013c7b68e951de1013ea9193cb1f7d01260dc8079008b07ec06040438002093c34584ad0d0e110c214807d00ee058430d817b02fe0864a1f961d113a07cc01180b90daa06e473f8f7f03f628cc03c80c080530074345803f0036110c215802d08f6010c02280751d723d6c26d84d71c1e0124027802900ee186c05c80232c39013e8319046805300040168429003a07843458687006e117401f847b008610ac02280751d723d6c00d84d70092136c70781b3049e077401485931c7e12247bd906480530004014943e809300047ba81dd047d0116000801b02fe06d407a867303ce16b4a1f4043800211ec00e86870d16078401f801b085610a4016831f02c200dc1aa81b5036219cc122810d0b5a0e7c0d7403784021774a6f825c803b0004116801d006e005c31f8042806f4ca400e802d006e010e9428041800200140a1813f08560f8c21483f108861b9400880270086003a014c0fd02c9006600081150d1612b400c401d800200a434584ad0d0e110c2158429063e04940b28403265207cc0fa81050e6603045048041003a011403f86110bb2176c3f386e30ba60b940a88a28808b000406c8db70d0e1a2c0f0842b005a09747af953303621ab476b8f17021e08d2020c001063e110c09281051b6e) (ReplayFast.packedGroup 5 0x800326f207f4343863f007e006c9b6934303de0fac053868b007a08ac0088755095a1b9421383f10766004c002812503e6009c3478007030e01fc27181ff02621dbc09a8581105e16ec4e6843f24925c1401540078002000c9b6934326f207f4053868b095a0ecc09281f3004e0facaec86870c7e07bc01e822b0dca00fc00d800504e2283c5b090ff004a02447548ebb015a02ea001c003000200d4094928508060ec41d780ed00d203f456b81db0d15000e00192850002000c00383b1075e01a405340038002001c18f821f014e068406d80030852109cb7580090016003c006809501ba0902006c001000e087c053800308525bac004800b001e109c00a80c50192066c00b800d0371005e00080c901b64fa40da82050051003e33f817917b206e46b8801f25960dc40ad400d808e0a54106400b8002001c05380090006032406d95ab037d002600080030852001c0cd831f0d0a029410640038002001c05380c9043e0c7c00186850012553420f8169151200343088107079e002a006c001000e029c00186850012107c10f80c9063e55340b48a8901b6006c0e38f6300163da4204812f2542034a005c1bd2e7a4fa409040098002001c05380030d0a087c215844300163b149f481b5001a184430d80092e7a059a006c001000e087c221800b27d2029c762842b07c6000c00b801b02e203c420480c08017000421583e3000e029c0018685002e036c10f801b028e4ca439980fd0182002c00687e702e2044450c8a6d0a71003600080c1000e029c0018685002e032406d821f063e1844134892f1c5a045c006800105fa233c44f8219212e41b47ee8817028248ca005c0171c261c4c0b8861104d1000e0008007014e031410f801b063e19fc20480c100160fb41f1841f028e1ccc07e800f003256b4172955b0372008c0108085063a4ae40fb82571ac20a7c03481330fce000c00e8e1302e201fc01680e501d202a47438eab047a3a9a016c4c901c6360474b401d8bf6331c6d5801d1bba39ac7ae923d10ce4164a8c8e9e803b00046d58033256a233c94c907a80330004204800b083e0f8c0078007028e03f41f680c1014e19fc0cd821f063e088c15d831b192e00646b0801d0362347417e88cf113e086422e80f3143a4ad424c848d1ef221b4843401d8002002c20f8007014e19fc20483e3001e066c11180191ac20c7c0a380fd07da0c6c64b82bb018203140d0821f037239fc0c18069016e09bc00e80c72b82019c3148e2b087a118c2c9802d00ea200c12a923d039a1264246900c805b00047158e7f1ac20aec00382fd256a233c44f82191c4609147748f9f1bed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34602 : (runProg 6 (evenMask 217) (s34602,get4 s34602 0) p34602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h88 h96 h110 h112 h124 h126
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34602 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3037 121),Z7266,(R u1 Z5 1)⟩,⟨Z750,Z4310,Z750,Z750⟩,⟨(R u96 Z1583 96),(R (R Z5830 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2245,(R Z6518 u110 110),Z2245,Z2245⟩⟩,⟨⟨(R u68 Z173 68),Z3417,(R (R Z7464 u80 80) u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),Z4620,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,Z6018,Z1816,Z1816⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6737,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3620,Z7785,(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1235,Z1235⟩,⟨(R Z1976 u110 110),(R Z6186 u88 88),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2691,Z6908,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z592 68),Z3786,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1381,(R (R Z5564 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u121 Z2115 121),(R Z6342 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7083 u88 88),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 (R u53 Z3122 53) 57),(R Z7301 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5865,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨Z2299,Z6561,Z2299,Z2299⟩⟩,⟨⟨Z225,Z3475,(R Z7506 u88 88),Z225⟩,⟨Z1023,Z4696,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6061,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2573,(R Z6782 u80 80),Z2573,Z2573⟩⟩,⟨⟨(R Z461 u14 14),Z3677,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1291,Z5171,Z1291,Z1291⟩,⟨Z2010,Z6225,Z2010,Z2010⟩,⟨(R u53 Z2726 53),(R (R Z6934 u80 80) u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z637,Z3823,Z637,Z637⟩,⟨(R Z1415 u32 32),Z5693,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2160,(R Z6385 u110 110),Z2160,Z2160⟩,⟨(R u57 Z2916 57),Z7126,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3269 64),(R (R Z7399 u80 80) u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨Z892,Z4534,Z892,Z892⟩,⟨Z1720,Z5918,Z1720,Z1720⟩,⟨Z2412,Z6621,Z2412,Z2412⟩⟩,⟨⟨(R Z302 u23 23),Z3527,(R Z7567 u88 88),(R Z302 u23 23)⟩,⟨Z1090,(R Z4728 u124 124),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z6109 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2611,(R Z6823 u88 88),Z2611,Z2611⟩⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨Z1325,Z5382,Z1325,Z1325⟩,⟨Z2031,Z6265,Z2031,Z2031⟩,⟨(R u117 Z2748 117),(R Z6976 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z3868,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1471,(R Z5740 u124 124),Z1471,Z1471⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7182,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,(R (R Z7432 u80 80) u88 88),(R u4 Z157 4)⟩,⟨(R Z940 u23 23),(R (R Z4584 u62 62) u126 126),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨(R u112 Z2433 112),(R Z6693 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3577,(R Z7671 u88 88),(R u4 Z341 4)⟩,⟨(R Z1128 u88 88),Z5011,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨Z2662,(R Z6874 u110 110),Z2662,Z2662⟩⟩,⟨⟨Z546,Z3741,Z546,Z546⟩,⟨Z1349,(R (R Z5471 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2068,(R Z6310 u80 80),Z2068,Z2068⟩,⟨(R u117 Z2789 117),(R Z7041 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,⟨(R u96 Z1528 96),(R Z5780 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2224,(R Z6474 u88 88),Z2224,Z2224⟩,⟨(R u121 Z2980 121),Z7206,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3041 121),Z7270,(R u1 Z13 1)⟩,⟨(R Z754 u80 80),(R (R Z4362 u62 62) u126 126),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u96 (R u87 Z1587 87) 96),(R Z5836 u124 124),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨(R Z2264 u48 48),Z6525,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3424,(R (R Z7470 u80 80) u110 110),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),Z4636,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z6030,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z6752 u88 88),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3633,Z7806,(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R (R Z5100 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1984,Z6194,Z1984,Z1984⟩,⟨Z2698,(R Z6913 u110 110),Z2698,Z2698⟩⟩,⟨⟨Z618,Z3793,Z618,Z618⟩,⟨Z1388,(R (R Z5582 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u121 Z2123 121),(R Z6354 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2876 64),(R Z7091 u110 110),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z3149 117) 121),(R Z7334 u88 88),(R u65 Z33 65)⟩,⟨Z859,(R (R Z4506 u62 62) u126 126),Z859,Z859⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R (R Z5869 u62 62) u124 124) u126 126),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2334,Z6581,Z2334,Z2334⟩⟩,⟨⟨Z251,Z3488,Z7515,Z251⟩,⟨(R u117 Z1056 117),(R (R Z4704 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z6073,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,(R Z6787 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R Z466 u14 14),Z3686,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1302,Z5186,Z1302,Z1302⟩,⟨Z2014,Z6237,Z2014,Z2014⟩,⟨(R u53 Z2732 53),(R Z6939 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z641,Z3837,Z641,Z641⟩,⟨(R Z1420 u32 32),(R Z5699 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2171,(R Z6401 u88 88),Z2171,Z2171⟩,⟨(R u57 Z2921 57),Z7153,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3321,(R Z7404 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z899,(R (R Z4546 u62 62) u126 126),Z899,Z899⟩,⟨Z1734,Z5946,Z1734,Z1734⟩,⟨Z2416,Z6634,Z2416,Z2416⟩⟩,⟨⟨(R u87 Z310 87),Z3546,(R Z7608 u110 110),(R u87 Z310 87)⟩,⟨Z1107,(R (R Z4732 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z6117,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6829,Z2623,Z2623⟩⟩,⟨⟨Z518,Z3724,Z518,Z518⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨(R Z2051 u48 48),(R Z6277 u110 110),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2753,Z6989,Z2753,Z2753⟩⟩,⟨⟨Z708,Z3882,Z708,Z708⟩,⟨Z1479,(R (R Z5748 u62 62) u126 126),Z1479,Z1479⟩,⟨Z2206,(R Z6449 u88 88),Z2206,Z2206⟩,⟨(R u121 Z2941 121),Z7186,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,(R Z7439 u80 80),(R u68 Z161 68)⟩,⟨(R u87 Z944 87),Z4592,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1787,Z5985,Z1787,Z1787⟩,⟨(R u112 Z2437 112),Z6714,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3583,(R (R Z7683 u88 88) u110 110),(R u4 Z351 4)⟩,⟨(R u87 Z1175 87),Z5021,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1951,Z6157,Z1951,Z1951⟩,⟨Z2668,Z6885,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z555 4),Z3749,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1361,(R (R Z5501 u62 62) u126 126),Z1361,Z1361⟩,⟨(R u112 Z2073 112),(R Z6322 u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2809 53),Z7051,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z724,(R (R Z4114 u62 62) u126 126),Z724,Z724⟩,⟨(R u96 Z1537 96),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2230,(R Z6481 u88 88),Z2230,Z2230⟩,⟨Z2999,(R (R Z7234 u88 88) u110 110),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3064 64),Z7281,(R u65 Z21 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4414 u62 62) u126 126),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1591,Z5856,Z1591,Z1591⟩,⟨(R u112 Z2269 112),Z6537,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3430,(R Z7480 u80 80),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),Z4646,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z6041 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6758,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3642,(R Z7819 u110 110),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5114,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,Z6205,Z1998,Z1998⟩,⟨(R Z2713 u124 124),(R Z6920 u88 88),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u78 Z627 78),Z3799,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1392,(R (R Z5586 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2131,Z6362,Z2131,Z2131⟩,⟨Z2891,(R Z7107 u88 88),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3254,(R Z7341 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z873,Z4511,Z873,Z873⟩,⟨Z1680,Z5878,Z1680,Z1680⟩,⟨(R Z2345 u110 110),Z6602,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u78 Z263 78),Z3495,Z7540,(R u78 Z263 78)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4715 u62 62) u126 126),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1874 53),Z6082,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2601,(R Z6791 u80 80),Z2601,Z2601⟩⟩,⟨⟨(R u78 Z478 78),Z3692,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1312,(R Z5191 u124 124),Z1312,Z1312⟩,⟨Z2023,(R Z6246 u88 88),Z2023,Z2023⟩,⟨(R u117 Z2738 117),(R Z6944 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3854,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1426 96),(R Z5706 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨(R u57 Z2928 57),(R Z7167 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3331,(R Z7409 u80 80),(R u4 Z148 4)⟩,⟨Z911,Z4554,Z911,Z911⟩,⟨Z1744,Z5958,Z1744,Z1744⟩,⟨Z2420,Z6646,Z2420,Z2420⟩⟩,⟨⟨Z322,Z3563,(R Z7637 u88 88),Z322⟩,⟨Z1120,(R (R Z4950 u62 62) u126 126),Z1120,Z1120⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨Z2644,(R Z6835 u110 110),Z2644,Z2644⟩⟩,⟨⟨Z532,Z3729,Z532,Z532⟩,⟨Z1336,(R (R Z5413 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z2056 u48 48),(R Z6294 u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2759 53),Z7013,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z712,Z3886,Z712,Z712⟩,⟨Z1496,(R (R Z5759 u62 62) u126 126),Z1496,Z1496⟩,⟨Z2215,(R Z6457 u88 88),Z2215,Z2215⟩,⟨(R u121 Z2945 121),(R Z7193 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3384,(R Z7455 u80 80),(R u68 Z165 68)⟩,⟨Z952,Z4604,Z952,Z952⟩,⟨Z1791,Z5997,Z1791,Z1791⟩,⟨Z2441,Z6722,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z367 68),Z3589,Z7707,(R u68 Z367 68)⟩,⟨(R (R u87 Z1179 87) u88 88),Z5035,(R (R u87 Z1179 87) u88 88),(R (R u87 Z1179 87) u88 88)⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨Z2678,Z6894,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z563 4),Z3763,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z5530 u62 62) u126 126),Z1367,Z1367⟩,⟨(R u57 Z2086 57),(R Z6330 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2833 117),(R (R Z7070 u80 80) u88 88),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z742,Z4120,Z742,Z742⟩,⟨Z1553,(R (R Z5805 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2235,Z6493,Z2235,Z2235⟩,⟨(R u57 Z3003 57),Z7243,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3071 64),(R (R Z7295 u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4470,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1596 87),(R Z5861 u124 124),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 Z2279 112),Z6545,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3470,Z7490,(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),(R (R Z4686 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6049,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6773,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z436,Z3649,Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5155 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2005,Z6214,Z2005,Z2005⟩,⟨(R Z2717 u124 124),Z6926,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z632 78),Z3805,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1397,(R Z5669 u124 124),Z1397,Z1397⟩,⟨Z2151,Z6373,Z2151,Z2151⟩,⟨(R Z2908 u88 88),(R Z7116 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3259 u128 128),Z7368,(R u68 (R u65 Z64 65) 68)⟩,⟨Z885,Z4520,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5898,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6613 u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z277,Z3501,(R Z7548 u110 110),Z277⟩,⟨Z1076,(R (R (R Z4721 u62 62) u124 124) u126 126),Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6101,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,(R Z6802 u110 110),Z2607,Z2607⟩⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,⟨Z1317,(R (R Z5338 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2027,Z6254,Z2027,Z2027⟩,⟨(R u117 Z2742 117),Z6957,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z3861,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1447,(R (R Z5723 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2186,Z6421,Z2186,Z2186⟩,⟨(R u121 Z2932 121),Z7177,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,(R (R Z7426 u80 80) u88 88),(R u4 Z153 4)⟩,⟨Z916,Z4572,Z916,Z916⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨(R u112 Z2429 112),(R Z6674 u110 110),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3570,(R Z7661 u88 88),Z334⟩,⟨(R Z1124 u88 88),(R (R Z5000 u62 62) u126 126),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1937,Z6137,Z1937,Z1937⟩,⟨Z2648,(R Z6859 u110 110),Z2648,Z2648⟩⟩,⟨⟨Z541,Z3735,Z541,Z541⟩,⟨Z1340,(R (R Z5417 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u112 Z2064 112),(R (R Z6302 u80 80) u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2782 117),(R Z7031 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z716,Z4080,Z716,Z716⟩,⟨Z1500,Z5775,Z1500,Z1500⟩,⟨Z2220,(R Z6465 u88 88),Z2220,Z2220⟩,⟨(R u57 Z2950 57),(R Z7197 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3408,(R Z7459 u80 80),(R u68 Z169 68)⟩,⟨(R u87 Z961 87),(R Z4610 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1808,Z6009,Z1808,Z1808⟩,⟨Z2446,(R Z6727 u110 110),Z2446,Z2446⟩⟩,⟨⟨(R u1 Z389 1),Z3595,Z7730,(R u1 Z389 1)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5046,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R Z1972 u110 110),Z6178,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2684,Z6903,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z580 68),Z3780,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,Z5545,Z1373,Z1373⟩,⟨(R u57 Z2099 57),(R Z6337 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2843 117),(R Z7076 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z746,(R (R Z4183 u62 62) u126 126),Z746,Z746⟩,⟨Z1572,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1572,Z1572⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z7258,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3038 121),Z7267,(R u1 Z8 1)⟩,⟨Z751,Z4314,Z751,Z751⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5831,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2250,(R Z6520 u110 110),Z2250,Z2250⟩⟩,⟨⟨(R u68 Z174 68),Z3418,(R Z7465 u80 80),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z4626,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,Z6021,Z1817,Z1817⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6743,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩⟩,⟨⟨(R u1 Z402 1),Z3621,Z7797,(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5055 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z6189,Z1977,Z1977⟩,⟨Z2693,Z6909,Z2693,Z2693⟩⟩,⟨⟨(R Z595 u80 80),Z3787,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1384,(R (R Z5575 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z6349,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7084,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 (R u53 Z3123 53) 57),(R (R Z7303 u80 80) u110 110),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R (R Z5866 u62 62) u124 124) u126 126),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2316,Z6562,Z2316,Z2316⟩⟩,⟨⟨Z228,Z3477,(R (R Z7508 u88 88) u110 110),Z228⟩,⟨(R u53 Z1032 53),(R Z4700 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6062,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,(R Z6784 u80 80),Z2576,Z2576⟩⟩,⟨⟨(R Z462 u14 14),Z3682,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1296,Z5179,Z1296,Z1296⟩,⟨Z2011,Z6226,Z2011,Z2011⟩,⟨(R u53 Z2728 53),(R Z6935 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z638,Z3830,Z638,Z638⟩,⟨(R Z1416 u32 32),Z5694,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2161,Z6390,Z2161,Z2161⟩,⟨(R u57 Z2917 57),Z7143,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 (R (R (R Z3288 u32 32) u48 48) u62 62) 64),(R Z7400 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z894,Z4538,Z894,Z894⟩,⟨Z1723,Z5922,Z1723,Z1723⟩,⟨Z2413,Z6622,Z2413,Z2413⟩⟩,⟨⟨Z303,Z3530,(R Z7576 u88 88),Z303⟩,⟨Z1093,(R (R Z4729 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u117 Z1905 117),(R Z6110 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,(R (R Z6825 u88 88) u110 110),Z2613,Z2613⟩⟩,⟨⟨Z514,Z3719,Z514,Z514⟩,⟨Z1326,(R (R Z5388 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2033,Z6266,Z2033,Z2033⟩,⟨(R u117 Z2750 117),(R (R Z6978 u88 88) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z705,Z3875,Z705,Z705⟩,⟨Z1472,(R (R Z5741 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2195,(R Z6434 u110 110),Z2195,Z2195⟩,⟨(R u121 Z2938 121),Z7183,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3372,(R Z7436 u80 80),(R u4 Z158 4)⟩,⟨Z941,Z4586,Z941,Z941⟩,⟨Z1764,Z5977,Z1764,Z1764⟩,⟨(R u112 Z2434 112),(R Z6694 u110 110),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3578,(R (R Z7674 u88 88) u110 110),(R u4 Z345 4)⟩,⟨(R u87 Z1169 87),Z5012,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1947,Z6149,Z1947,Z1947⟩,⟨Z2665,Z6876,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z548 4),Z3742,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1355,(R (R Z5479 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u112 Z2070 112),(R Z6317 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2805 u126 126),Z7042,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z721,Z4108,Z721,Z721⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5781 u62 62) u126 126),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2225,(R (R Z6477 u88 88) u110 110),Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z7220,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3050 u124 124),Z7272,(R u1 Z15 1)⟩,⟨(R Z755 u80 80),(R (R Z4364 u62 62) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5837 u62 62) u126 126),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2265 u48 48),Z6526,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3425,(R Z7472 u80 80),(R u1 Z181 1)⟩,⟨(R u4 Z986 4),(R Z4640 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z6033,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z6755,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3637,(R Z7808 u110 110),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5101,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1985,Z6197,Z1985,Z1985⟩,⟨Z2699,Z6914,Z2699,Z2699⟩⟩,⟨⟨Z619,Z3794,Z619,Z619⟩,⟨Z1389,Z5583,Z1389,Z1389⟩,⟨(R u121 Z2125 121),Z6357,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z7093,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,(R Z7337 u88 88),(R u65 Z34 65)⟩,⟨Z864,(R (R Z4508 u62 62) u126 126),Z864,Z864⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R Z5871 u62 62) u126 126),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2336,Z6582,Z2336,Z2336⟩⟩,⟨⟨(R Z253 u14 14),Z3489,Z7516,(R Z253 u14 14)⟩,⟨(R u117 Z1058 117),Z4706,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6074,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2598,(R Z6788 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z467 78),Z3689,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1305,(R (R Z5188 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2018,Z6241,Z2018,Z2018⟩,⟨(R u53 Z2735 53),(R Z6940 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z644,Z3839,Z644,Z644⟩,⟨(R u96 Z1421 96),(R (R Z5700 u62 62) u126 126),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2176,(R Z6402 u88 88),Z2176,Z2176⟩,⟨(R u57 Z2922 57),Z7156,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3323,(R Z7405 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z901,(R (R Z4548 u62 62) u126 126),Z901,Z901⟩,⟨Z1735,Z5953,Z1735,Z1735⟩,⟨Z2417,(R Z6638 u110 110),Z2417,Z2417⟩⟩,⟨⟨(R u87 Z315 87),Z3547,(R Z7634 u88 88),(R u87 Z315 87)⟩,⟨Z1108,(R (R Z4919 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u117 Z1913 117),(R Z6121 u88 88),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z6831,Z2634,Z2634⟩⟩,⟨⟨Z525,Z3725,Z525,Z525⟩,⟨Z1330,(R (R Z5406 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2052 u48 48),Z6285,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2754 53),(R Z7005 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z709,Z3883,Z709,Z709⟩,⟨Z1481,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1481,Z1481⟩,⟨Z2207,(R Z6450 u88 88),Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z7188 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3378,(R (R Z7440 u80 80) u110 110),(R u68 Z162 68)⟩,⟨Z945,Z4598,Z945,Z945⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2438,Z6715,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z352 4),Z3585,(R Z7685 u88 88),(R u4 Z352 4)⟩,⟨(R (R u87 Z1176 87) u88 88),(R (R Z5027 u62 62) u126 126),(R (R u87 Z1176 87) u88 88),(R (R u87 Z1176 87) u88 88)⟩,⟨Z1954,Z6161,Z1954,Z1954⟩,⟨Z2669,(R Z6886 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z557 4),Z3750,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R (R Z5504 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u112 Z2076 112),(R Z6325 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2817 53),(R Z7053 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z725,(R (R Z4115 u62 62) u126 126),Z725,Z725⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5788 u62 62) u126 126),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2232,(R Z6482 u88 88),Z2232,Z2232⟩,⟨(R u57 Z3000 57),(R Z7235 u88 88),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3068,(R Z7283 u110 110),(R u65 Z22 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R Z4416 u62 62) u126 126),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1592,(R (R Z5858 u62 62) u126 126),Z1592,Z1592⟩,⟨Z2272,Z6538,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z207 65),Z3441,(R (R Z7483 u80 80) u110 110),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),Z4648,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z6042 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6760 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3644,Z7821,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5136 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2001,Z6206,Z2001,Z2001⟩,⟨(R Z2714 u124 124),Z6923,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z628 78),Z3800,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1393,(R (R Z5661 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2136,Z6365,Z2136,Z2136⟩,⟨Z2897,(R Z7110 u88 88),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3256,Z7344,(R u4 (R u1 Z39 1) 4)⟩,⟨Z877,Z4512,Z877,Z877⟩,⟨(R u65 Z1689 65),Z5882,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u110 110),Z6606,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u78 Z268 78),Z3496,Z7541,(R u78 Z268 78)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4716 u62 62) u126 126),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1877 53),(R Z6085 u110 110),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2602,Z6795,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z479 78),Z3694,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1313,(R (R Z5192 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2024,Z6249,Z2024,Z2024⟩,⟨(R u117 Z2739 117),(R Z6947 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3858,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1431 96),(R (R Z5707 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2183 u110 110),Z6413,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2929 57),Z7170,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3337,(R Z7421 u80 80),(R u4 Z150 4)⟩,⟨Z913,Z4556,Z913,Z913⟩,⟨Z1746,Z5961,Z1746,Z1746⟩,⟨Z2421,(R Z6657 u110 110),Z2421,Z2421⟩⟩,⟨⟨(R u87 Z323 87),Z3566,(R (R Z7639 u88 88) u110 110),(R u87 Z323 87)⟩,⟨Z1121,(R (R Z4964 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1924,Z6129,Z1924,Z1924⟩,⟨Z2645,Z6837,Z2645,Z2645⟩⟩,⟨⟨Z535,Z3730,Z535,Z535⟩,⟨Z1337,Z5414,Z1337,Z1337⟩,⟨(R u112 Z2058 112),(R Z6297 u80 80),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2760 53),Z7020,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z713,Z3887,Z713,Z713⟩,⟨Z1497,Z5760,Z1497,Z1497⟩,⟨Z2216,(R Z6458 u88 88),Z2216,Z2216⟩,⟨Z2946,(R Z7194 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3385,(R Z7456 u80 80),(R u68 Z166 68)⟩,⟨(R u87 Z954 87),Z4606,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1802,Z5998,Z1802,Z1802⟩,⟨Z2442,Z6723,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z373 68),Z3591,(R Z7708 u110 110),(R u68 Z373 68)⟩,⟨(R (R u87 Z1180 87) u88 88),Z5042,(R (R u87 Z1180 87) u88 88),(R (R u87 Z1180 87) u88 88)⟩,⟨Z1966,(R Z6173 u80 80),Z1966,Z1966⟩,⟨Z2679,Z6898,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z564 4),Z3775,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u57 Z2089 57),(R (R Z6333 u80 80) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2834 117),(R Z7071 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z743,Z4154,Z743,Z743⟩,⟨Z1565,Z5806,Z1565,Z1565⟩,⟨Z2236,Z6494,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7245,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3072,(R Z7298 u80 80),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4472,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1597 87),(R (R Z5862 u62 62) u126 126),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u112 Z2281 112),Z6549,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3471,(R Z7501 u88 88),(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),(R (R Z4688 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z6053 u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6775 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5163 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2007,(R Z6217 u110 110),Z2007,Z2007⟩,⟨(R Z2718 u124 124),(R Z6928 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z633 78),Z3806,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,(R (R Z5670 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2154,Z6374,Z2154,Z2154⟩,⟨(R (R Z2909 u88 88) u128 128),Z7120,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3260 u128 128),(R Z7379 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,Z4522,Z887,Z887⟩,⟨(R u65 Z1700 65),Z5902,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),(R Z6614 u110 110),(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩⟩,⟨⟨Z281,Z3503,(R Z7553 u110 110),Z281⟩,⟨Z1082,(R (R (R Z4722 u62 62) u124 124) u126 126),Z1082,Z1082⟩,⟨(R u53 Z1888 53),Z6102,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2608,Z6803,Z2608,Z2608⟩⟩,⟨⟨Z500,Z3712,Z500,Z500⟩,⟨Z1319,(R (R Z5361 u62 62) u126 126),Z1319,Z1319⟩,⟨Z2028,Z6257,Z2028,Z2028⟩,⟨(R u117 Z2744 117),Z6969,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z3862,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1450,Z5724,Z1450,Z1450⟩,⟨(R Z2187 u110 110),Z6422,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2933 121),Z7179,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,(R (R Z7428 u80 80) u88 88),(R u4 Z154 4)⟩,⟨Z917,(R Z4578 u124 124),Z917,Z917⟩,⟨Z1760,(R Z5969 u80 80),Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z6681,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3572,(R (R Z7663 u88 88) u110 110),(R u4 Z335 4)⟩,⟨(R Z1125 u88 88),Z5003,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1939,Z6138,Z1939,Z1939⟩,⟨Z2649,Z6860,Z2649,Z2649⟩⟩,⟨⟨Z543,Z3737,Z543,Z543⟩,⟨Z1341,(R (R Z5429 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u112 Z2065 112),(R Z6305 u80 80),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2783 117),Z7034,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z717,Z4082,Z717,Z717⟩,⟨Z1505,(R Z5776 u124 124),Z1505,Z1505⟩,⟨Z2221,(R Z6466 u88 88),Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R (R Z7198 u80 80) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3412,(R Z7461 u80 80),(R u68 Z170 68)⟩,⟨Z967,(R (R Z4614 u62 62) u126 126),Z967,Z967⟩,⟨Z1813,Z6010,Z1813,Z1813⟩,⟨Z2447,Z6728,Z2447,Z2447⟩⟩,⟨⟨(R u1 Z392 1),Z3596,(R Z7744 u110 110),(R u1 Z392 1)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5048 u124 124),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z1973,Z6181,Z1973,Z1973⟩,⟨Z2688,Z6904,Z2688,Z2688⟩⟩,⟨⟨(R u68 Z581 68),Z3782,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,(R (R Z5549 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u57 Z2100 57),(R Z6338 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2844 117),(R (R Z7078 u80 80) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z747,(R (R Z4184 u62 62) u126 126),Z747,Z747⟩,⟨(R u96 Z1580 96),(R (R Z5816 u62 62) u126 126),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2240,Z6513,Z2240,Z2240⟩,⟨(R u57 Z3014 57),(R Z7261 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3039 121),(R Z7268 u110 110),(R u1 Z9 1)⟩,⟨(R Z752 u80 80),Z4330,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u96 Z1585 96),(R (R Z5833 u62 62) u126 126),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2252,Z6521,Z2252,Z2252⟩⟩,⟨⟨Z175,Z3420,(R Z7466 u80 80),Z175⟩,⟨(R u4 Z980 4),Z4630,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6745,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨Z410,Z3629,(R Z7799 u110 110),Z410⟩,⟨(R u57 Z1242 57),(R (R Z5056 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1981,Z6190,Z1981,Z1981⟩,⟨Z2695,Z6910,Z2695,Z2695⟩⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z7087,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u117 Z3142 117) 121),(R Z7304 u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4496,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5867 u124 124),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2320,Z6569,Z2320,Z2320⟩⟩,⟨⟨(R Z249 u14 14),Z3481,(R Z7510 u88 88),(R Z249 u14 14)⟩,⟨(R u53 Z1043 53),(R (R Z4701 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6069,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,(R Z6785 u80 80),Z2581,Z2581⟩⟩,⟨⟨Z464,Z3683,Z464,Z464⟩,⟨Z1299,(R (R Z5181 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2012,(R Z6233 u80 80),Z2012,Z2012⟩,⟨(R u53 Z2729 53),(R Z6937 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z639,Z3833,Z639,Z639⟩,⟨Z1418,(R Z5695 u124 124),Z1418,Z1418⟩,⟨Z2164,Z6393,Z2164,Z2164⟩,⟨(R u57 Z2919 57),(R Z7148 u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3317,(R Z7402 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z895,Z4540,Z895,Z895⟩,⟨Z1726,Z5923,Z1726,Z1726⟩,⟨Z2414,Z6630,Z2414,Z2414⟩⟩,⟨⟨(R Z304 u23 23),Z3531,Z7582,(R Z304 u23 23)⟩,⟨Z1098,(R (R Z4730 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z6113,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2621,(R Z6826 u88 88),Z2621,Z2621⟩⟩,⟨⟨Z515,Z3721,Z515,Z515⟩,⟨Z1327,Z5389,Z1327,Z1327⟩,⟨Z2034,Z6270,Z2034,Z2034⟩,⟨(R u117 Z2751 117),(R Z6979 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z706,Z3880,Z706,Z706⟩,⟨Z1473,Z5742,Z1473,Z1473⟩,⟨Z2196,Z6441,Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z7184 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3373,(R Z7437 u80 80),(R u68 Z159 68)⟩,⟨(R Z942 u23 23),Z4588,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1765,(R Z5981 u88 88),Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6701,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3579,(R (R Z7678 u88 88) u110 110),(R u4 Z346 4)⟩,⟨(R u87 Z1172 87),Z5013,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨Z2666,(R Z6878 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z551 4),Z3743,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,(R (R Z5486 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u112 Z2071 112),(R Z6318 u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2807 53),Z7048,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z722,(R Z4112 u124 124),Z722,Z722⟩,⟨(R u78 Z1532 78),(R Z5783 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2226,(R (R Z6478 u88 88) u110 110),Z2226,Z2226⟩,⟨(R u121 Z2982 121),(R Z7227 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3060,Z7273,(R u1 Z18 1)⟩,⟨(R Z756 u80 80),Z4382,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u96 Z1589 96),Z5853,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2267 u48 48),Z6533,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3427,(R (R Z7475 u80 80) u110 110),(R u1 Z186 1)⟩,⟨(R u4 Z987 4),(R (R Z4642 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z6034,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2507,Z6756,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z422 65),Z3639,Z7810,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5105,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1986,Z6201,Z1986,Z1986⟩,⟨Z2704,Z6915,Z2704,Z2704⟩⟩,⟨⟨(R Z621 u14 14),Z3795,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1390,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1390,Z1390⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R Z7095 u88 88),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3221 64),(R (R Z7339 u88 88) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z869,Z4509,Z869,Z869⟩,⟨(R u1 Z1663 1),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u110 110),Z6594,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R Z254 u14 14),Z3491,(R Z7518 u110 110),(R Z254 u14 14)⟩,⟨(R u117 Z1059 117),(R (R Z4713 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6078,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2599,(R (R Z6789 u80 80) u110 110),Z2599,Z2599⟩⟩,⟨⟨(R u78 Z472 78),Z3690,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1310,Z5189,Z1310,Z1310⟩,⟨Z2020,Z6242,Z2020,Z2020⟩,⟨(R u53 Z2736 53),(R (R Z6942 u80 80) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z651,Z3840,Z651,Z651⟩,⟨Z1422,(R (R Z5703 u62 62) u126 126),Z1422,Z1422⟩,⟨Z2177,Z6405,Z2177,Z2177⟩,⟨(R u57 Z2926 57),(R Z7159 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3325,(R Z7406 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,Z4550,Z903,Z903⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨Z2418,Z6642,Z2418,Z2418⟩⟩,⟨⟨Z316,Z3548,(R Z7635 u88 88),Z316⟩,⟨Z1110,Z4920,Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R Z6122 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6833,Z2635,Z2635⟩⟩,⟨⟨Z526,Z3726,Z526,Z526⟩,⟨Z1331,Z5407,Z1331,Z1331⟩,⟨(R Z2054 u48 48),Z6286,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u53 Z2756 53),Z7006,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z710,Z3884,Z710,Z710⟩,⟨Z1485,(R (R Z5752 u62 62) u126 126),Z1485,Z1485⟩,⟨Z2210,(R Z6453 u88 88),Z2210,Z2210⟩,⟨(R u121 Z2943 121),(R (R Z7190 u80 80) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3380,(R Z7441 u80 80),(R u68 Z163 68)⟩,⟨(R u87 Z948 87),Z4600,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1789,Z5989,Z1789,Z1789⟩,⟨Z2439,(R Z6716 u80 80),Z2439,Z2439⟩⟩,⟨⟨(R u4 Z353 4),Z3586,(R Z7693 u110 110),(R u4 Z353 4)⟩,⟨(R (R u87 Z1177 87) u88 88),Z5028,(R (R u87 Z1177 87) u88 88),(R (R u87 Z1177 87) u88 88)⟩,⟨Z1957,Z6162,Z1957,Z1957⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z560 4),Z3753,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1364,Z1364⟩,⟨Z2079,(R Z6326 u80 80),Z2079,Z2079⟩,⟨(R u53 Z2818 53),Z7061,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z728,(R (R Z4116 u62 62) u126 126),Z728,Z728⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5794 u62 62) u126 126),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2233,(R Z6485 u88 88),Z2233,Z2233⟩,⟨(R u57 Z3001 57),(R Z7236 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3069 64),(R Z7287 u110 110),(R u65 Z23 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4418,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1593 87),Z5859,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 Z2273 112),Z6541,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3462,(R (R Z7484 u80 80) u110 110),(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6045,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6761,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3645,(R Z7828 u110 110),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5137,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2003,Z6210,Z2003,Z2003⟩,⟨Z2715,Z6924,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z629 78),Z3801,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨Z2147,Z6369,Z2147,Z2147⟩,⟨(R Z2906 u128 128),(R Z7112 u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3257,Z7350,(R u68 (R u65 Z62 65) 68)⟩,⟨Z879,Z4514,Z879,Z879⟩,⟨(R u65 Z1692 65),Z5890,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2347,Z6609,Z2347,Z2347⟩⟩,⟨⟨(R u78 Z269 78),Z3498,(R Z7542 u110 110),(R u78 Z269 78)⟩,⟨(R u117 Z1067 117),Z4718,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z6093,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2605,Z6798,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z485 78),Z3696,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1315,(R (R Z5325 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2025,Z6250,Z2025,Z2025⟩,⟨(R u117 Z2740 117),Z6948,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3859,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1432 96),(R (R Z5715 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2184 u110 110),Z6417,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7173 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3341,(R (R Z7423 u80 80) u88 88),(R u4 Z151 4)⟩,⟨Z914,Z4558,Z914,Z914⟩,⟨Z1750,Z5962,Z1750,Z1750⟩,⟨(R Z2426 u48 48),Z6666,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u87 Z327 87),Z3568,(R Z7641 u88 88),(R u87 Z327 87)⟩,⟨Z1122,(R (R Z4977 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1933,Z6130,Z1933,Z1933⟩,⟨Z2646,Z6856,Z2646,Z2646⟩⟩,⟨⟨Z538,Z3732,Z538,Z538⟩,⟨Z1338,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1338,Z1338⟩,⟨Z2059,(R Z6298 u80 80),Z2059,Z2059⟩,⟨(R u53 Z2763 53),(R Z7023 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z714,Z3892,Z714,Z714⟩,⟨Z1498,(R (R Z5766 u62 62) u126 126),Z1498,Z1498⟩,⟨Z2217,(R Z6461 u88 88),Z2217,Z2217⟩,⟨(R u57 Z2948 57),(R Z7195 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3388,(R (R Z7457 u80 80) u110 110),(R u68 Z167 68)⟩,⟨(R u87 Z956 87),Z4608,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1803,Z6001,Z1803,Z1803⟩,⟨Z2444,Z6724,Z2444,Z2444⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z3593,(R Z7719 u110 110),(R (R Z384 u80 80) u88 88)⟩,⟨(R u87 Z1181 87),(R Z5044 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1969,(R Z6174 u80 80),Z1969,Z1969⟩,⟨Z2680,Z6901,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z566 4),Z3776,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨(R u57 Z2095 57),(R (R Z6334 u80 80) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2835 117),(R Z7074 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z744,(R (R Z4181 u62 62) u126 126),Z744,Z744⟩,⟨Z1566,(R (R Z5809 u62 62) u126 126),Z1566,Z1566⟩,⟨Z2237,Z6501,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z7246,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3076,(R Z7299 u80 80),(R u65 Z27 65)⟩,⟨Z833,Z4478,Z833,Z833⟩,⟨(R u87 Z1599 87),(R Z5863 u124 124),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2292 u124 124),(R Z6553 u110 110),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3472,(R Z7504 u88 88),(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),Z4690,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R Z6054 u88 88),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6779 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z450,Z3671,Z450,Z450⟩,⟨Z1282,Z5164,Z1282,Z1282⟩,⟨Z2008,(R Z6218 u110 110),Z2008,Z2008⟩,⟨(R u53 Z2722 53),Z6929,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3808,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1403,(R (R Z5678 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2157,Z6381,Z2157,Z2157⟩,⟨(R (R Z2910 u88 88) u128 128),Z7123,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R Z3261 u128 128),Z7386,Z88⟩,⟨Z888,Z4524,Z888,Z888⟩,⟨Z1706,(R Z5906 u88 88),Z1706,Z1706⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),Z6617,(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩⟩,⟨⟨Z290,Z3505,(R Z7557 u110 110),Z290⟩,⟨Z1087,(R (R (R Z4723 u62 62) u124 124) u126 126),Z1087,Z1087⟩,⟨(R u53 Z1891 53),Z6105,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2609,Z6812,Z2609,Z2609⟩⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,⟨Z1320,(R (R Z5371 u62 62) u126 126),Z1320,Z1320⟩,⟨Z2029,Z6261,Z2029,Z2029⟩,⟨(R u117 Z2745 117),(R Z6971 u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z3863,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1469,(R (R Z5730 u62 62) u126 126),Z1469,Z1469⟩,⟨(R Z2188 u110 110),Z6426,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2934 121),Z7180,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,(R (R (R Z7430 u80 80) u88 88) u110 110),(R u4 Z155 4)⟩,⟨Z926,(R Z4580 u124 124),Z926,Z926⟩,⟨Z1761,(R Z5970 u80 80),Z1761,Z1761⟩,⟨(R u112 Z2431 112),Z6682,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3574,(R Z7665 u88 88),(R u4 Z339 4)⟩,⟨(R Z1126 u88 88),Z5004,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1942,Z6141,Z1942,Z1942⟩,⟨Z2660,(R Z6865 u110 110),Z2660,Z2660⟩⟩,⟨⟨Z544,Z3738,Z544,Z544⟩,⟨Z1346,(R (R Z5452 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2066,(R Z6306 u80 80),Z2066,Z2066⟩,⟨(R u117 Z2785 117),Z7037,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z718,Z4088,Z718,Z718⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5777 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2222,(R Z6470 u88 88),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7199 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3413,(R Z7462 u80 80),(R u68 Z171 68)⟩,⟨Z970,(R (R Z4616 u62 62) u126 126),Z970,Z970⟩,⟨Z1814,(R Z6013 u110 110),Z1814,Z1814⟩,⟨Z2453,(R Z6733 u80 80),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z395 1),Z3599,Z7769,(R u1 Z395 1)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5049 u62 62) u126 126),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z1974 u110 110),Z6182,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2689,(R Z6905 u88 88),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z586 68),Z3783,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,Z5550,Z1377,Z1377⟩,⟨(R u57 Z2102 57),(R Z6340 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7079 u80 80),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z748,Z4186,Z748,Z748⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5826 u62 62) u126 126),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2241,Z6514,Z2241,Z2241⟩,⟨(R u57 Z3015 57),Z7262,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3040 121),Z7269,(R u1 Z12 1)⟩,⟨(R Z753 u80 80),Z4356,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u96 Z1586 96),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2263 u48 48),Z6522,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3422,(R Z7469 u80 80),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z4634,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z6029,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R Z6749 u80 80),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3632,Z7801,(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5086 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1982,Z6193,Z1982,Z1982⟩,⟨Z2696,Z6911,Z2696,Z2696⟩⟩,⟨⟨Z615,Z3791,Z615,Z615⟩,⟨Z1387,(R (R Z5579 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u121 Z2121 121),(R Z6353 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2865,Z7088,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u117 Z3148 117) 121),(R Z7305 u80 80),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4504 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R Z5868 u62 62) u126 126),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2321,Z6570,Z2321,Z2321⟩⟩,⟨⟨(R Z250 u14 14),Z3483,Z7514,(R Z250 u14 14)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4702 u62 62) u126 126),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1860 68),Z6070,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,(R Z6786 u80 80),Z2582,Z2582⟩⟩,⟨⟨(R Z465 u14 14),Z3684,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1300,Z5183,Z1300,Z1300⟩,⟨Z2013,(R Z6234 u80 80),Z2013,Z2013⟩,⟨(R u53 Z2731 53),(R Z6938 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z640,Z3835,Z640,Z640⟩,⟨(R Z1419 u32 32),Z5698,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2166,Z6394,Z2166,Z2166⟩,⟨(R u57 Z2920 57),Z7149,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3319,(R Z7403 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,(R Z4542 u124 124),Z897,Z897⟩,⟨Z1729,Z5934,Z1729,Z1729⟩,⟨Z2415,Z6633,Z2415,Z2415⟩⟩,⟨⟨(R Z306 u23 23),Z3545,Z7586,(R Z306 u23 23)⟩,⟨Z1101,(R (R Z4731 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u117 Z1909 117),Z6114,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2622,(R Z6827 u88 88),Z2622,Z2622⟩⟩,⟨⟨Z517,Z3722,Z517,Z517⟩,⟨Z1328,(R (R Z5395 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2042,Z6273,Z2042,Z2042⟩,⟨(R u117 Z2752 117),(R Z6980 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z707,Z3881,Z707,Z707⟩,⟨Z1476,(R (R Z5745 u62 62) u126 126),Z1476,Z1476⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨(R u121 Z2940 121),Z7185,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,(R Z7438 u80 80),(R u68 Z160 68)⟩,⟨(R Z943 u23 23),Z4590,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1782,(R Z5982 u88 88),Z1782,Z1782⟩,⟨(R u112 Z2436 112),Z6702,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3582,(R (R Z7682 u88 88) u110 110),(R u4 Z347 4)⟩,⟨(R u87 Z1174 87),(R (R Z5019 u62 62) u126 126),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1949,(R Z6154 u110 110),Z1949,Z1949⟩,⟨Z2667,Z6884,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z554 4),Z3745,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1359,(R (R Z5497 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2072,(R Z6321 u80 80),Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z7050,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z723,(R (R Z4113 u62 62) u126 126),Z723,Z723⟩,⟨(R u78 Z1534 78),(R (R Z5784 u62 62) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2228,(R (R Z6480 u88 88) u110 110),Z2228,Z2228⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7229 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3061,(R Z7279 u110 110),(R u65 Z20 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z4386,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u87 Z1590 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2268 u48 48),Z6534,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3428,(R Z7477 u80 80),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R (R Z4644 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z6037,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6757,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3641,(R Z7812 u110 110),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5113 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,Z6202,Z1995,Z1995⟩,⟨Z2705,(R Z6917 u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z626 78),Z3797,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1391,(R Z5585 u124 124),Z1391,Z1391⟩,⟨(R u121 Z2128 121),Z6361,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2879 64),Z7105,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3237,(R Z7340 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨Z871,Z4510,Z871,Z871⟩,⟨(R u1 Z1668 1),Z5874,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2344 u110 110),Z6601,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u78 Z262 78),Z3493,Z7520,(R u78 Z262 78)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4714 u62 62) u126 126),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1871,Z6081,Z1871,Z1871⟩,⟨Z2600,(R Z6790 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u78 Z473 78),Z3691,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1311,(R (R (R Z5190 u62 62) u124 124) u126 126),Z1311,Z1311⟩,⟨Z2021,(R Z6245 u88 88),Z2021,Z2021⟩,⟨(R u117 Z2737 117),(R Z6943 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3841,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1425 96),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2178,Z6409,Z2178,Z2178⟩,⟨(R u57 Z2927 57),Z7161,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3327,(R (R Z7407 u80 80) u110 110),(R u4 Z145 4)⟩,⟨Z908,Z4552,Z908,Z908⟩,⟨Z1743,Z5957,Z1743,Z1743⟩,⟨Z2419,Z6645,Z2419,Z2419⟩⟩,⟨⟨(R u87 Z317 87),Z3550,(R Z7636 u88 88),(R u87 Z317 87)⟩,⟨Z1119,Z4943,Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6125,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6834,Z2639,Z2639⟩⟩,⟨⟨Z531,Z3727,Z531,Z531⟩,⟨Z1335,Z5411,Z1335,Z1335⟩,⟨(R Z2055 u48 48),(R Z6293 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2757 53),Z7010,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z711,Z3885,Z711,Z711⟩,⟨Z1495,Z5753,Z1495,Z1495⟩,⟨Z2212,(R Z6454 u88 88),Z2212,Z2212⟩,⟨(R u121 Z2944 121),(R Z7191 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3382,(R Z7442 u80 80),(R u68 Z164 68)⟩,⟨(R u87 Z950 87),Z4602,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1790,Z5990,Z1790,Z1790⟩,⟨Z2440,(R Z6719 u88 88),Z2440,Z2440⟩⟩,⟨⟨(R u68 Z361 68),Z3587,Z7706,(R u68 Z361 68)⟩,⟨(R (R u87 Z1178 87) u88 88),(R (R Z5034 u62 62) u126 126),(R (R u87 Z1178 87) u88 88),(R (R u87 Z1178 87) u88 88)⟩,⟨Z1962,Z6169,Z1962,Z1962⟩,⟨Z2677,(R Z6889 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z561 4),Z3756,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,(R (R Z5508 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2083,(R Z6329 u80 80),Z2083,Z2083⟩,⟨(R u53 Z2820 53),(R Z7068 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z731,Z4118,Z731,Z731⟩,⟨(R u78 Z1543 78),Z5795,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2234,(R Z6486 u88 88),Z2234,Z2234⟩,⟨(R u57 Z3002 57),Z7242,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3070 64),Z7290,(R u65 Z24 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z4420,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u87 Z1594 87),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 Z2275 112),Z6542,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3469,(R Z7486 u80 80),(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),Z4680,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z6046,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6767 u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3647,(R Z7838 u110 110),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5146 u62 62) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2004,Z6213,Z2004,Z2004⟩,⟨(R Z2716 u124 124),Z6925,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z631 78),Z3803,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1396,Z5667,Z1396,Z1396⟩,⟨Z2149,Z6370,Z2149,Z2149⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7114 u88 88) u110 110),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3258 u128 128),Z7365,(R u68 (R u65 Z63 65) 68)⟩,⟨Z882,Z4518,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5894 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2353,Z6610,Z2353,Z2353⟩⟩,⟨⟨(R u78 Z274 78),Z3500,Z7543,(R u78 Z274 78)⟩,⟨(R u117 Z1069 117),Z4720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),Z6094,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2606,Z6800,Z2606,Z2606⟩⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨Z1316,Z5330,Z1316,Z1316⟩,⟨Z2026,Z6253,Z2026,Z2026⟩,⟨(R u117 Z2741 117),Z6950,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3860,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1444 u124 124),Z5717,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2185 u110 110),Z6418,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2931 121),(R Z7176 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,(R (R Z7425 u80 80) u88 88),(R u4 Z152 4)⟩,⟨Z915,Z4568,Z915,Z915⟩,⟨Z1752,Z5965,Z1752,Z1752⟩,⟨(R u112 Z2428 112),(R Z6673 u110 110),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z329,Z3569,(R Z7660 u88 88),Z329⟩,⟨(R Z1123 u88 88),Z4978,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1935,Z6133,Z1935,Z1935⟩,⟨Z2647,Z6858,Z2647,Z2647⟩⟩,⟨⟨Z540,Z3733,Z540,Z540⟩,⟨Z1339,(R Z5416 u124 124),Z1339,Z1339⟩,⟨(R u112 Z2061 112),(R (R Z6301 u80 80) u88 88),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2780 117),Z7025,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z715,Z4066,Z715,Z715⟩,⟨Z1499,Z5774,Z1499,Z1499⟩,⟨Z2219,(R Z6462 u88 88),Z2219,Z2219⟩,⟨(R u57 Z2949 57),(R Z7196 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3390,(R Z7458 u80 80),(R u68 Z168 68)⟩,⟨Z958,(R Z4609 u124 124),Z958,Z958⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨Z2445,Z6725,Z2445,Z2445⟩⟩,⟨⟨Z387,Z3594,(R Z7723 u110 110),Z387⟩,⟨Z1198,(R (R Z5045 u62 62) u126 126),Z1198,Z1198⟩,⟨(R Z1971 u110 110),Z6177,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2681,(R Z6902 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z574 68),Z3778,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,(R (R Z5540 u62 62) u126 126),Z1372,Z1372⟩,⟨(R u57 Z2097 57),(R (R Z6336 u80 80) u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7075 u80 80),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z745,(R (R Z4182 u62 62) u126 126),Z745,Z745⟩,⟨Z1569,(R (R Z5812 u62 62) u126 126),Z1569,Z1569⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,⟨(R u57 Z3012 57),Z7254,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 (R u53 Z3116 53) 57),(R Z7300 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1633 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2295,Z6557,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z219 65),Z3473,(R Z7505 u88 88),(R u65 Z219 65)⟩,⟨(R Z1018 u88 88),Z4692,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u68 Z1853 68),Z6057,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2560,(R (R Z6781 u80 80) u88 88),Z2560,Z2560⟩⟩,⟨⟨Z456,Z3675,Z456,Z456⟩,⟨Z1288,(R (R Z5170 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2009,Z6221,Z2009,Z2009⟩,⟨(R u53 Z2725 53),(R Z6932 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3809,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1410,(R (R Z5685 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2159,Z6382,Z2159,Z2159⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7124 u110 110),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3263,(R Z7392 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z891,Z4530,Z891,Z891⟩,⟨Z1712,Z5914,Z1712,Z1712⟩,⟨Z2401,Z6618,Z2401,Z2401⟩⟩,⟨⟨Z296,Z3506,(R Z7561 u110 110),Z296⟩,⟨Z1088,(R (R (R Z4724 u62 62) u124 124) u126 126),Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z6106,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2610,(R Z6821 u88 88),Z2610,Z2610⟩⟩,⟨⟨Z509,Z3715,Z509,Z509⟩,⟨Z1322,(R (R Z5380 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨(R u117 Z2747 117),(R Z6973 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3866,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1470,Z5731,Z1470,Z1470⟩,⟨Z2189,Z6429,Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z7181,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,(R (R Z7431 u80 80) u88 88),(R u4 Z156 4)⟩,⟨(R Z938 u23 23),(R (R Z4582 u62 62) u126 126),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1762,Z5973,Z1762,Z1762⟩,⟨(R u112 Z2432 112),(R Z6690 u110 110),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3575,(R (R Z7669 u88 88) u110 110),(R u4 Z340 4)⟩,⟨Z1127,(R (R Z5010 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1944,Z6142,Z1944,Z1944⟩,⟨Z2661,Z6872,Z2661,Z2661⟩⟩,⟨⟨Z545,Z3739,Z545,Z545⟩,⟨Z1348,(R (R Z5462 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u112 Z2067 112),(R Z6309 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2786 117),(R Z7038 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z719,Z4092,Z719,Z719⟩,⟨(R u96 Z1527 96),Z5779,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2223,(R Z6473 u88 88),Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R Z7200 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3415,(R Z7463 u80 80),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z4618,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6017,Z1815,Z1815⟩,⟨(R u112 Z2485 112),Z6734,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3613,Z7774,(R u1 Z396 1)⟩,⟨(R Z1208 u32 32),(R (R Z5052 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z1975 u110 110),(R Z6185 u88 88),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2690,Z6906,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z587 68),Z3784,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,(R (R Z5557 u62 62) u126 126),Z1379,Z1379⟩,⟨(R u121 Z2112 121),(R Z6341 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2846 117),(R Z7080 u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z749,(R (R Z4306 u62 62) u126 126),Z749,Z749⟩,⟨(R u96 Z1582 96),Z5827,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2242,(R Z6517 u110 110),Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z7263,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34602 ok34602)
