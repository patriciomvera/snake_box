import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s33124 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 139654889570430) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 1035951066443415636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751488355205353373736) (lf 8191345237617185357836) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624270987) (lf 126455917625349) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 16912957620) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1144037459111116896) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718415) (lf 8117360107336654782484) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966248267908) (lf 1144031962022789206) (lf 98966248267908) (lf 98966248267908)) (node (lf 14161633475) (lf 981897980947415118) (lf 14161633475) (lf 14161633475)) (node (lf 51133398294605) (lf 1022431474689376278) (lf 51133398294605) (lf 51133398294605)) (node (lf 66527500640313) (lf 828753601639153702) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 112162669690956) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 8855419052257054507084) (lf 14698537163) (lf 14698537163)) (node (lf 123710025212121) (lf 1022431477776384068) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326245) (lf 8117450202418946539582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1080966176828162094) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 16912416852) (lf 123709085573325) (lf 123709085573325)) (node (lf 109412288176133264657432618) (lf 792721504877281294) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301985295) (lf 139650460065918) (lf 5301985295) (lf 5301985295)) (node (lf 16577405079) (lf 1080977172347093070) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 1022399588180606988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177937) (lf 855771900197453846) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393367) (lf 123154362990688) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 1035945574522470486) (lf 56630687948871) (lf 56630687948871)) (node (lf 138553499295948) (lf 1130524463084568602) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 990893083829436472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 138552156717132) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 138552156291148) (lf 114912724082885) (lf 114912724082885)) (node (lf 123709622460577) (lf 1022438076188426328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 8117504250012521594950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 105015105904783) (lf 1144009971320127534) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609906966672) (lf 1135033564296691798) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584194661) (lf 7674674275065304383502) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 981897977524863054) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 138552827871318) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 137999447867406) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 8117459187627968741398) (lf 2056439) (lf 2056439))) (node (node (lf 119859250946186) (lf 131950321795184) (lf 119859250946186) (lf 119859250946186)) (node (lf 1646665) (lf 1035953271103864932) (lf 1646665) (lf 1646665)) (node (lf 6376087631) (lf 124809066578008) (lf 6376087631) (lf 6376087631)) (node (lf 17047716064) (lf 990906277968969808) (lf 17047716064) (lf 17047716064))) (node (node (lf 15503515811) (lf 1008923975818674262) (lf 15503515811) (lf 15503515811)) (node (lf 8707800064226900869260) (lf 1135024767666667598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706081112293) (lf 7969660049559096819724) (lf 134706081112293) (lf 134706081112293)) (lf 3457359))) (node (node (node (lf 1646725) (lf 131952939147376) (lf 1646725) (lf 1646725)) (node (lf 797232803100295312) (lf 1080959576134516782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 1035947769116541018) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523751535) (lf 720660612706942996) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 8053751813) (lf 12013707411) (lf 12013707411)) (node (lf 17114325179) (lf 126455917772902) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 1022418280415428628) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549813) (lf 8117360110635189665818) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228079631) (lf 981880387821846574) (lf 4228079631) (lf 4228079631)) (node (lf 14564270277) (lf 1008918473160163404) (lf 14564270277) (lf 14564270277)) (node (lf 9371954918371161194702) (lf 1022418281623388198) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227925) (lf 7674728331454972461094) (lf 3227925) (lf 3227925))) (node (node (lf 12416524455) (lf 138553498894432) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 1144027563506466894) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407277777095) (lf 936836692819181580) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1026919682764734510) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523155985) (lf 1144037459110920276) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080992019110461640) (lf 8191020979543525720078) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 16912908423) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 963882482523619404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 138553766903908) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 8117450179329202356244) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 1026940570868416602) (lf 14429659287) (lf 14429659287)) (node (lf 97926090784102505085681668) (lf 1080977172749746254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 1130524462816133142) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 1044926383753330726) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013838499) (lf 125356809224292) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1135030265090670668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15101321433) (lf 1130525565414785092) (lf 15101321433) (lf 15101321433)) (node (lf 3260711) (lf 8191291221909447508030) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 918829987132964910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 8412697199984778100822) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941675) (lf 891800696679612430) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 963882479503720524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16577454231) (lf 117659824472148) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348821) (lf 1022421578413490188) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175145137) (lf 972865490509299734) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563877013) (lf 1144037459715145824) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821735768226848774) (lf 1026940574290968666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69825498701915) (lf 124805576917028) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783967) (lf 936853186835775550) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526037914533249156) (lf 1026933976281677902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 981897974504915022) (lf 121509793849485) (lf 121509793849485)) (node (lf 827491) (lf 1130525567025397852) (lf 827491) (lf 827491)) (node (lf 3260741) (lf 8191345269503022563398) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204807) (lf 12081004677) (lf 204807) (lf 204807)) (node (lf 8781505959783715651750) (lf 1135024765519183918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 138552827379798) (lf 5839167571) (lf 5839167571)) (node (lf 16980517101) (lf 8117423154432903200782) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 138552290164741) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 119858848006234) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374549144) (lf 1022425976594284558) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056419) (lf 8191345243114743496726) (lf 2056419) (lf 2056419))) (node (node (lf 6241345557) (lf 16912523384) (lf 6241345557) (lf 6241345557)) (node (lf 7047028807) (lf 126456320426086) (lf 7047028807) (lf 7047028807)) (node (lf 8523604055) (lf 138003608764510) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 999917875270238296) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 138552827805782) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 134705812644005) (lf 720658413146783756) (lf 134705812644005) (lf 134705812644005)) (lf 3375445))) (node (node (node (lf 1384601) (lf 11543814264) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 1144009971320422446) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927759) (lf 747685509006147604) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 139647037456468) (lf 14161207443) (lf 14161207443)) (node (lf 516153) (lf 16912908408) (lf 516153) (lf 516153)) (node (lf 122610245066907) (lf 1022435872601735188) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 8117423161029972967450) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375530511) (lf 95669055324206) (lf 6375530511) (lf 6375530511)) (node (lf 15638143177) (lf 112158239785036) (lf 15638143177) (lf 15638143177)) (node (lf 1144037465621446862) (lf 1130522264866586662) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227927) (lf 8117423173124600873008) (lf 3227927) (lf 3227927))) (node (node (lf 15637749925) (lf 125355869274212) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 1035945568885194836) (lf 131405666967695) (lf 131405666967695)) (node (lf 9076870068535266394310) (lf 1044923083876270092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1144013273076580398) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 138553766740052) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080992019110232232) (lf 7010438366023221690382) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552868493) (lf 117660227125255) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098977826827436180) (lf 1080976072835465292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1135039062928654438) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488510795824) (lf 8560262109091584475156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 119855828107354) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 119859250413652) (lf 125907840311491) (lf 125907840311491)) (node (lf 139103322218715) (lf 137999447965722) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089211) (lf 936845490254381104) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 16912957612) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1026932873280389196) (lf 44535388872717) (lf 44535388872717)) (node (lf 15101321377) (lf 1022439174492110918) (lf 15101321377) (lf 15101321377)) (node (lf 3457327) (lf 8560289153779092930622) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 105015240155303) (lf 927837188803641390) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 9371927891819419615318) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958059) (lf 999887087736700942) (lf 1958059) (lf 1958059))) (node (node (lf 927837190347636870) (lf 138552156397644) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1107989974287270038) (lf 131953475846228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769429) (lf 1022435872064864268) (lf 66526963769429) (lf 66526963769429)) (node (lf 974965) (lf 8191093041535610290198) (lf 974965) (lf 974965))) (node (node (lf 7969822190145161576596) (lf 125352379449349) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127007486173379) (lf 138553096355930) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510338135) (lf 124806919094328) (lf 6510338135) (lf 6510338135)) (node (lf 17114587327) (lf 972885282389688388) (lf 17114587327) (lf 17114587327))) (node (node (lf 10846892702916925472774) (lf 119858310889556) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306960662733) (lf 138552290213966) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859779) (lf 8190993956846249820172) (lf 1859779) (lf 1859779)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 119858311241818) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1008901982096457774) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1135030266030194778) (lf 14698602707) (lf 14698602707)) (node (lf 15906676941) (lf 8117504219226196017166) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 1144027563976278094) (lf 14027071633) (lf 14027071633)) (node (lf 1126002723126591642) (lf 123157382889568) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357961290) (lf 1130524462279262222) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 855771900465889306) (lf 1859763) (lf 1859763))) (node (node (lf 172045) (lf 139654889250942) (lf 172045) (lf 172045)) (node (lf 5973352521) (lf 138554572750960) (lf 5973352521) (lf 5973352521)) (node (lf 140202833862875) (lf 1022424878559035428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 1044957170078908510) (lf 3211529) (lf 3211529))) (node (node (lf 3288670245) (lf 1035947772606201946) (lf 3288670245) (lf 3288670245)) (node (lf 52232104501263) (lf 1008919574282502222) (lf 52232104501263) (lf 52232104501263)) (node (lf 9003074085041039229092) (lf 6789095450437302304780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490133))) (node (node (node (lf 1006739467) (lf 98967724531758) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 12483723348) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449731119) (lf 891800697082265620) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 1035945568885194757) (lf 1220629) (lf 1220629)) (node (lf 175926021652528) (lf 112162668970060) (lf 175926021652528) (lf 175926021652528)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 8117504225823265783834) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288081174635429902) (lf 12081004628) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 6107537483) (lf 8265105227498765598796) (lf 6107537483) (lf 6107537483)) (node (lf 53332690051153) (lf 1022431476434206768) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522845) (lf 8560280138883256778800) (lf 3522845) (lf 3522845))) (node (node (lf 1400875) (lf 126455380901990) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1144031961552699476) (lf 122609439662223) (lf 122609439662223)) (node (lf 1908841) (lf 8117423153333391573004) (lf 1908841) (lf 1908841)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 963872586516316206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901283135817486237712) (lf 138553900974164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 892971) (lf 7010456380421731205134) (lf 892971) (lf 892971))) (node (node (lf 918828891447050372) (lf 131953878671472) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308711) (lf 963883582035247182) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 1144046255204139120) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194289) (lf 8117261029244364079126) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893717) (lf 1035951066443415557) (lf 5972893717) (lf 5972893717)) (node (lf 1026930679425286276) (lf 12483231828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123160135155916) (lf 1022425977399590938) (lf 123160135155916) (lf 123160135155916)) (node (lf 16980484317) (lf 1044931881311469616) (lf 16980484317) (lf 16980484317))) (node (node (lf 95119098552483) (lf 981896880496263244) (lf 95119098552483) (lf 95119098552483)) (node (lf 100344827939109294114947140) (lf 1135033563625603148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15101305041) (lf 1022438075651555408) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8191327254005001420868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 1008901980485746734) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353681) (lf 9371954913417183887446) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056363) (lf 7674638246268285353998) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 113258623828046) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 981902378591273046) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1022398488803180558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 8117396137233185439766) (lf 2056437) (lf 2056437))) (node (node (lf 120409073868939) (lf 138553900974085) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486430125394151096454) (lf 1080987068354396256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 52232909938767) (lf 124807858618438) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114833121) (lf 990900780410830918) (lf 17114833121) (lf 17114833121))) (node (node (lf 10847144907794593103878) (lf 11543707732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 8412679181188222074958) (lf 130305886822541) (lf 130305886822541)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663))) (node (node (node (lf 1646727) (lf 125355869380708) (lf 1646727) (lf 1646727)) (node (lf 11216124826914795094032) (lf 1135032462100693038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 1026940569861783642) (lf 14698569875) (lf 14698569875)) (node (lf 15906480301) (lf 8560280120191559106574) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 117656804573268) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 1080989266974998628) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825607806998102042) (lf 1022399588717477908) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131109) (lf 990879889287249946) (lf 8121131109) (lf 8121131109))) (node (node (lf 1279072873453092876) (lf 102266259734574) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14027399367) (lf 139654889685118) (lf 14027399367) (lf 14027399367)) (node (lf 122610245099727) (lf 1130522264732368932) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217))) (node (node (lf 7046832169) (lf 1144034163663290458) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300615) (lf 1135033563759820878) (lf 114912858300615) (lf 114912858300615)) (node (lf 57731273252903) (lf 792721504743063564) (lf 57731273252903) (lf 57731273252903)) (lf 3473751))) (node (node (node (lf 11476770955) (lf 138550143148078) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 125356809289828) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1035951067651424352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194287) (lf 999887088139354132) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 117655797940229) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 1035940076964331596) (lf 13624713411) (lf 13624713411)) (node (lf 1810525) (lf 1022413882503069718) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 8560262112390119358490) (lf 2089207) (lf 2089207))) (node (node (lf 15033704600) (lf 131953476337776) (lf 15033704600) (lf 15033704600)) (node (lf 13758980291) (lf 1135024767532449868) (lf 13758980291) (lf 13758980291)) (node (lf 1585320401457348696) (lf 1044959919931719728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195173) (lf 7674737348549831868472) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 138554572636272) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 119854821228628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528037642343) (lf 8117504218126684389388) (lf 66528037642343) (lf 66528037642343)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 12550758539) (lf 102266662404142) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1080987063388209236) (lf 1712209) (lf 1712209)) (node (lf 132506789404901) (lf 8560280119092047478796) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 12080578565) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 139650460450942) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1135033565236215908) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718383) (lf 8191147083631627206676) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 1008919578711687246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869909) (lf 1130517865746268182) (lf 6241869909) (lf 6241869909)) (node (lf 13872496543863466164312) (lf 936839992696242214) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2617548835) (lf 12483657812) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 981896877006602316) (lf 13893197963) (lf 13893197963)) (node (lf 15101321437) (lf 1022435875822960708) (lf 15101321437) (lf 15101321437)) (node (lf 3162407) (lf 8191237178713918963774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 102266259308590) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595533) (lf 139646433427540) (lf 132505178595533) (lf 132505178595533)) (node (lf 1958125) (lf 828750301896310798) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723237347941498886) (lf 139650460008455) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819259543) (lf 113261778239566) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061472918) (lf 1022401787203895308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177905) (lf 882793497961725974) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877015) (lf 138553498574944) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 117660227403862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1826911) (lf 1022439171539320858) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 999900283084193848) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 1144026467081896012) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301387) (lf 1144026463994839116) (lf 121510062301387) (lf 121510062301387)) (node (lf 15101272225) (lf 1022439175700070488) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 8265105211006091182126) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609906933904) (lf 1080981566367072342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194637) (lf 8117396132835138928654) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 1008919575289135182) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 1008926175378800730) (lf 12416622745) (lf 12416622745)) (node (lf 123159866687688) (lf 1022408384407977998) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 131950456012912) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 138553767444580) (lf 4899528773) (lf 4899528773)) (node (lf 8523604059) (lf 124809335013468) (lf 8523604059) (lf 8523604059)) (node (lf 17047617760) (lf 999913477223727184) (lf 17047617760) (lf 17047617760))) (node (node (lf 15503581351) (lf 1026938374328189014) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132620) (lf 9371909873022863589454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307766132933) (lf 8117234002149041668108) (lf 130307766132933) (lf 130307766132933)) (lf 3244369))) (node (node (node (lf 1253521) (lf 131952938975239) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328744) (lf 1135039059170557998) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51132995510293) (lf 1135033564565127258) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211023) (lf 6789095454835348815892) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 16912523348) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866543) (lf 131953475911792) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510733439131) (lf 1022424877485293588) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375563279) (lf 1008901985586118702) (lf 6375563279) (lf 6375563279)) (node (lf 15638012101) (lf 1026932871938080844) (lf 15638012101) (lf 15638012101)) (node (lf 1008928926708973774) (lf 1022425978204897318) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 8191246172719034187814) (lf 3277077) (lf 3277077))) (node (node (lf 15637749927) (lf 1144037462198173792) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1144052857642664014) (lf 114912858267791) (lf 114912858267791)) (node (lf 135805324288199) (lf 972865489838211084) (lf 135805324288199) (lf 135805324288199)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1080962878293278766) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1035953265466703956) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080992019110461608) (lf 5682272792713718054926) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5167521805) (lf 139650057412734) (lf 5167521805) (lf 5167521805)) (node (lf 1098979476296319140) (lf 981896881033134156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1144039658134372452) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129454063665) (lf 8117459186528457113620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 1035947767908483077) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 113262180892750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 1022439171270885398) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 828759099197292592) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 126456320852070) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 123710025179297) (lf 1044959921273897028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 8117540274411494113342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 918829989548884014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573265) (lf 8855419057754612645974) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958115) (lf 936836692953399310) (lf 1958115) (lf 1958115))) (node (node (lf 927820697673220230) (lf 1035940071326973957) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577257623) (lf 119858847760468) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882133) (lf 1022424876948422668) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 990879889018814486) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416458905) (lf 1035953265466703877) (lf 12416458905) (lf 12416458905)) (node (lf 118211393167559) (lf 1035947773545726042) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338139) (lf 124805711134758) (lf 6510338139) (lf 6510338139)) (node (lf 17114783935) (lf 972881983854805054) (lf 17114783935) (lf 17114783935))) (node (node (lf 8412526040113556504708) (lf 113261241368654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 1008919572671791182) (lf 121510062301381) (lf 121510062301381)) (node (lf 843875) (lf 5460875833932270125068) (lf 843875) (lf 843875)) (node (lf 3293509) (lf 8560262142076933308496) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204817) (lf 112161729380359) (lf 204817) (lf 204817)) (node (lf 8781442908838841073806) (lf 9371909855430677545006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 1144031961552978006) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 8191210130727875624974) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 138552290615374) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 1144034164200161370) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627905540248) (lf 1022431474152505358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056403) (lf 8560289131788860375062) (lf 2056403) (lf 2056403))) (node (node (lf 221197) (lf 16912416775) (lf 221197) (lf 221197)) (node (lf 5436416069) (lf 138553901662310) (lf 5436416069) (lf 5436416069)) (node (lf 8523604047) (lf 127558583844968) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1044953871544025176) (lf 3547567) (lf 3547567))) (node (node (lf 3288670247) (lf 1144031964640034902) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 981897976518230094) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108474179749) (lf 8117243009348296425484) (lf 128108474179749) (lf 128108474179749)) (lf 3391829))) (node (node (node (lf 1646745) (lf 16912842885) (lf 1646745) (lf 1646745)) (node (lf 1080961228892078224) (lf 1144052855495180334) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726246480931749908) (lf 138553095815258) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449927727) (lf 792721505279934484) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 981902375571374166) (lf 12013756563) (lf 12013756563)) (node (lf 516145) (lf 139650057355384) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 1022438071625023508) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 8191210137324945391642) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858199) (lf 138550143451182) (lf 6375858199) (lf 6375858199)) (node (lf 8560262142083443769540) (lf 138552155996236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144036915530088654) (lf 1044959919260631078) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277079) (lf 8117450194722365145136) (lf 3277079) (lf 3277079))) (node (node (lf 12416589993) (lf 138553767329892) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1080981565829988436) (lf 122609439695047) (lf 122609439695047)) (node (lf 9076870068535266394278) (lf 8191102043237306908684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 918836590242529326) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1144039658134208596) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080992018976014504) (lf 8117243010447808053262) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 119859250765914) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296204436) (lf 112162266611788) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068487) (lf 138553901121638) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194345) (lf 8191345242015231868948) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410071) (lf 138553095921754) (lf 3825410071) (lf 3825410071)) (node (lf 125907840344261) (lf 123157785346132) (lf 125907840344261) (lf 125907840344261)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056411) (lf 972874287273410608) (lf 2056411) (lf 2056411))) (node (node (lf 1315073083908046852) (lf 139650460385406) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59929625501773) (lf 9371972922318135263308) (lf 59929625501773) (lf 59929625501773)) (node (lf 123709890961617) (lf 1044959921408114758) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522863) (lf 7969930296323065118788) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 1135020367472607278) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 8855446079352376918102) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859787) (lf 1044923084010487822) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 138552156414028) (lf 1187857) (lf 1187857)) (node (lf 1107986675349635222) (lf 12080578644) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 1022438071088152588) (lf 66526426865737) (lf 66526426865737)) (node (lf 958547) (lf 8191102048734865047574) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 138553767010404) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 1144034164602814554) (lf 127008023044291) (lf 127008023044291)) (node (lf 69825498701903) (lf 124807321747518) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204310257855) (lf 990899680899203140) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811084653856798556166) (lf 123156845822036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1144027563506171982) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859747) (lf 5534689831825006821388) (lf 1859747) (lf 1859747)) (lf 3227975))) (node (node (node (lf 1187975) (lf 119858311258202) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 1135030263077404718) (lf 3288719401) (lf 3288719401)) (node (lf 14430134467) (lf 9371954915616207143002) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 8117540248023215046670) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1144027564110495822) (lf 14027202705) (lf 14027202705)) (node (lf 9224227823600260169882) (lf 138553498959968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1022439170734014478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 891800697484918810) (lf 1728691) (lf 1728691))) (node (node (lf 6241296397) (lf 139654889193479) (lf 6241296397) (lf 6241296397)) (node (lf 7047094345) (lf 1144046259230720112) (lf 7047094345) (lf 7047094345)) (node (lf 123710025162959) (lf 1022425978070679588) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 8117360116132747804708) (lf 3227913) (lf 3227913))) (node (node (lf 3825541157) (lf 1080983768879988826) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 9371954909019137376334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8707908163813707907236) (lf 7010456379322219577356) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3539285))) (node (node (node (lf 1812045835) (lf 95665565057029) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 117660227895382) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 8855464099248444571744) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194343) (lf 936836693356052500) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704425491) (lf 1035945570965700694) (lf 5704425491) (lf 5704425491)) (node (lf 1597507) (lf 963882482926272588) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 124805308399638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798679) (lf 8191291202118238208026) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960982613441822734) (lf 119858848432218) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 53332690018385) (lf 1022435874480783408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490079) (lf 8117423177522647384120) (lf 3490079) (lf 3490079))) (node (node (lf 11745468587) (lf 138553901547622) (lf 11745468587) (lf 11745468587)) (node (lf 131405532684431) (lf 1008926169741606996) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454243941) (lf 8117450174931155845132) (lf 62129454243941) (lf 62129454243941)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 981886985025830958) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 131949449314388) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 909387) (lf 8117261024846317568014) (lf 909387) (lf 909387))) (node (node (lf 918828891648401540) (lf 12483338360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819308695) (lf 981897980544761934) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 139654889193592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507191877809) (lf 8191048005539336503318) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 1080987064797626464) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878448541828) (lf 16912957524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 138553499295962) (lf 1022431474957811738) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703836) (lf 855785095008075832) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499043) (lf 1008918478260535372) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344237589254090412032012) (lf 1080976068808933452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 123709890896033) (lf 1022439175163199568) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 1026916379263664174) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 8486529212276024311894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1663147) (lf 8117360104038119899150) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 113255335444487) (lf 3288473613) (lf 3288473613)) (node (lf 8120639529) (lf 1008923976355545174) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584074776) (lf 1130488178395004942) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007267) (lf 8117423158830949711894) (lf 2007267) (lf 2007267))) (node (node (lf 102264984453258) (lf 138553901228134) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 123157785542752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69825364451415) (lf 138001998151750) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114734817) (lf 999907979665588294) (lf 17114734817) (lf 17114734817))) (node (node (lf 11342766243) (lf 16912842836) (lf 11342766243) (lf 11342766243)) (node (lf 130306960629901) (lf 8486466157483194499150) (lf 130306960629901) (lf 130306960629901)) (node (lf 107598678076773038304280612) (lf 6789068428839538032652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375437))) (node (node (node (lf 1187973) (lf 125355869110279) (lf 1187973) (lf 1187973)) (node (lf 132503030849709) (lf 1035923579860729902) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 1135032465053483098) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298240007367613317292) (lf 720658413683654676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812127763) (lf 123154228576340) (lf 1812127763) (lf 1812127763)) (node (lf 1040447) (lf 125356406145124) (lf 1040447) (lf 1040447)) (node (lf 122610379350227) (lf 124805308383252) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121131093) (lf 999887088542007322) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812127759) (lf 918829993038544942) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 927853679062138956) (lf 14564270279) (lf 14564270279)) (node (lf 140202699612375) (lf 1022439172210409508) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 7046897705) (lf 1026943871886327904) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945547) (lf 1080977168320561230) (lf 122609573945547) (lf 122609573945547)) (node (lf 108203214782563847118798918) (lf 828750301762093068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))) (node (node (node (lf 13624254603) (lf 12483723397) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 126456320917606) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1080987063925211232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718439) (lf 1044923084413141012) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 117656804851798) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 1080976073238118476) (lf 14161584323) (lf 14161584323)) (node (lf 53332555817045) (lf 1130507970141470742) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781975) (lf 8191345245313766752282) (lf 16577781975) (lf 16577781975))) (node (node (lf 15033704592) (lf 12081004664) (lf 15033704592) (lf 15033704592)) (node (lf 14698520779) (lf 9371909871923351961676) (lf 14698520779) (lf 14698520779)) (node (lf 1585320401457348688) (lf 1022424879901212728) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227941) (lf 8191246182614638837816) (lf 3227941) (lf 3227941))) (node (node (lf 11745452195) (lf 1144046258291196016) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 138553095569492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528037642341) (lf 8191291194421656813580) (lf 66528037642341) (lf 66528037642341)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 98967724130350) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 123153356161108) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789404873) (lf 720657313769357326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 12080701560) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025317) (lf 927853685504589900) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1135039062794436708) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040714415) (lf 8117396136133673811988) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 1008926172224684122) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 1026933977221201998) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 1022435872735952918) (lf 6241869901) (lf 6241869901)) (node (lf 13872496543863466164280) (lf 990883188224786470) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 119859251085402) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1135026966555738188) (lf 14698504387) (lf 14698504387)) (node (lf 123710025212065) (lf 1130522266879852612) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 8191246185913173721150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 138550948773934) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 139654889193556) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941731) (lf 855771899660582926) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 139650460082302) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819161239) (lf 138552291000398) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 124805308317708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057660081) (lf 891800697216483350) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780629) (lf 138553498591328) (lf 10805780629) (lf 10805780629)) (node (lf 98531217785703672605851654) (lf 138552827920470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544365527102) (lf 1044936279357980728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 113261241073742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 1144052857508446284) (lf 114912724082829) (lf 114912724082829)) (node (lf 15101206689) (lf 1044959922616074328) (lf 15101206689) (lf 15101206689)) (node (lf 3195205) (lf 8117540278809540624454) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 8855401021365870575662) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609772716176) (lf 1135039061854912598) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693645) (lf 8191183109130111352846) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 1026933973664432206) (lf 11879456911) (lf 11879456911)) (node (lf 101716906541208) (lf 1026940573888315482) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 1022413881966198798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023635) (lf 8191291199919214952470) (lf 2023635) (lf 2023635))) (node (node (lf 1812111373) (lf 1144046255808168048) (lf 1812111373) (lf 1812111373)) (node (lf 5436416071) (lf 1144039662160953444) (lf 5436416071) (lf 5436416071)) (node (lf 69825364418639) (lf 138003474546780) (lf 69825364418639) (lf 69825364418639)) (node (lf 16913400032) (lf 1044949473497514064) (lf 16913400032) (lf 16913400032))) (node (node (lf 8486285992611741450374) (lf 1080981569856733270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 8265123242996786741326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307766132901) (lf 8191020978444014092300) (lf 130307766132901) (lf 130307766132901)) (lf 3293521))) (node (node (node (lf 1384593) (lf 131952939163760) (lf 1384593) (lf 1384593)) (node (lf 8855234388183685070992) (lf 9372026949020989390894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400632900) (lf 1080983765390327898) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210991) (lf 8117261028144852451348) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 16912539732) (lf 10403111059) (lf 10403111059)) (node (lf 17114325167) (lf 138554572701808) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 1022425976996937748) (lf 121510733373595) (lf 121510733373595)) (node (lf 138554908639412) (lf 8117396139432208695322) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6375858203) (lf 1026916384095633454) (lf 6375858203) (lf 6375858203)) (node (lf 14564335817) (lf 1035940071327039564) (lf 14564335817) (lf 14564335817)) (node (lf 1144037465621479638) (lf 1022431475763118118) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326229) (lf 8560118009296671146032) (lf 3326229) (lf 3326229))) (node (node (lf 11879653541) (lf 1035953270164340836) (lf 11879653541) (lf 11879653541)) (node (lf 131406606508239) (lf 1008923970718318676) (lf 131406606508239) (lf 131406606508239)) (node (lf 128108608413863) (lf 990879888347725836) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 98967724425262) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1080989262411497556) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 720658413281001486) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797105876965343236) (lf 139650057355271) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098979476296319124) (lf 1008918478797406284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631495) (lf 1144052859119059044) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312605488510992464) (lf 8117504222524730900500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963853893275631750) (lf 1080983766396960858) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115941660810297348) (lf 138552291049550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820749) (lf 1130525562327777302) (lf 6241820749) (lf 6241820749)) (node (lf 1007707) (lf 855780696961564720) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 131953878990960) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 8486529206778466173004) (lf 51132727140427) (lf 51132727140427)) (node (lf 15101321425) (lf 1022431477910601798) (lf 15101321425) (lf 15101321425)) (node (lf 3326247) (lf 8191327250706466537534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 105015240155307) (lf 1135019267960963118) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595473) (lf 981902374564741206) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056431) (lf 972865489972428814) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 1080976068271767559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096216887446) (lf 123157382692948) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603545) (lf 1022425976460066828) (lf 48934106603545) (lf 48934106603545)) (node (lf 16174948529) (lf 999887088273571862) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563942553) (lf 1035953267547095140) (lf 14563942553) (lf 14563942553)) (node (lf 127008023060679) (lf 1080983769819512922) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690001999) (lf 137999850668070) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114718431) (lf 990896382364319806) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412526040113757855876) (lf 138552290934862) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306155323589) (lf 1026933971449708622) (lf 130306155323589) (lf 130306155323589)) (node (lf 1876195) (lf 720654015100207116) (lf 1876195) (lf 1876195)) (node (lf 3342661) (lf 8191345275000580702288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 11543412743) (lf 335889) (lf 335889)) (node (lf 8781505959783715651726) (lf 8265123225404600696878) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1144052858179534934) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 8117450176030667472910) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 138552290164743) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078634) (lf 1026943872423198816) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123159866572952) (lf 1022435872199081998) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056371) (lf 792721505682587674) (lf 2056371) (lf 2056371))) (node (node (lf 6241345549) (lf 16912539768) (lf 6241345549) (lf 6241345549)) (node (lf 5973286981) (lf 1144040761672581222) (lf 5973286981) (lf 5973286981)) (node (lf 123710025195735) (lf 1022408385884373028) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 999920074293493852) (lf 3383707) (lf 3383707))) (node (node (lf 3825541159) (lf 1008926174841929818) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1135026966689955918) (lf 44535523106831) (lf 44535523106831)) (node (lf 134705543946405) (lf 8191029985643268849676) (lf 134705543946405) (lf 134705543946405)) (lf 3424597))) (node (node (node (lf 1646761) (lf 16912842887) (lf 1646761) (lf 1646761)) (node (lf 1482931) (lf 112162669756492) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400518164) (lf 1144034160576233562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523735119) (lf 828750302298963988) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 14161240211) (lf 14161240211)) (node (lf 4228325425) (lf 139654889635966) (lf 4228325425) (lf 4228325425)) (node (lf 120410684874907) (lf 1022439171136667668) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147479) (lf 8117450182627737239578) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858191) (lf 1144009974407479342) (lf 6375858191) (lf 6375858191)) (node (lf 1663051) (lf 1144026463994544204) (lf 1663051) (lf 1663051)) (node (lf 1843297) (lf 1022424879364341808) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8191246178216592326704) (lf 3326231) (lf 3326231))) (node (node (lf 15637815465) (lf 1144039661221429348) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 117655797940308) (lf 113813078204559) (lf 113813078204559)) (node (lf 9076843046387410583718) (lf 8117360102938608271372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 927843789497286702) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487368) (lf 1080990361923141716) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 909421) (lf 8191029986742780477454) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 119859250413575) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308723) (lf 1144026467618766924) (lf 12819308723) (lf 12819308723)) (node (lf 122609976533143) (lf 1144052859253276774) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074449) (lf 720660612841160726) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893719) (lf 138553095938138) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 125356808634452) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139103322218701) (lf 1130507970409906202) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056379) (lf 990888685782925360) (lf 2056379) (lf 2056379))) (node (node (lf 10773348921001831055364) (lf 112161729445964) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140365) (lf 8855473095452583051340) (lf 51132727140365) (lf 51132727140365)) (node (lf 15101305049) (lf 1022435876628267088) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 8191291225207982391364) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 131403519221927) (lf 9371873826633658515502) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579089) (lf 1008923972329013334) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859755) (lf 8117306060842591354894) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 1144026464464650316) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287171734) (lf 16912908372) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769417) (lf 1022439170599796748) (lf 66526963769417) (lf 66526963769417)) (node (lf 974931) (lf 8117360108436166410262) (lf 974931) (lf 974931))) (node (node (lf 745499) (lf 1080990361923141637) (lf 745499) (lf 745499)) (node (lf 127008023109831) (lf 1026943872825852000) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338127) (lf 138001461280830) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 999906880153960516) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144904496058220550) (lf 125355869110356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323533) (lf 8043744299713359953998) (lf 130306155323533) (lf 130306155323533)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 1253511) (lf 123156846125152) (lf 1253511) (lf 1253511)) (node (lf 3288719377) (lf 9371954891426951331886) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 8486529214475047567450) (lf 14430134419) (lf 14430134419)) (node (lf 16980484301) (lf 8191327224318187470862) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 117656670355540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 1144037462735044704) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1130525561790906382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 936836693758705690) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 761877) (lf 139654889267326) (lf 761877) (lf 761877)) (node (lf 7047159881) (lf 16912957560) (lf 7047159881) (lf 7047159881)) (node (lf 140202833862871) (lf 1022431475628900388) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681))) (node (node (lf 7046766629) (lf 119858311135322) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 1135032464248176718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9003074083391570215076) (lf 8117261023746805940236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063))) (node (node (node (lf 9597722763) (lf 95665565057031) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 119859251150938) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 1026943868396666976) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 972865490375082004) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981044251920580612) (lf 1035945571099918422) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4765294659) (lf 981896881435787340) (lf 4765294659) (lf 4765294659)) (node (lf 9224362949183415074970) (lf 137999447932950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783975) (lf 8117540254620284813338) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805772432) (lf 123157383315552) (lf 10805772432) (lf 10805772432)) (node (lf 6107521091) (lf 8855401037858544992332) (lf 6107521091) (lf 6107521091)) (node (lf 53332555800657) (lf 1130522265537675312) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522847) (lf 8191210153817619808312) (lf 3522847) (lf 3522847))) (node (node (lf 11611234467) (lf 1144040760733057126) (lf 11611234467) (lf 11611234467)) (node (lf 131406606491791) (lf 1026940568519524436) (lf 131406606491791) (lf 131406606491791)) (node (lf 66527500755045) (lf 8191237151226128269324) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1008908582790103086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 138554572144724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 909355) (lf 8191048001141289992206) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 16912957573) (lf 1171471) (lf 1171471)) (node (lf 16577454265) (lf 1008919578309034062) (lf 16577454265) (lf 16577454265)) (node (lf 8191327264458147414166) (lf 1022395190134030348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177961) (lf 792721505414152214) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893333) (lf 1080987064931844192) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 139650460008532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1135030266232520908) (lf 1022435873004388378) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089087) (lf 936849888300892216) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 1026932876770050124) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1135039061183823948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15101304993) (lf 1130525566220091472) (lf 15101304993) (lf 15101304993)) (node (lf 3440961) (lf 8191345268403510935620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 105015105904807) (lf 95665565368366) (lf 105015105904807) (lf 105015105904807)) (node (lf 8265082710607389065360) (lf 1135032464785047638) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224444023323630321834) (lf 8191147080333092323342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 963883578881130574) (lf 5435957261) (lf 5435957261)) (node (lf 8120639513) (lf 1035945574119817302) (lf 8120639513) (lf 8120639513)) (node (lf 103972048137830297449857048) (lf 87970460491790) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007251) (lf 8191210135125922136086) (lf 2007251) (lf 2007251))) (node (node (lf 119857170497674) (lf 138553901244518) (lf 119857170497674) (lf 119857170497674)) (node (lf 8486466157489772093574) (lf 138553499009120) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6376087639) (lf 124808529707088) (lf 6376087639) (lf 6376087639)) (node (lf 16980517089) (lf 1044943975939375174) (lf 16980517089) (lf 16980517089))) (node (node (lf 11745419427) (lf 139649520484436) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 8855401038958056620110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 107598678058756990325784612) (lf 7231790286609372577804) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457357))) (node (node (node (lf 1253509) (lf 125355869397092) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 1135033561612337198) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076869) (lf 9371972930014716657754) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 8117243013746342936596) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 126450682986501) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 1144039661758300260) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350219) (lf 1022408384810631188) (lf 122610379350219) (lf 122610379350219)) (node (lf 7852564565) (lf 1044923084815794202) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228079639) (lf 95669055029294) (lf 4228079639) (lf 4228079639)) (node (lf 15638012103) (lf 1135020369485873228) (lf 15638012103) (lf 15638012103)) (node (lf 140202699612367) (lf 1044959919126413348) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 1080987067414872160) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 1135039061318041678) (lf 114912858300559) (lf 114912858300559)) (node (lf 108203214782563847118798886) (lf 855771899526365196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145))) (node (node (node (lf 10403045515) (lf 117659824873558) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 131953879056496) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 9372026976508780085344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16040911055) (lf 8191102047635353419796) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 138552827486294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624729795) (lf 138552156831820) (lf 13624729795) (lf 13624729795)) (node (lf 53332555817037) (lf 1130511268676403222) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023655) (lf 828752502127525924) (lf 2023655) (lf 2023655))) (node (node (lf 123156108083344) (lf 16912908460) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980235) (lf 8265123241897275113548) (lf 13758980235) (lf 13758980235)) (node (lf 1585320401457315920) (lf 1044959920468590648) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260709) (lf 8191291218610912624696) (lf 3260709) (lf 3260709))) (node (node (lf 12550791339) (lf 16912842872) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 1144034160575987796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 108807751456828358694338600) (lf 8117540246923703418892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424613))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 97318390292645) (lf 1008905284255219758) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 138553498271828) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789404841) (lf 8117234003248553295886) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 16912908421) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 112162266316876) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 9372026978707803340900) (lf 135804653084887) (lf 135804653084887)) (node (lf 9372026984762097385646) (lf 8117423157731438084116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879251) (lf 1008926172358901850) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 1035941176475959374) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555767885) (lf 1022438071759241238) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496543863466033208) (lf 999890387479543846) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 123157785968736) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1008918474770874444) (lf 14698504331) (lf 14698504331)) (node (lf 123710025179345) (lf 1022438074846249028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 8117504245614475083838) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 1144016571611463726) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 8265123247394833252438) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941707) (lf 882793497424855054) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 927853682350473292) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454247) (lf 1144027567130394702) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 16175145169) (lf 936836693490270230) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416393365) (lf 1144037459580928096) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 1008926175781453914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690034767) (lf 1044959918455324698) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 882809991307231294) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 981897980007891022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 963883575726997582) (lf 112713566560397) (lf 112713566560397)) (node (lf 8302034753247350751392) (lf 1130531064315183192) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227973) (lf 8560262136579375169606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 95669055447086) (lf 1630343) (lf 1630343)) (node (lf 131404458745999) (lf 963865985822670894) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 7969849201842958352398) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 1035941170838618117) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 1080983769416859738) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866687640) (lf 1130507969604599822) (lf 123159866687640) (lf 123159866687640)) (node (lf 2023603) (lf 8117540252421261557782) (lf 2023603) (lf 2023603))) (node (node (lf 221205) (lf 16912416773) (lf 221205) (lf 221205)) (node (lf 5973286983) (lf 1080990366889279590) (lf 5973286983) (lf 5973286983)) (node (lf 6376054863) (lf 124809469231198) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 990910676015480920) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 117659287879766) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 8412697195586731589710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 134705812644037) (lf 5682272791614206427148) (lf 134705812644037) (lf 134705812644037)) (lf 3342673))) (node (node (node (lf 1646737) (lf 11543707653) (lf 1646737) (lf 1646737)) (node (lf 1080961229026328720) (lf 138550143025198) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762089264516544363790356) (lf 1135039062123348058) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523735143) (lf 8191048004439824875540) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 139646903238740) (lf 12013723795) (lf 12013723795)) (node (lf 139650796044462) (lf 1144046258828066928) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245066955) (lf 1022431474555158548) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023543) (lf 8191183115727181119514) (lf 2023543) (lf 2023543))) (node (node (lf 4228046863) (lf 1080959579624177710) (lf 4228046863) (lf 4228046863)) (node (lf 15638077641) (lf 1080976068271833164) (lf 15638077641) (lf 15638077641)) (node (lf 1144037465621479630) (lf 1022435873809694758) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162391) (lf 7969849220534656024624) (lf 3162391) (lf 3162391))) (node (node (lf 12416524453) (lf 1080989266438127716) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 1026938369496236116) (lf 122609573945487) (lf 122609573945487)) (node (lf 131407143297191) (lf 999887087602483212) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 138550546120750) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 125352379449428) (lf 53331750395921) (lf 53331750395921)) (node (lf 1049465172316979368) (lf 6124994650483552600078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 12483338324) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 1026932877306921036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1080990362460094566) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312605488510992432) (lf 8117540251321749930004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 119854821228549) (lf 1253401) (lf 1253401)) (node (lf 97926681115943860034904068) (lf 117660227125332) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890977997) (lf 124805308432410) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072827) (lf 882802294725836848) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 12483657848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 8855464088253328293964) (lf 51132727140421) (lf 51132727140421)) (node (lf 123710025113761) (lf 1022435875957178438) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408175) (lf 8191345265104976052286) (lf 3408175) (lf 3408175)))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 97318524510351) (lf 8486430111093989425198) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1135026967226826838) (lf 132505178579145) (lf 132505178579145)) (node (lf 1958091) (lf 990879888481943566) (lf 1958091) (lf 1958091))) (node (node (lf 927837190414786694) (lf 112158239719429) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287270054) (lf 125356405981268) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769431) (lf 1022431474018287628) (lf 66526963769431) (lf 66526963769431)) (node (lf 8892402629997261095088) (lf 1044923084547358742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14564139161) (lf 1080989262411497479) (lf 14564139161) (lf 14564139161)) (node (lf 118211393151171) (lf 119859250659418) (lf 118211393151171) (lf 118211393151171)) (node (lf 69825498701911) (lf 124806382223408) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114718399) (lf 999903581619077182) (lf 17114718399) (lf 17114718399))) (node (node (lf 1368103) (lf 117659287601236) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 113257751412814) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892579) (lf 8117206980551277395980) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 8191345279398627213400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 117659287986262) (lf 598033) (lf 598033)) (node (lf 8781505959233624260750) (lf 1135026964542472238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 1008926171352268890) (lf 6107586627) (lf 6107586627)) (node (lf 16980484325) (lf 8117459183229922230286) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 138552290631758) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078618) (lf 1080987067951743072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 1022438071222370318) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 828750302701617178) (lf 1859795) (lf 1859795))) (node (node (lf 761883) (lf 139654889193477) (lf 761883) (lf 761883)) (node (lf 7047028805) (lf 131953878564976) (lf 7047028805) (lf 7047028805)) (node (lf 123710025195727) (lf 1022418281489170468) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178761) (lf 1044956070567280732) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 1026940573351444570) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784527) (lf 9371927887421373104206) (lf 52232238784527) (lf 52232238784527)) (node (lf 9003074085041039229124) (lf 720660612170072076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473749))) (node (node (node (lf 7379454317793767374980) (lf 98967723819013) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 113262181384270) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1144052858447970394) (lf 1761367) (lf 1761367)) (node (lf 8523735087) (lf 855771900063236116) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466993) (lf 927853685907243084) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 1044959918052671508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 8117459189826991996954) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288081174635429910) (lf 12483723436) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 5302231115) (lf 8043744298613848326220) (lf 5302231115) (lf 5302231115)) (node (lf 53332690051161) (lf 1022425978875985968) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375389) (lf 8191345257408394657840) (lf 3375389) (lf 3375389))) (node (node (lf 15637881001) (lf 1080990365949755494) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 138552827101268) (lf 122609439694991) (lf 122609439694991)) (node (lf 9076870067985174806694) (lf 8117396131735627300876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 102266259013678) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 126451891093588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893003) (lf 720660612304289806) (lf 893003) (lf 893003))) (node (node (lf 7527046280383705464964) (lf 125356808904804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606359) (lf 113261777944654) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068439) (lf 138554572210288) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175194321) (lf 7010456384819777716246) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825410069) (lf 1144034161180262490) (lf 3825410069) (lf 3825410069)) (node (lf 8412634141899923931268) (lf 126456320278612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135030266232520908) (lf 1022424877887946778) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980549853) (lf 999895885037682736) (lf 16980549853) (lf 16980549853))) (node (node (lf 1315106069458231300) (lf 963882481986748492) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 51132458639373) (lf 1035940072535146572) (lf 51132458639373) (lf 51132458639373)) (node (lf 123709890961569) (lf 1130522267685158992) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277113) (lf 8560226106682844512324) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 981880382318870574) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 1135030265761759318) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056395) (lf 7305658328797149446158) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 1144026464598868044) (lf 3288473615) (lf 3288473615)) (node (lf 1107989973884518550) (lf 139650057355348) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769369) (lf 1044959917515800588) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023669) (lf 8191147084731138834454) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 126451891093509) (lf 120409073868947) (lf 120409073868947)) (node (lf 7896134315035445444742) (lf 1035951072080609376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523620447) (lf 124807724400708) (lf 8523620447) (lf 8523620447)) (node (lf 17114833137) (lf 972886381901316166) (lf 17114833137) (lf 17114833137))) (node (node (lf 10847144907794660253702) (lf 131952938975316) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793800333) (lf 8265105228598277226574) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731139018789) (lf 720657313635139596) (lf 57731139018789) (lf 57731139018789)) (lf 3293511))) (node (node (node (lf 1384583) (lf 123156846141536) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 1026916380605972526) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 8855464095949909688410) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 8191345238716696985614) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 117653516222471) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1035953270701211748) (lf 516143) (lf 516143)) (node (lf 104576584816600607743361050) (lf 1044959917650018318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 972865490777735194) (lf 2007157) (lf 2007157))) (node (node (lf 761869) (lf 98967724851246) (lf 761869) (lf 761869)) (node (lf 13490512069) (lf 139650460008568) (lf 13490512069) (lf 13490512069)) (node (lf 140202833862863) (lf 1022435873675477028) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 8191210142822503530532) (lf 3293449) (lf 3293449))) (node (node (lf 3825606697) (lf 138553096241242) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644899552838074382) (lf 8855473096552094679118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 10403029131) (lf 138550142418949) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 123157786034272) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 8855473106447699329120) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194319) (lf 990879888884596756) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 1080981567373705302) (lf 99516071190675) (lf 99516071190675)) (node (lf 13356277955) (lf 1008918479200059468) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956382669815962) (lf 1022408384944848918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783959) (lf 8191327230915257237530) (lf 17114783959) (lf 17114783959))) (node (node (lf 123156108083344) (lf 125356406571108) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893214411) (lf 963882478497087564) (lf 13893214411) (lf 13893214411)) (node (lf 12986944728738600517712) (lf 1022439173015715888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 8191237175415384080440) (lf 3178789) (lf 3178789))) (node (node (lf 12550774955) (lf 131952939040880) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 1080983764853276756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 57731273498665) (lf 8117459182130410602508) (lf 57731273498665) (lf 57731273498665)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1035930180554375214) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461164236816) (lf 1144046255204073556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 614443) (lf 747685508603494414) (lf 614443) (lf 614443))) (node (node (lf 5301739535) (lf 16912957575) (lf 5301739535) (lf 5301739535)) (node (lf 12416508055) (lf 1026933976818548814) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571222) (lf 1022398488668962828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057856721) (lf 828750302433181718) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805780631) (lf 123154228772960) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 1008923976758198358) (lf 1630279) (lf 1630279)) (node (lf 138553297944780) (lf 1022438072027676698) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529118) (lf 972878685319921720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229436579) (lf 112161729740876) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114897932) (lf 9372026965513663807564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15101272273) (lf 1044959922079203408) (lf 15101272273) (lf 15101272273)) (node (lf 3473729) (lf 7969930297422576746566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 96218744414351) (lf 138550142730286) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855378520966094717072) (lf 1035945570093285462) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1941613) (lf 7305739393590442262542) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 963883579015348302) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058262794264) (lf 117659824750678) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 124805308334094) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 8191237156723686408214) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946194) (lf 1144040757645852677) (lf 119859250946194) (lf 119859250946194)) (node (lf 8486466157489704943750) (lf 1144037463137697888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69825364451407) (lf 138002669240400) (lf 69825364451407) (lf 69825364451407)) (node (lf 17047716080) (lf 972891879459455056) (lf 17047716080) (lf 17047716080))) (node (node (lf 127005338427555) (lf 981902378054402134) (lf 127005338427555) (lf 127005338427555)) (node (lf 8117504253868195217548) (lf 963883578008715342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 107598678076771388835266596) (lf 7674512144379207122956) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490125))) (node (node (node (lf 1384581) (lf 126455380754437) (lf 1384581) (lf 1384581)) (node (lf 132503030833297) (lf 9371981913024715604014) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076821) (lf 8855473103149164445786) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584211047) (lf 8191029990041315360788) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 126450682986503) (lf 10403094675) (lf 10403094675)) (node (lf 12819325103) (lf 1080990366486626406) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350171) (lf 1022413882368851988) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549861) (lf 8191102050933888303130) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375563287) (lf 963865989312331822) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 963882476215369804) (lf 14027399365) (lf 14027399365)) (node (lf 140202699579599) (lf 1022413883576811558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195157) (lf 8191210143922015158310) (lf 3195157) (lf 3195157))) (node (node (lf 11879653543) (lf 123156846018656) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945543) (lf 138552290508878) (lf 122609573945543) (lf 122609573945543)) (node (lf 108203214782563297027211302) (lf 891800696545394700) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681))) (node (node (node (lf 11476787339) (lf 125356405981189) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 12483723384) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 138553498468448) (lf 122610110882003) (lf 122610110882003)) (node (lf 16040911023) (lf 7010555462912068419604) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966046916740) (lf 138552827502678) (lf 98966046916740) (lf 98966046916740)) (node (lf 14161600707) (lf 1144026468021420108) (lf 14161600707) (lf 14161600707)) (node (lf 6510321755) (lf 1022425977131155478) (lf 6510321755) (lf 6510321755)) (node (lf 2023639) (lf 999889287967916068) (lf 2023639) (lf 2023639))) (node (node (lf 123156108083344) (lf 139650057732222) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893198019) (lf 8412697194487219961932) (lf 13893198019) (lf 13893198019)) (node (lf 1585320401323098192) (lf 1130525565012131902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309861) (lf 8191345261806441168952) (lf 3309861) (lf 3309861))) (node (node (lf 11745452171) (lf 139649520484472) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1026943867054456916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807751488355205487591464) (lf 8560262104693537964044) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p33124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c868510f825a05fa744ce8916d6140c5c2510d8cee442e1bb83fca213433401080e5038a0ada883ce731c0a0f3473851059bba39bc0a98f2ca207392c7c483cd1f09440676c8eab02b638ba776c015002e04f2744c50d0a0a2fea6f9ce891dda05146f950ff9f761fe287ec1451a1d43ee2c5817ca1f319dc21483fea1ef113429d84d28f83208c3e050f58a761c7a240c4810da943ce018803504b607cc10c50f1839235aa877c67903fa0b7c12750ed8ce617aa7edc5071fb543ae13a82ae8fff208c3ff50e98e221c5411b82e6a1cf199c2ed4753904a1d4c028441d883a43068608050a18701448618192a1cb048403750e38462071267acd491a22330424a815b19e91d9e4198766a19304ac86450e1879a437e23a88be8ebf20d43af50dd869a12f286dd0db0a4a149c2948bc2a1b7436c5e985391871436e29d853f176d43665e28545184d435e618852d179d435629785331769434e86990d51712140460350d589f613f45b550d398a22e142838bfaa1a30cec20050cf887201ba866c043008a0ada3aec8330eb9410637984792082176a865c12d2193033c03750c78086011415950c5860a1192861c7790ea11d5602887550fb943063a988250f851dee412877aa17f031c037416f8566040c0b750bd835e0aca85dc12f00dd05063898715027f050400d813ea173096c85bc679049942ce22882ff066d413615b82af01ca048408647e18e2613cc278862f21651d1e3a387e08faf20b43eb48118c421a3482688109013208c40450b588a22afa859c6c50e6942c6226852509a142be0698445215701b4135474d8fc21d3485550ada0a618f2855c7ef0af5410e2d59042a1531bbc333871ea14f031405550a58c661b3c27a50a38642176a850c60b213f07ac162509d892a0ada84dc42307f542661bb83bc9f731c547db82d11f7209ec13e9064a12f19243a150958eaa01427dbc7150c7608041018fb6a127198438f4815902a1882848c64d211f0e0483b50618e2a1b4c13d827d20c213da846c4070d21422e0fe863ca1131c540fe82e30d061cd436382d2a10f1c540fe82e30d060b343638734a10b20ec3f04fe18e2a04e41c38fe121051c963858724a1071c54101813905a14206033806b02ed41fe574865712f541f619a817aa0f719b43925079814238c23fac67720311d263a487f49f8b1c547e24fbf82f23d32263c7151f7d130e261806b098d099e37f84a484c7099c032826289471c541708fb0893b128c362849ca0ef19dc31e507587060dfc01347218e161bbc3338720a0e707b430745df8b56177a838c5af0cfa0cd437d85eea0df0ddc825506d8b5e16cc0e2506b8e9a204431050698c9a407410b825b03891fa63a487e8a0cf14fc1b9870b026a13523f1c8370fc541961c39060a0c7021409b9061870a009a82fc37d06f2009a220c4410fc54176011813ca0b71b54180c085060203b401350598cae085a82bc23104d14156403883ea0a716c42d98026a0a31c5413a82d2a09f1bc42a2871e8f7b208c3de504d9076206a825c65920314126225850109a1411e3858720a08b16b436f864f0ba11e4e2d6865320311d2e3a58792900f20b4403481390261882821c3210bbd410640488230fb140fe06582689073112423c471f8e161c7a3ddc83910761eea81ec12f05891e464118790a07702c4057801b00c604323aac8190ea940e613c86d501d20ac281bc2f706710a4e01a81dd030a06a2144c2890d7e0a4a81ac0cf02fd40ce22884f0a063038c07086d4a05f09bc166502d8dfe0432815c26d056103e6019826d04f203e20bdc6fd02f540a61ac83e1087d121e36386d3093511fe23f84870da9409e8138f0b03b63c62813c1d703b23c927a2cf451e960d4c79f4f4586aa0d447a250258066049c03745e78b5e179c31e5023830a069a810c04705fa0ddc19b501fa03218f43898142a03b077c0ee8216a037062c10243eb87d63ecc19e833b07be0bdc1de4fb386ae0d641de43eb87d63eca77ec1d903aa3c2c1068efca0331c540fb863ca02f19f480ac3770c79404e02281e100dd404606f80f8a01f04ec09e82c9201b13ac31e500b81be049c07c500983e61964803c37b0c794016249848d0da9400e0958174a0030d641ef84429fff011c1ae806e9ffb1cc478b4ffb81da00c407d4ff98b5e1c4437a86d49fef037c14180f89feb024c04a8659042d3fce06481749fe30d9c3538610812700c40494779906a1de27f7c12b02f91ebe41987ae9fdb02840b84feb83ee087410b82d100ee032c04a4fe986ce01ba7f3c0dd01fd3f2e389854f1f953f9603184c49fc71a142004fbd88a21c4c7de84f7070a0ce23a3c83b0fdd11063a3883c887710ec03384409fc31b4c27b4fb59f6a13da7efc4050af53f7613782909fb712a42bb45cf8b5a173a7ecc6ff0da93f5e389837b09e93f563898fbc9fa71c3c32a837b0e361af427a47a18e961e827e8c2750da93f3e7dd87ee9f9b1c4c22885591f970e042774fc98e2611442ac838109ed3f1e38a827505993f1613a81fd05993f0e2b687429f830d8c3084fbf84ea0b3a7dec38108a213da409c83710253eee41d88389f7313d436982d09f6f13d47dac45708b2009a0bdc5af0cfe070c2f7417982f2018c0bd4fb385fa0cfa7d8c6f90e69182e031806904d51826304806d0c15) (ReplayFast.packedGroup 6 0x7cc10d51dd83e609328edc6e30da947660f9863ca3af04d48eac44b09a5474e34182e30e69474618385bea39f068c1484a919522101455051cd84de449c81751cb888213523a5d0750c791886050836f04561d2c31051498dc645228e4d12705a1471e37d86d4a38b10841bb917b8cfa45ea8e1c6e30b9d470609a84d2a37f01d401351bd895611928ddc1a30ba146e613782cea36f080c8284229814219c411451b580da01a426651b38c76086a8d8c3770ac546be03291ad80d205da856c139026e0b2485651ab80ce0c5a82dc72f0e56416c80c51a9825a1334033817ca34f05e47a451a588ea3ea28d1c749106146860318444a33f09bc146519d8b4a167c7a4515d889245727efc5371fbd466e0d186530ba9466603184cca32f194418c51958d0a18f28c9c6f1095246463918fcf0af1463e0fb82cca31b09bc36a50c1a18210628c5c82105b646263f488430e45461e03f80b0a30b07dc817518380f2024a8c0c49b0b260fda8bfc19b042d444e1bd9112a2fb141426a517b866a0fda8bcc2fb062945de25785788f471e8c3e151759f76134430d871e8fab0c1c32286dd089211943e787c90ffe1f542dc847922e717c418f85e8a2e31fa4269516f8be245b62538702a2d70bdc19b51698f7a1f3a8b3c67b0dea0d6c1b485e8a2cb17bc2f481e30c2540b603584511faa0cac25f849b093a039481651638fc613428b0c30922bf1e64028515d895611e28add04907f5456641b87030fef1fdc41343138ca20c4c2e751438c9e450a87bc30721ed455e03e80a8a2ab04bc26651538db217d4382515183fa0b328a7ce951da611d476b514d80fa02c28a5c5f52193191486450f78a0243dc405514983460a2a89cc1352271451e08291458ece1d3a8a1c6df0b9d450603e90a6a27f01f4055513d81ca04ea89dc42106ee0fda40cc4fd06e2206289cc4d30e8f1d1c2bc51378b7244d623291338fa22002898c3810a2213ba897c0c7015d44ae0688176a227143c277511183da1832884c44b06e6134287bc4650f9a1f92873c6db09621c0a871c54d21a3114427750c9860e16e2858c4af0e05428e06280ae87f318bc1fc506985ee0cea826c4ab0e05202e1b8880a9fd71c547f55049808244aa820c5ad222140ee00a90d09fef09e48844ff58b5641027ded0cd20993ed602290689dfb1c4c7da483b80623fd241bc6f321450fae02383ea906b076c77e4833808e3ef22eec5ab0bb920b63859112905716ac8734825808a438a411c1eb2191208638590f690331c348584817808640ea40ac6572039202e38690489007049c7fb45b98b5216e22edc5ab0bb506560168194832700b40c9430b805e0c2a184c02f06110c36017830c811b00a404641058076041207ac02b01e9028e01c80a2836700f40d941b5807a06d20d8c03d036106e601e81b8861f00bc1874197805a065a0dbc03d036d0c9601f8324864f00fc1934323807e0c8a194c03f06511c8e38587228f9720dc3e547fb906e1fea3fbc83b10051f5641d87d48f5320643d4478990321e223bec8190ef91ed640c880a8f6720643da47a7904a1e9a3c3c8250f0d1da641287688ec320943b047a3904a1eca3bac7a30ee91dc63d187708fa31fdc3e847bf8fee1efa3b9c7f70ee5203e4118814901b208c41047fd905a20aa3e6c82d0f991eb641687fc8f331e643d647ed8f32203a3efc7990fbd1f1e3cc87c68f731e643dc47a58fda20323cac7ed0f291e2e3f6878a8eff1fb43bf4783906a1e923acc8330f05188640b862080a31d6402847578eae01423a8c75100a11d3e3a78050a25b0c1c32286dd073a022410e81910b7d41ee385907a8e4f1c2c39344d58e1a135226cc70d09b1134638684d089a71c3426944d78e1a135a2ddc5a90b7516f62d485bc8b7f16a42df511f8082447a853c041214d43b62d790eca21b108c88650b3808e42ca85cc1f3217140b6021902ca06f011c81b505983ee4162827c66d209d40ce3899032a05f1c54817502383ba408a805c0332015404601990109fe307bc7f841c5808a071219dc04706750cfe023833e8673011c19c4337808e0cda19ec04706791cd638887349f631c447d841a7806a069a279c71309e513c638984f085a71c5416944f78e2613da277c71309dd13d638984f49fa7144c7e940998062026204ac0310129063e2d9818e860716c418140ff806603fa07dc03301f502b602080ac8163010405845ef8b5e17ba7f3c0331fcd0436021810c815f010405740a9808202a2055c0410155025e0188096813700c404d40fd806603f2080c033020117462d685d08bdb16bc2f645eb8b5e17aa2f4c5af0bd1069601a81a4835b00d40d641a9806a06a20d5c03503550c5e01b8316862b00dc18a431b806e0c6a18cc03706310c7601b831c859b1c5416642cf8e2a0b3a168c71505a1174e2d685d28bab16b42ea471b8e1e1c6a890c041224143ce32690f2a14b1c4c852506d808a41b2895c0a900fe44a6040863c93f3137c09f496b93f2095c4b542ff867616c417f86d4a2471b540779122a24f18d410182010daa44962298455004d448e31a8633010e414a2eec6670bb9448606383dd223f0204055511d83fa0b7c126511b8082011412551198a9615245e051178a6e150c6285115808e1272889c66b0dde1c9a888c5b30c6a06a410c50d1803e)) (q (ReplayFast.packedGroup 6 0x1bc1aa81cf1acd36961bb832b24b63eca6b3c37707fa1cc42d788450e820a6435d838b0792043c093812b0e360edc91c802b1a7a355e86080b9197d10660f585ad0b660e2c6ca8d671b4a073c1a98ccd017210643e187871b3a48ec6ab8da7830606d26cec5ad0b62365e1e083570631362636186c90b5e0ddc1f880c5248d356631a86d106ee0fec1fb80c5046e1cc4173915705a10c4e211864b06ee19dc2eb831307f60fdc6ac85ad0d9e1b0c6ba86af0532031411b80a900ea0f0c2c18fef1b0b352c69585d91a71360e6c78d670bb236926bac73103de183c14d836309420ef42c1925c9ab3108c1bb867706260fec1fb87310082175c32587d31a061abc0f7829b0d9b356438787150c721b2c36687130e820b9c2c18299014a029c1de8363204a183c2e58311031e009c6b4c13f01dd35660f7873100821f4c31e807f048202a4173806700c6030414e82950592183c16283c30dc6160c8e486d509b61592681c0c5046e43a48244cfd8eae1e9430043138c96108c1bb85d7062611bc83483c10cee497c1fe807524b248bc1c583c90d12024c93187c524c21e9e237906903de0d74307829b067616d42d682f30c7a1c443a0856d1a060d4420a87c30f4e0c2c6c4847319f9340e6ce84731a051f16325842306ee41a41e092590fa60e2c33b87c504a21abc0f7835d05323ffc307833b021e16d42d682f30c7a365c6c28d69017e00bc1a5830b007a072c8af47c58c96108c1bb906907820e2c33b83c90d12360c31e87111b2e36146ba874106961aa414c820d0ada369c6b48d59082a073c2db8183032a1dfc3e24d838c96108c1bb9069078249641c5867707921a242d985ad1b2a360c6b9834b0d5207ac14c923b249236946b38d570e82073c0c181930ada1e043e38414a4c7192c2eb846f20d20f0403a870f0c7a16c419d835d24c31abc11b80a8a4bf192c21183770bae0c4c2379069077a1cc4422925d8e82496e2898564a4b30ddc32584230cee019c03280c101960ff43579257a46e183a917c64b08460ddc2eb831308de41a41e083bd0cee18d403c922f07fa1cc442292530e82495c04980672469495e31a864b04121abc1ae9234a4ab019403182c4a4a71c5c3a0522f8c96108c1bb85d7062611bc83483c10c6a18e433b80c104824122335d069008e07bc1ae860f0dc6494a189c0470bae0ddc32584230cee0c4c35785f103de0d7430785ad246e0ff491787110e6e1cac39d863d00fe090492586e30cd641a4929c2ff04fe1752335c29b00fe090492586e3008e0c7c1bb87d30572127c927844724a6061c0fa85d5060a02a406083c309f226ec37586db0e0a20bc41488090f96176c232866b0962294a929c07f06ee1f4c89281f513f9492e1628063015148be21186770c960c4c35783770bae0d740f7860f246e0ff42d680470fa60a7414a924b0e1e1b7c917863d224e0904173525195d61b6c55b524b8bae07bc1ae860f05360a742f88377246e0ff42d687d32495493e892849ea49b01fc31c8295053a011c3e980a900c6030416283c10dc6449c834524b85aa0c7c9228047189a127c365863d00fe44940fa8a00a48b1bbc3909055105548de2d683770e6221143a086df246b1c3c14e8295200a48ba189c5d70846192c1bb87d30cee1aa41898067018a032c14e83fd07820a54398884520d20bdc3a092330e1e48d418c43138d52175c1bb864b084619dc9248313108a0ff492290e9053a48da922c2370bae0ddc922524986ee1c44398872b07fa491e11b9237248b41a41e0924380ea02a2834c35720d148de0f5804706ee1f4c197832b00de048424f86bd0da61b3c91a923724830c641e0523f8ffa20fa422c5830aa60faa189c7410e1e07ac35480470846192c1bb87d30cee0a5442282c30dc201bc1ab83c1062618f4116820904c10c4e325842306ee1f4c023806f06ae0f0418985b30c6a48ec14880fb0036037c04982d104b60b9a91ec183032548ee10681a6908b0a5414e87410e1e175c0f586a904a2108c32583770fa619dc16a82b9058a01ac917832f246648d418c83c1108a48da91cccdd1972338c673803d017200bc8604845908a2bac56e8ab715aa17d42588da4a46f401431e83fd041248b291ac0470b5a1744802863d0daa061c1fe807f224948ce38b86df24630c641de522f8e1e011c17f90690e2e0ef2422c721108a1e84178522d846e031413047d3806e00c41e047718ee21f4a915c71504ea3f62914c1290201489e35f82d0a40b09d4902522585b641ea911c27d05a14886064809aa43f030c057521d8cfa07042f751fba3f6160c3a1521b8cfa18f290cc0770279485e03e813ca42b030404d51fba42a47ea909c15b1c4947ee8fd9212a42b137c90752138b061d12908c2750561298e16f8a62a41f09d417082cea41b12a42bc520b8c8a4742904c5830a31481e0318268a40b0b7c901c1fd05a548061b8839ca3ff1ba439151fd81da116c00f813ca3f70b8437c82750e1e1c5c16682cf0c6a080c36a80ed02792fae8fd8beb0962310a8fdc4af0952306a8fcd127059947de3788722a3eb070c15b51f381ca04328f8c6b50c361342584c13f1da12bee584840515f547be03180faa3db09bc07882b9051947ae0c885baa3d319f437d83350bd1479e1b48612a3cb0b7439151e385ba47863378724a3bf) (ReplayFast.packedGroup 6 0x4bd606483c29f9f12c43748fcf0af14bce7188ead02ce3cba978c6a50d3618f2977c4c31e914bb61bd850f09e541863699060a5d718ec10082031df94ba6067910ea5cf19d425152e59f7648962a59224a5c7152c38f52e186ee108c8bd52df86f613ba41bc2db23fd16ae2d58836a5bb047c08652db8da6136c2748fb705a54b662618f12a5af156c39a52d5a0a63f42969d2af0d19456633185ab0bf24562968c6811f614b3e0bc8f42a0c313dc1c390609fab156c37b86811faa0b1c39a52cd88a2126a965c19b25254b2619a86fb093543d637890f4a58f13a47dc52c58bf61c0a80bc5af202d4b0e18285b89fa31c547e852c18a9a40ca95fc38107ed4af60f28260a577153488952b984da4ade37f82b0a56b4a3438147f78e061fdc2ed52b384e640c414852b18a5615e2957c7fd103d4ab616a8fc6a55748fc82352a98ffe1f9a953c39d254b1efc40052a386c60c72950c321209e151442087c107a54a7e38886f924814a763308643081a1a3294dc6fd0da94a662109098a52f4a2442052958a9a126a949c26f1fba0a2c09380faa523068c3298216903b1fec40e4d759aea20fa947c5fb0b714a363fd8828a3d71ffc8f5528b843e086c0cd81f9004d4a26406868e9f9f3f3c38f51bb8ca646ea8e6c71523994a1e7e18c76820f008400d8107249d408619d83372042486a073c0e901ce1b52942c0750182024c04a87a701524a0e1bb868524b94a0600e80c3037a02a293fc0c302e949f6939874ea45f048c917527b88c2036407a52798c4618bc1e043c7878e189c1df43bb87760ea431e527784f608041685275824a03ea3bfc77f0f5506ce2ec81b2865317640d983290f721e3280ac319062a194480a52738eb206c411080a8a4e318a431d83c28d2b0d9c222869f0d2a18f2937c3690c1e175430886470c1d49b63dc876c87ff118417a830887f30fe41ff526b8b3a05e2761c03f00763b0a3cac67b0e6909663ab879504b149a60698444a4cf0ecc2225265856a1112903c069240d498e00481b0a2171a0488552618c4618bc1e1525fa4be12c425789aea4bf26e425489c6a4bb19648ec47658f321d9292dc56d02f1496606e80faa4af1bf433f81c30bd5494e313863b042d493632b83b58dc21c6a15ac3a5076a18f2156c2b50d8e0ab2925c59f0889492600f8094a48f03ac36a4845908a3cba920c26d0da906260c481a8a47317240d452378b96184a91ac3e3067948c655e8ea0a45f122c086515f8b3e1332860c0df01f50a5e15082970da936962f286109b2f01dc04a4d89810604f26b3c1b50eb21dda696c6530c7a082c2e84abd82d23892051c279004d01c603880a2908b05a475047c58f1606da3d3c075018202aa3c3c6d10d860aca20dc079019a025220cc1e50351105683a921a87d7079c0d34313819e3fba005d09500a21dac3dc810500160c8a0dcc6770d12108c325837706260fac1fb83fd08361abc1ae84190e1e1c5438887410f4e0cc430181b9082a0c641e080750125105605282e6837307bc14c863906ee1f4c0dc82c31ffe030410d41b98e2a1c442b6863907160b1409582170352060417383c9044234fc20a87c30f0e06e469647a7884619dc325841b0d5e106438781ef05360fac36086cb093e18e435c837707ee0d741fe831307160f24344860f20d20cec1e085d5003e030404981a30f8a1e9c55e466b88a2127a20cc67708460ddc1f583fd0c96106431e824107ee106c35781ef108a0a7403f8d670cd6492a6b3c6770846192c1bb83eb07ee0ff420c863d00fe0a6c02387d3249e07d433b84230c960ddc1f583f707fa106c35781ef06ba106431e88450c1e359c120831305ce1cdc4f94d758ffa1c126b3c24106ee4932422c67708460ddc1f583fd0c96106431e824100fe0fdc20d86af06ba0cc43019241018202a2413c6d90dd21c1441788270ffe3eec2dc8615208d106e33b842306ee0fac1fe864b0832340a1f5c4190c96108c33b841b0d5e340c211867706ee0fec21186770c96106c357841907d61b3614e829921d90fae0f5873106ee21143a0870f0c7a08b4366923707d51b36033835704c208241e043eb86ee1cc4422874107d6494c91a43eb86ee0fac1de832f0631106e1bb864b084619dc0f786cd07f60d7492b842306ee19dc36683fb06ba1aa420c83350662178c2f286030835356605b8f109aaf02e4710441b88460ddc33b87310c96106c17387150c7a0b2418c83bd0b061d047e985648837108c1bb867707f6011c398864b0fa6092c0ff81fb0c72009c13c841b0daa116418c85650b060ef220dc4230c960ddc91987410b0648c220ac415009e106a366c67707e21b3414c88238dfa17ba366c04103de0a6c39884190846192c1bb87d30cee1b3220cc3770c96108c33b85af0b5a1b3c361841903de183c1ae8d7507ed106618984230c9619dc34486af0b5a16c41bb8d591b2e0f241bb82991ab2362420c85b30b5a07ac91d80cb0b5e0ddc6c483fd108a1cc402382990fa60e2c1e487411b4a208c037810f1ace35346b28d6b198600b40ea83510072355a6b3c6bb03d616bc1bb8d8907fa211439887411b4a032c023871b076e1f4c037810f0b6616b491d838b079200f46b38cd71b16367c6ae80b9005e0d340e490c09acf00f41bb87d303d6011c06583fd0e6216bc42287411b4a))) (q (q (ReplayFast.packedGroup 6 0x18402c871b0da20a7c9b4829900ea0b346b4430f8cae18d435d871b17d218ac2d685af0b662c149b5830f1f6a407491d93690d5e031c03a878187660252187c6570c6a1aec38d8be926d62c14695830f0d5a0ecc06682171b2e31cc141840fa6fa343a187c6570c6a1aec38d8be91a96073c01e936b00622c1439e86890c561abc69e81eb041a097c1a98d2926f6060c69b85b7032a1ddc3c087790eb21fb43cc81b50c02176469c8047081e365c98f838b19b60c3c9af9338881f011c69b802d0c6a1b442d682d11a1e4dfc037835b1a822cd425b84b10ea2103c187537f824e4df60a38cdaa6f716b42d893769a9b07540e78d4c9aa300bc0168d509b030d4c1a78d80a187060c8615375824e43029b5c6570c6a087435d871b17d231cc141936ea64f16b42d8831a97d304ac2ce817f019e032410d4b058cae1aec38d86c30c6a1b442d685b117d24dac10b821d03d6032c1349375024e4ddc993851507661d0c07d82e501ba0adc119862b0c660fec3688635059a16b46a58d391a5234dc65f8d3d0b6e0f3458253278cae1aec38d863526d608745f4821703d64dd409380cb264d4de600d80faa6ef0edc18d53758da216b42d886bb05224d74162812f02424dd41db831697cf2f9c5f653758d9e1aec36184a10da20a4466d8d3919e64ce46a0847515514dae5f486570d761c6c315863318e60a0c9b5859926de0ecc066843b012a01d420085190aba1d0a9b9c02b005e338a9b5cc7305064dac106936ea6e3031411b8268a6df336c9b6c15119494dae639828303ce00d45f486570d761c6c36786350da2086c9b59287008a0a6414f9369059a030403a8d69812a414c2898d68a50f16bc5eb8d4b1a7a34e46958d2f0bb21a2c943873105d634ca9b5c65718e60a0c5f486bb0e3616b42d885830a2a165418d8d78a6d318ac2d785b3038a0a648ee4d9d802a014c04a4cdd8c5618cc1fb8cdd19d935e636186cf093618ac31983f719b634f469c8d4126724d6c6a34be98cae1aec38d863517d235e46ce821726cf0a0c6394d9d8cae1aec38d8be91af2049c01980470c6a07ac1628283043a032c03782691b3a1454993d34b01f5367631a86c30c5616bc2d8874305ca1cd4993833f07e2093c14f8d9ca64f1b0c3158735065612543d38d9d9a6633cc0b38cbe97d3011c31a85af0b6216641ac833b24ce087410d803503ce034c9938be900dd35e632b8d9d0b5e16c46bc833906b60cfc35d871b0d861b3c9b3829b093e160c99e53679a660bac6974cc3807a00e4661533380ea02b2891c7a70495367636785af0b6235e419c835b0d7601b40338061067e011c32b871b0d8618ac31986350da21c3c134935d052208346ce9333224602ac03e9364a247093c16f829b093e27e4891533384660a7c891849f09be48226bccd790b66195c31a901d0b5e0714110829f1a96336c69e8cf306a600ac01d8111028e343c9998d2f03b202fc3458258a6671b4431a8657203a16cc2d78299059a071435d871b0c5618cc11989f907f935e602386570d761c6c31586330c6a1b446bc81eb2666160c28a851107fa031413480a7046e0254166813f26cb32949b0c14b1a1d4cce3a181eb0d861b4466d8151028e32946878031019601dc134905301ca0b9415b4d798cae1aec38d863504364d841f884851abe3d146a08d4b19b634f46978d2b197e046401580bf0d1600f49994d5f9abe35e40e58d6a9abf07640e78d5e890b0d6c24253618062011c361862b0c661b3c36883fd018201d482980950a2a144c9b053639a82351c2b98d3ca6c31d0c2518735053635a29afc12f06b613325ebcd470c6618ac1fb8d391a9634bc69e868b0b5e2f5c6954cdd8b5e33bc6738cdf19ba1a2c6728bd7879617645eb535d80d601b4162535b879611c45d35359823e05d2820c05b20814d5e0928100981f303c2f98c16a6ab2da45b285f516c51e8e23887a2a6a72b8456d93518be62b8a9a7c0df01fd4d362db8adaa6470d7c99a4c778b5a16bc0f7860f00d60b12639c5ad0b664c8a638cc7318e217ec63b4c738bea17e4639534b803602529a4c5b71a6d4d1e01f803b19fd4d162d685af0d4e18225f4c12107bd2f9e2d685af17d217d45f343df8d861b3c2d785b10942127c1ef8338a6870da430753418d861b442d785b3038a0b94158533f8d5e4cf63988742a65f350c9978d40a67716b42d981e9035144de3228307226d4ce669b84611a814cde292844d09a54cd62d685b106311e963d28756890b16bc2d8848506754cce1128258a6630eac1af8316a18f1b0c36890c6a65f15d469e531f80664c7a996c12702014cae0288799061d4ca62d685b11af70d8418c4d4f9a9e16dc6bd5267819a499a993c12f00de07ac0f38218a64b0714159532383ce06a286cc71d21b64362990cd911b4611d4685531f81be01dc829504180ca033c0649040a63b0dcc26a531b80ea025298cc3670d564c5e0698442a62b1b7c38d53138cc21ba482351bb8dc646ea3aac75509711e8e1a8857307960c8c3d18416a623194c2e7530f8246122c986c35b09914c2e17b83188f531ea43ee530987020ff2248c49109321b52983c18503494c160658092a607077c0f685eca60309ec10082cca5ff17540f485cea5fb194418885d4a5f7196410e52f982524042947c6d9251d4bde06580d30781) (ReplayFast.packedGroup 6 0x501e09b8026a80b0d2c22e838f0f531ea4184518d8e2a4632a01d36b2803031482453ff86b20ce29fed3fd1786150461853fd8a8e14f45e753fb824a05d29fcc6bd0e354c563279314a7ef40bc37093f58c521c6a9edd3db07794fce0ce818ea32f465c1e143bf877e0f0c328930aa7e31ffc2df53eba7d605c29f7c0c3227d4fb6228855b09dd4fae3b98842a7d3049407d90c101c613d29f3c01f0046115c09d84f4a7cb1afc15853e381924f8603b8092a7af13fc9eb53df8de612ac8ac53dd811e07e404353db8cb2024c1e353d98ce617a2827cfbb209d3fd619085f51fe94f5e2818c0689771f7425d53d58f8a1eda194c0ab01520f241108328a7a709e40775389866e4e2419d524781da491a9e8c6510ba14f3e105863c801b00340ca53cd8ed604129e5c18303614f2615a8094a78f0d6c03753c58b1e05da9e1c3af01294f062b68176a77f16140bc4781819a1e029dec69f0c25087e1f180aa842b0854314821ea4db04149368326a53700840e2827925354eee00d80928f531ea425c53b989be146a9dbc36306314ed61ae833aa767069498881a8a7630edc04a53af825e0da426453ad81920252150c6b705420a328edc26d23b54eae17b835706294ea637b855f26f94e9e061817ca74b039c08642a385460aa436a53a386b60cda9d0c075018202529cfc0dd02190a5614e82950da94e7603b883aa737037c9a853998022005c0375397801e00540375395a06203ea13fc28504fe1b529c9c06300ce13329c8c2f9062d4e3e01f82f522c14e3630581f3240d4e2e0f7860ea71319f42f5407980f201ec31e530783ba4c1a9c3c2f50bb20c929c2c12323e54e0e0608092a70300c4064806ea6ff0f741f4863ca4970d9492547b186860bd419183090f061ec29bec6810e69474e2af91d2a6e70bec18d43ed87da0fcc31e536b845e08ec31e4da580d201ac6d2523786c648da9b4c58502ed06d63c581b4a6c3019c0328319004a06a29afc48f01d204329a9c3ef223d4d4609480fa9fcb019c7f2534d838a0074054534183de079c2e8533b87e244fa3d9c7b3212a00141915339888610f432583c4a50f01fc11780ac9fd3034c7f45243805e0d3484a4287850e4cb28d6c6e10dbe06a2402c217043a032c04a47fb8ff62012878d01d104a0ac2839c07d20a5362e28c871a9b031a2c69e4c0b97d233ca5cbccdb0232350256dc5f918152b662f98b9695af16b42d78ad715b617e456c4d5d9b02362c1a58d9e9a9b35348788d5c97af1aa43044b058182490a41ac5131dd91dfe01a803104390c3e31a86d10b5a16cc35d821b042e4c7c8d640f38b5a16bc3bf8b0520e60c3c32b86bb17ae1c6c2ca8b050c6a1b443bf9041051a499c10e80cb221e34c466d81171a5216c42d68d7b1a6e352c41a85b7032e2abc26184cd0eee03cc23781230ece041467952678b5a16cc20c5041825213323bfc5ad0cae1aec38d8bd7061e18d436885b300ce01ac036877f2082086c10b80950352006c92cc0fb05194106036806b00ce16542d685b32102410491d936f194a03ec06f9360a08318d436886bb043a0a2c6cb9229081d1dfe5eb836506b60da41a0806d0b6216b432b86bb0e3635ec2ca830f0c661b442d9838b0782410414681a9210234dc69c8d2905ea352c41a85b7032e1dfc18550418b6216b432b86bb0e362f5c6bd863306ca0f042ca84c306b60da4036830f0c561b442d9922917d20a2c91d86af0d861b3c25286d1267a0ac261fc0bf016e332a5ebc30f0cae1aec38d86c30d9e16b42d785b30b622f5c820831900ce01ac036836306ae4964412831b0a2a0edc0bf8d311a82352c6958d3926de1c042ec8be9182e31e425084a9187d49662d885ad17ae0c6c2d885ad0cae1aec38d8bd7063201b418786c30c6a1b442d983b7043a06a4670cce1051946b614681a8a08318d42d685b126ee086a670c2b117d3047492c4bd7861e195c35d871b160a2f5c9358d411a6e1b442d685b30d7600bc1a68ce105160a340d0803524762fa42ce8f45819e35a6092817e97d316bc2d686091a62352c652811b03b61c040a58d0f01be03ec02a811d20a633cc03e803b197e02d45f44ce19ad216746709041235933866b4859d0e864d5c31a85ad0b6606a410e80cb02fe047c9a08ce09ad316bc2d686091a623d146a54ce18b5e16b43048ce11e8a352c2ce8d689e8b16b42d7870126a5353e9a88ae099c316b46708d7d08c2353c5574bd7960a0c3c2d785b30e7a1aa412e86ad04be096c0e28bd71ad305fc08f878697af16cc2d781c50b5a34c46a08d371a9634f47a28d2b023600bc0ed8701007a2f5c91d8ca5017a2fa684a8797057d2f5e36885ad0d7634a4145934c960b0c3c32b86bb0e3618d410d8b050f32167409280c902fd2c1632b8635042e086c18786bb0e3618ac31986d10b5a16bc2d985b1051a06a4149933b00da01940348be91ad22f5c19c8b050b06145498d83fc97af499c2c1859d17ad499e0bf92869ad316649334be98e7a2c160bf87999a620bbc697430f8cae1aec38d86350b5a16bc5f4830f1fe207bc304860f0d121aa4033834106d20d741b1935d0436085c14193730f3234f46978d411a72336c69580bf023200fc0e58259044208949218cbe8f331b3c18785af0b5a07bc30786bb0cae18249ae86350d52085c141821b00ce)) (q (ReplayFast.packedGroup 6 0x525416849fb85f20c6a4d1c655253125fe92c813312fe13e428a851113da27ec4ff89d9134616e636e86410bf6112c1838371299a16e24bfc97f24b1533695484d692ff25fc37083eb2866009418d89ed13460c1c2868f6b12da292aa65c3050779496693b94cb0a2a1c5c2ce897f04de4964168802303fa0c6c52589ed13460c1c78754cb92fe4fd613786e127ea0b42a61d4c31e293f16332868e8f4328d439f86df262a50cc27c85950a2216744b6826312da292c3d094ca92db0b7c7e247a1826639fc16f89fb13fe25b44ec89a30cca112c1b886431e26135c3f387eb101a1e84347870105e1532e4ec81351d991746a5085d10629417600f905ca9933b340a58dd89cff3c342ce94511cfd531e28181351db1105e02887c7082d53160338f6780d605d273fcf691cfe3c3422f85a31ecd530e73581491d9952de28181351dc1529e22f8ed6a9231bb425587069497292c4fd4ee59d0a3b940a28dee946b28d439c94a6946b28d4a5382d51f8a5242199c0470666009aa48c2d5292252da0f0c1e10389530606693e0a97f12ac7a354bd83ca5292a5dc59109dd456e31886350c76456aa5cc123021952de16b8a10a96b033c0ba51f58dfa47d2a59cf1f05da3c4aa3ad47509dd52c60428077078552be923813ca157019c8554a35946a529a5f0d3ab0b9e0d745324a6981a609aa29ccc6d17c214e46254a4b84ae25b251ac7390c9e1b7c16a93152866160c28885991f8a16b416a871514d2292c13a8fc7059e18c431d82031b12008c076924724561bf451a92ff07fa019c05450a78492429c12754ad84f6516c16954ab837a092a97fc31514cb4bfc30885ce94970b5c5324a3585ae297c52593df14691746a50806d06c61742534c2d714d117460d285d0a94f0b54a3282d50e7e529ca54cfc70c623ec2a53c73f05aa16442c485551f8a25ac13194a7295212ac78954a985ae2922a53c2d714cd5296062826aa7bf1b6c9ef54a3a5d6418416954a18baa4bfc0d2549f9012177aa4ec64b0cee0ddc88683f727064c2c1e0549b85b6150c391549986ee192c88693830785525e16d85430e49458e87a844d0a76458c41e5495a8b60faaa49c077013150ce28a9432a3d717ec36c8641252e4c4c128884123d6085a1f5c26f07d55246370930104de461416783eba4b2037c7ee83eb051949661379293034e01a40f39258a91f07bc1ae8612a2ff07d48bf548d8386518415b82af0046522e090810ca91307f4817548784ae4a5aa42d14d016201fc168548386f6192c856548186f613ca832c6d304e6419427b547f870e009aa3ec1c1031d51ee22b838509dd51e61bd904aa8ef066c0c754758d9e18f2a39c1f70c9a51b410d81910b7617c4a1184310872365aa38c6410bf61ffc406928f071e1a32a33d2970dd20bbca33546f8cee153c1fe546d8c9a51ae0fb8216a8d3516c93b54678bf635d498952978cc2190498985fb252d51960fb8fc6a8c707cc326863ca8c305ec92b945f86ba0cda3fac64d07021fd29f5c66f0a9602849f58726a577114495d545d84ea0b4220cc65925f6106410d545b803a008409e5459803a07d440254578bd217b41499416a19f10dc8674adb8bf62b6a310c6710c4149960669264882b16bc20a4001807600028e4c715239147e638a91f8a15b1c54856544d8c6e51323d4c34d0f514e3e1a1938e861f189418751598de64562919c655246534b62d68d2ca32714bc8c9513989fe44e2893c715224d0bfe02382fea8931b8ca24545580c6430294dd06d2535041e02e8106a54319b4950526f83de49ba963c4db258d43de36e90f681b7045406d408d817602329c3c34f270d476e2d691daa8a716440bc53e7870a4f9a1ffc34707fd49ee08a927a8367073c0d9519d8b1a46728a9c6eb22a540b62a7902ca873032ca1c53dd87ce44ba2e5c1e90b9548e60f49238a73f0df49ee411d823a4e7a91bc1e9246d474e37b91d2a47b072491e528f8c824a3a2d5c6690b55487637e921c80e302d4038523b83ca48ea6acc0b91ab1355e05f8d56a263153c89845dd8dde1772415c6ef105520960ef8824902b07dc40a48038066200a9e6c0c127994e0e03a9382a8a304948605287818a4a1a985c35726154cce06093328f2b1bd43ca519b8dc6466a8b5c35722d540de1ab9036a04700d4811544fa53e1be417d92b3004d513692380850285512e1708fc6a81f09cca0754498346466c1db92faa88f1c743a1544584b6477aa21d3ab0bd1510629f84d4a87f1104393543d814219c416e854b0e4e21043c887c10456187c1eb543b86d2133284ec17b0386427285dc1eb217550e60f2820d04d50a1e0938286a80b15d4a0253d1862a4f4418c543786a202fc3a75435819a026aa19c6550e350a1e143939481b711d406d8104a79b01d43d387b38d0a02a2005c68522ad000600587b300024f32a18c06d00ce09a2a17c03b022a1d4a8e1c1a52386069aa16c1cf0b6e06560c18194a85719dc1345129818a02b49439128a85307fc1229128a84f031c1f3913ea84b189c1fe45cb8b9606a2a11c64d0d5d508606593e0a83f03148ab541d8c6218ec200541b819a0ecc6cb5419848218f2a0bc6230c62085aa0ac2f90629504e06380ac9fd307b47f45411810a020c31e53c3819a4f0aa07c271004d503633b83772817192c31e54099dfa) (q (ReplayFast.packedGroup 6 0xae4157515984e24562a6bc67b0dea17aaa3bc1f1101d39fe340920295cf1e4c573873915011e6e280879a95cf1ce43c98ae71cfe2d5439d82630e72537c5a84e7f8f2639fc57352918aae4df28acc1f528ed39fe39d873916aa2d44a6f87390e762d445aa82510e2239fc9038a250cca52d437c94d70cb245649488b31026a531c6878ed10b061cbc6818edb0a822c34901c3772405456636d8711027e154495d94dd164a19ec34084ab1696456458654b78b223b42573c79315ce52dc39c91cf0b0616442a894c7166150661bb94192405537e17286f904da473c2ab8555161a523459293df169552de5738793027e15448e7544f878e0d5c1df51cf8d060b947d84ae78f26537c3c98ae70e72289439c8b550e721cec5a8866504ae1ce4a278b312522473aa27d4b7026a167476652918aa24bb28e7c89f113a1c448e785ad0dc6466c0d1929103f207d4a274ae78f261ce4a6f8ae716a9537e39c899095cf1e4c39c873b16a21e4c5735051803e008c09d4ae7827e154439d87390e222894828866515ce1cac39794dd29af473c8edd19b2376476c17d94d6a9bb04fc32c850f06f6444ca3a80ed03f204eaa6dc3610b4d473e8e78afca9b3466c8dd94d786c60c528e7c81d168541465a882571449401e2108ff386ee0f0a0a1d247028539fe16b8a24992b1b8c8e74ba385d63cb240ec30710391e7e32590068f2725b43c9873b0e7a1e7c5764a018df643b23cfc7930e761cf43cf925114011e7e3c9873b0e7a1e7c5004b9f80d2018c130479f8f261cec39e8a6b0f3e2e7c34c86a304de25544a89185229232345d194830e761cf4637825f22ae1ab435486990d4629ac64a85830b3a44345f180a10a8238c264ad45b229252c409e80e501be0a24146820d0d6e0f1c159930b0bd220925d1d18503ee04cc4aa8951174a515c322819b174631bc83190ac973f1e4c39d873d1936280413786db12aa1c540fb864d229251b410d8c8d03420c3c5cf940d17c619c473f8c6f28f24aec3398c4d192a112425585471fe939fe8c282d50266112c281837309ae1fac3ba80a10a8205c25cfc089032232340998ba52742365c2868645060e019c21c80c9174616fc5cf8c6f10021394a3787bf17c60dbc1ce479f8f261cf439d879f230a2802573c2d71cfd1e7e3c9873b0e7a1e7c500478f9e2e3b340af8e9c845308a491787e30f1d1e7e16a82b90f261cec39e8c9b1fe6160c2c8829d20a2494432681f712aa254438a946d0436066c142879f00ee31bc2818ae69fe71e4c39d873d05aa0ae464d829d05360b0c7f9905184a21aa417891bb0d9a1e746468c950ffa454a7f9c73b0e7a494432681f712aa254438a946d04363fcc0cd82850f3e01dc637813d0a06491c6a38d430a7a16549278c4c946b066c10e4793946a41443c94e279c4e05a475154d59d5205a471654d39e9a117c7a454d1872a107aa67d255056153367178eab02d23d329f8cf231d3e05a4711505185c241429b0ce5b1cf205a470252899bce36b40b48dc8a4a307dc13782d0a0a35194828522f889615041b984d8a11b198c84650518e72483c828825112d60b8c0fe90870d0652242c18591049a4d3c9c19104a0a30b84828520388420ff2828c96d241e098c73f501d83fa4142799d2eb20c20b42787c6810945321664b8c850bea3242770c5fb1925322e16986310c761cd436284f6990f0b841698c6d8c62128a62ece811dc205146f643b9874e0ee431e47a185c6480a3c9ca350f421e4c39f4ba38a0206440d18a9519192e7e6468ba5063a4d825c9c3071e652b9e09e8d43248d2a5636e8307299a1e6a3cfc715027204dc829802708ae09fa3cdc44b1e1d1e4e0fb86570efe1e4c64c86db0f3613e428a8511173e31a4225837115ce09bc1688feb026606440d184d7190e1f9c183864527e11e6e9268ae68f2703cc32b87930dc24934a1984f90a2225b40fb826f05a2515c0d1879f032204cc8c28715152a430414682b9053a3f449238447027a01dc10d82510f351e7e36d86dd19151e6e3cd8c8b18da2e8c320830706e2533a3cdc2f10f3e1e6c3ff87e3172619042fd85ba972731745c98f0f86e2135a54ac063240e365c10d479392da1e4a508c07901291e4e0fb86570efe03cc50884f90a2a1c5c2888a5f0266515c787825103ca09a4033805328b641740d4831525fe173c2f88a9515961bf47e8864306e2112c18084d70f261f9c32e92889e1f07dca2b8715043601dc6cb806700ca516c82e813d0352491c37e92fe94bf07dca2e4a119422481c84f81f70cae1c6c35f82d10d6e4c5452f8f0f043a032c03b8269203a0acc072810d15bb4aec09e4a5f83ee195c38d86bf262a481c84f82d115ba190412886b724a22bac2fd945703220a4c0f281a90b760acc134802128d21eb4086806701a6033c40f854d0c26169c347922f0cbe19942f68a5ea8af201403b821ca6c30c1c2868f329e1f0794a1c826926c2034c1e3481d8c8217ec40e928e8b7314042dc481d903a1a3a508cf0f04ae2842787d31503ee195c38d86bf05a22b7410d807720b21af435b80f31e1e0244a68837b222644c4a3c858d0d0e4f6c985923728ad5346149945b027a06a407281e705653c3e04a936101923c3c1838a94a99f135ca66d2a90b7d1e863d0873e92ff032c04d47a18f4225fc4b68262a4b3) (ReplayFast.packedGroup 6 0x47248e6866f0266555c82382b9107e1ff49f58707178a129c0dc4a55aaa64f7c1788c7d15aa249c49482750e1e1bfc370912712da29540bc89e301e650342b3946317a6521483c5557a8b625b413a919f17d2037c86082b3027a01a483681c50ce65042aaac6890e85554e1788b3f2aa31ba4593954f8a86526c281954d826a552e22091d4aa8b140c8ea553b967e0b6450e5463a8c6152c2a18bc4a8c7314c2a08bd2a11719e4845543b8cf2518a9efc2f10e814a96084943a9487127c24e86cb0d9e115422980472549248e388868321150bc6178837b124654ecaa287450a264fb4261817927be290c2558a7715ce21441318f12948705e458f8a4305c22b9c12b82d704c63c329efc37b0a264fb44b691cf0aba4f9ca8a93deaa8f50445a95545aa76248c56755418dbe17529efcb1f16064f7c59b553b85e2248c3a295398a26549632a83b4aa2b473c2ae9460986f1c44341900885e3248c38e82f092471cdc56981790e6e19d449184c3186e12ac6a08b3d2a2a51e44f055158a3631449eb8f46a98f108ca8a49238e6e249449186750dee2cf4a63837b0ab6114439a948309ed531e13786f702f21cdc49289230c9619d4388851b18a24f5ca638d4328b65044892813d231a039406f86e31cee0544a9389e11bca4614a9287a70e62533285ec103217952662119498a673180c35752a5a54a18f23e9c061006e00c402d93390fa554de32584231fe55496211855f2a294b6621183770781246e081891a9ffb0d7c18e42f185e2214c7fe954112e53ff6aa08ae714e93386225953c98670b5c7fe8f0c90a70bc42dc953a90a3095c4b142f18b721d1489a865505e2550442888531659246e15c902a90a71d14a9289d290a3550425887450caa142448d88512a562612428c7450962142448d82630df21b844c2885310a225841708257239a05e496c491b84da1be4370871101e6549448d929f1652111c3e5491d85160a1c148491b992a0a1c8a44143a822050a178c5b90e8a44d432a82f1164e54944e642f18b721d1437091350caa0bc459c826f12360ae4aa3491b8a06246c48e86f92a720b8425591cd18650bc62dc87450dc244d4388953705e20ae4aa595450df209b4670828d05ca05e409f81351d9a343c9039394aa970ae43a286e104de551e37c82e119c10bc62dc8745226a54dc370871105e212acaa39545163e1bdc1368179027e04d47678ecd1a1e0a1c1488e61287255260a88dceaa8f12ac3a286e10caa09bca9286f905c2512c90790cd260218d410183eb253e54b489289c0aa4b1b8438880f3230a4944395872f0f3b5044a5742f18a06112c37086550e221be413687cb2a725494aa28b350f3a16b413682f105aa261c6708287192954e6170920f230a52a498081330a4654e41f555458caa1c441288257130e287407986832a8707cc1dd821aaa6f54dc3a255258db61ff4a9287090bf62cd2a9cd5250fca475289ac5b90e8a54e4a9d9541158e14645459135262a2b12aa0c44b2a7f12c4a9ec52b227154ee4ba8ae714ed54e62dc95388e8f13ec3a391d4aa731d1428c9259249a26143a285192a6f49640bc813f298d496698a924d0dc209bc38d862924b154d64f385f513dd549e1719150a3b313eca9351338cf617a27e2c65701e64762414c2571f891f2e36d85fb0c821f2c38482b9051644cc14647cb905e20a43ff87cb0b7611a40c880f1052154ce1b0831caa6320343f9469184ae1a4289ac50709621b6ca7285fb226a1ffc35a882f0e0554be23f84c28d231994348552d806e00d42ea513381e2064423491330b7554ae1719488a26b1b6c183913529c946669258365233154a60619048aa4f149c88455258db61f343fe87090e0e17c435a90c50b9d43de22590f6a2ab4d748aa510385ae440aa59d4b31e5509260fe867904b6446c879871305be48141248139026e06f4829906328c5548e218864b0a1e54861bd83c2aa3f1f34232551d82161154077550789564134a838464aa2b0ddc33b864b07ee443498595150781546e37f9126aa334e0c1fd55178d7616b41f55515811e0244054551380f20262832c27120c95446a0786d4aa1f0e04279550d84a20862a85c65107810c2e2db830aaa1305146f252d5826e13a496a45c58b8a196aa83c5f1060a173aa82c15b1cad540e2288fcd0b2a4b223c4c045008e17ba3b5c1b10f121daaa80c06d038953fe09984d2a9fb061415954fb830a0712a7cc6f7259953de1709184a9eb194c2e954f3805e00a41cf4a7b968246ec53d54f1805600bc23554ef942a28648f48a1e990f09d46434b5785c252a2573c1f728951e4e0ce83188b731e4c57385b916ad53b681880fea9d70e042a784f2a54b07fc0fd802696a7491c09d45b995ce1e4c2dc8b52a4034a9490054e988a21b52900c501240104c6260813096a72d6439e8b52a09b1b6c82654918db652428dec4492379539e34283810c795396183928ea9c70c641e354e1829a3762a47c6fd03860aca9a0d257291e05ea826c6ed2099264e03580690c2516e657387930b72264a7e0c29d050d16e657387930b722a0a5a2c6410bf61a3257fc4070d1916e657386890e7e195c38787930dc24934a19851115fe2ccc7e08b45026a16e27e0c26d233646ec8ed914926821bf47e054df8346536400f8804a61f4c3c1fc54dd835e))))) (q (q (q (ReplayFast.packedGroup 6 0x55e62848578aaef103454255538e1e554aabac66d0a663f3aab7c38307f9472eab7853f239515de2578576aae715246175571866a1292ab7c66d0a7e1c9aab6c66d0a8a1c9aab3c66f2acd55ae0f9824aaad34e84125420fa0a20ce2103c207041e18f2ab3c66d146547162a991c48623194482f8311004d55962fc882a86230c441de51ed8db647b2ab1c1f704c1558628c9258aaaf504489251d186ee4742aa9c6851f89554609a854323a9471e2d791c6aa9f1b6caa7554b8db60c1c9d6553b8ce611e2a8fc5030a8604d4aa5871eaa2f07ac812550784de0a4406f9292a9f30cbc18151c788a2471aa54c37b0a2645bca4fc6bd09dd45ce010813a87a70dbc346917307a5362e32486df1b151f66a4f87d8a93b114427b903306f61482a48c7a7284e0f0aa3fc38128754f7e2ad94f8a75b17ec95a928e84fb4d3c07f827d059d452e36d914aa6e717e42ed52e38dd2424a220c821088243d28e6c6e123994b56211949ca3db1124a8351db80ee4eb28e8c6770846441498583bca2df19549ef506b8ce61bf423c501f88a248aa59fd41102752cf6953862f27d92cd6a0083fa8ce319c41b7906a963f3f342ac8ad5a98e1482567c63104352b3632385ce95771b4c051838509ed2a76a3d947f09dd2a3633692e28bbb17d42ee4a53a3d245bc9644a078c9a086a2efc6670bbd214e1bd93ec88f31bb425584490fae1ff423c917320991f2e06180aa88d3077c13242f190a6294c23481f70f962a7456782f115761bb413a82d10266519416a896d01e62b54503955685e3214c5678a5308a21bfcaa982f0940f1fd43a142f1953a2b3c529846903ee0bc432b827505a2515c0c8896d0f961b6c5468ad5140e2b343748a5521fe482a4c3c98715192b3e3a08a9d88d22b9c529c7cb14ed278e2ad91ce814709dc051499b81e6195c38981f329ce19e412d8fc52236085c10d899b0526448a4cdc0f30cae1c4c36f819d0daa09e44cd49dd93f64dcc27b47cb88d2214c38982f104da1f2c4ee86e10cae03cc926874313c607dc8c29251210604dc27184e5203e0a5434c828d043651546cb49e385e211a44ee885313c61f2c3a1924d09f203ccaaf86db166a2bdc18391d12a761b6c59f8b1f143a1ba433784490956411ca8f883e93c709b4a6c9149192a008c16180fa93bb1d043e5c26d08d2214c38982f10df2476c4ee94f714a61b8492689e309f2111c39b8b3516722c7c25587ca94a711a4a7b8b3c93bb11a4429845113ba278e079955093bb214c2ad91cf05e214844ee8fcd27da40cc1c3914d15ee04ec08581790a1a53324e0c0c722ad266e31d8385070e1dfc0134987959e101c54e407b8132524c03d84f492eb1bdc36a496386be0fda42bca530e692156228855b09ed11a64c3885305e21b6c4b689e12a2e266c42a885712c627042868975089212ac37686e125aa278c33782d9208e20fc3e687fd08d247b4a4852d584ea420c90782e10df24b54a54551792ea09d4aaf85b30c6a545c16849dd85c22772aafc71308a21bfcaad555d806a00cc148555b8dc24902aa8c6e1253d546634192a6a5af15749be52a78dee4b5a529c6750e8927762ad8745139b19d47d8485393ba27340fb92a710a61ba413a82d1026654641788a53139a2b0c5e9c5192499295616c8a54939b273495388530dd22f4aa8cd49b0a86552a953c50305e214345be4d8b8ce64a9a429cd8b10a62b526c5ca5305e21b844298d8aa8ef1bec8e45097a12e1c6a429c85314a72b4ca3b89dd05aa522416b8a52a8ef1d0417890d30a2e277417081791e592776aa889dca25b1ef43ff85a90c8a51dc8965443a62643fca7252a78c06510c2e751d18c8a0c1c324870f0cf2096c7e281f306da494c10d819101124a9c8e84d8b8e8619246c554958e3a1d02613c549184d277659f8b3d10a71cdc429485190a227729efc5130e3541e633b84230d5d295633790468fa71bf487642f18fa64f7c52a9519292a2aec255844902f21ba426182f105b61524391883f0fae11e418f907906f6144c6a08f490e8615a433b87f522095256a8c86e914aa4f7c3e984c305e20b6c55d844909561524391883f02f21f5c23c8f2b063e1d0ca4a82e6aa3329541788ad494ab4f7c32a87d309860bc4370817914aa1ba438d84f90a261594a8c95598a9254e62558f48aa332f4c613549585e205e438784c30cf255441bd85131f8a44142b48f48a20b108ca8c953694ab4f7c0bc86e10caa1f4c26182f1187212ac38d85130aca314c29e8f48920b07740e247d3a92a0b6c17887430dfe241422893df14aa0dec28984f5026e04e4a4a86e92a7204cc7e686550fa61c4c8829557953a4fac50355538b5a1b7c7e8510584ea0b7c84590cd20a52956482845106f64f7c28994950dd254e427a8fcd05e225d4079910514aa1d0a882d34f02f21bfc1739105011e04ec07280eb05620adc8aa81af09420c7c581943d143954e6482953927bd553e2fd928f08ba1c0aa4ac2f1120a11441bd86ff27be144c27784f5124e24a459f813925aa1b8456a4a558e2619e4804490585e2555452a89050dd241e6aa78ac2949b1ba4aa749058dd2554c9ef86550e1e0bc436d86e10e86293416a89050caa1b8438d84f917a7150caa6949a949b09d437f9185219a0b3ca4a952d239924164b686e904ea1bfc4838905149a) (ReplayFast.packedGroup 6 0xc1c38585a9160e202c87b87e70fca1ffc3de880f0f9a43241ce83990cce11ac0ea8353017a04642ff43a58dc20b7c124d18513f9022637089fd27ce1b843ec8a6704b61ae435d943b0cf21934610824918d6112c30f861903e2246c36b8217043606440448949174250341d28bdf284614fc28185f109a24aa42dd4949860e480490547d98dc22d54928813318420924635844b0c3e150c26c87e91086478a124c1f10dc225244a693e70d762d5416d89fd0c9a1fd48c2925104922f7c0998a6727d61bbc64986730f3e303a3cbc77d0f2d11f63ec847c90374b9440d549589523122967c71d259d4f9e37093e7287f1c7439f51658cfa1b8c35e86b70aa64b2419a84bf22c94fb6330872498f731ec60d53e78dc2466461052ff8a42570263dc5b918f54b3e370873ea3b3568c61151998b721d128c8c6790f3d294e36b86bd14a535d61c084f6991b0d740f4861298b70dec27b4c1587821482608c54f2611303e16490ad28ae066c8314c0d8a1e520c7eb4bd58dc2568a5a6c56d0e812d26015802f08d92d1e2dc82f095ab192c8454a598a1e3f5a526c6e10e81287e29b8a1e92371b8c3708b430dc21b8c48d8c8d149a1afca934a4d8dc61b844f586e10dc629348c28b42949b1b843718a4d0e8a246c646873114b249445a14a598dc21b8c6448c11149a0bc452c8b471236323425881330e8e316c56a8bd5229a028471891a91ca92b5637186e10d7a2b54ae04b478dc61b8448d8c8d1912304452682f10a4614ac298853518b630f45ea8745239e2c7e7e68521163e4b52595d4830a41246e3708a4d292911ee36b86b70fae1ff423d891b0e0d293637086e3149a2d0a590c0c30151293637086e316561b843718c89164232346088a4d18b60b6c37489eb230a2d1c5ea93eb05be29625a3c6e10d761fd439f4b418cda14fc38f48218a7650fc4104b3792da2962595c13324a227aa590c6e10dc61fcc608457f908220fc3ff87fd0afd2c5e3748d7525c52be66068c1b0bea305253dcadb181d262e35e86b70aa213bc31787348fe71c742dc47a58bf217cc64445ff8f4a17fa232cb4b23222cdc39e84648aff1ba4aa744658fe62d345a386610afe2c5c2328af913162cac40587e91086525a4c5d191166e2d2c28893e7168e119457c898b0fe62d342bf8b1716921ba49718841107e1ffc3e687fd29ca2d0432786df25fe56e4033806b164205d42a68f4c88cb262c3f98b4d0cc2464459b857f16962c5c5a486e925c6547c41f8b2b25762c8422484ab08c9262e8c88b370fe62d342bf8b170a0614345958af925762d2459086db0dd212ac9718841107e1ffc3fe87032a9e17c453d898aa3232d2458b85090fe62d343748b17096215fc50fc2db23211fce2bf8b4b162e1fcc5908449143e2cdc2548737168e2d24376919915f2141c2bc84650fe1466650f8b3716961fcc261919916562c8458b84a90a2605e42848f46a3331fcc5908b17143e2cdc25484490afe44e2583c80b2552482a50fc73916951fce5a587390fe615fc5a58b37143e2cac2ad88530e6e2be421d8b47081a4b3a50fc7f3160e2c5c8ec90850fde2c5c27d8b4909624ac23f9c57f16962c5c39c8b37169212c43f98b2b089644e23f9cb4b0e722cdc58b8b4909621cdc5a3855f0afe214c57c8179081a3d248cc8f428aff2d2c58b95cd169a56d439b8b37168e2d2429585350a6212c45958b0716420e049f68853275213e457c8643081a15fc3f9880d0d22287aae6c5370a92152c2a18b3716422c1cad78b2aab9714ac8eb55c98d020fdaae3c661292d44f603e913cab8b0d6c19d520d8a624832ae1c257211957061c0855d09dd56fe06f95bd80fa04ea50fc2e5143d56ee09a8eda9fb710142968fdaab7312ac96291ed168156de374871eab1307eca7344658db61f343fe8465258a1c0c1829589168156d62dc8b16ab671abc3248740ab630cd45f055af88a244c2861c1c9218550ae0629401285602baad6c361006e010406290baab57049480855a98132026ca49897f2442006c03180fd2985122624483f8ab4f032c13555a58c961abc2188740ab4716e43a055a186ee108c1de559f8132524c10182d0ab3b006c03180fcab3707dc07986490e2a4164402821d2b331a6403c519583fa465298ed3792609149e27f8527263955a633c81f304b655a410d508b8e2a422aaadc70f2ab50c2e1a7830aaa2b278ca8a50098e264022a56c2012959539e38994e68f3f1c4c3cf546f885251baa43c2d9290d041e02a8106a673191c99c556d8de255b28e3c713238d482e36e920a8bbf1bbc2ef52d98c964b627e2c70f1f89432636e90c8a8fb09dca3e52e98b464ba293ec03d24f9416e38a905a8653073c194559780ca184aacaca4914ba0c8451955939e9a39e40a98de6a2671bd489955918a1a2de2ac7c551222556362818c6eab171f343fe91ecaa5b193ca9648538a26214a946c5f522964a3487355038a9a540a957c6410bf64b14957958aa5a7197c2fc92d2ab17198c205868caa87192433c870f01e6493412d9542ab1317c48a152d3a5a6439a846c64321192d16331840b168955c637d9570ab0f0bdc18b5585895e2fbaac1c67707f556062979176aaff47a463153398ce64ce2961c6af077a17c4961474b8cee1d2aabec3810a9e13daabdcf2d02ae3772962c6d92589)) (q (ReplayFast.packedGroup 6 0x452a0b9c4b105e105bea389162820705bc0b981032a9a2d2a0b7d2cf049218642bf86e102de25b4527457f849205cc044862102060bc4374891b0dc21b5c35f86bd0d6e210441f87ff10121f343fe857f0b7a187c33885f50cce454c2ed85dd209a0ae40d78b79055e143c0b782df1f965652338cb991882192c218850f06f612ac22490c50779187e183914b237a31022dec57f10821ffc044862102060bc4124891b0dc24aec2de914b02de25b452e45bd84921b845cc816f100e0b7c516457f8112188408182f1049221043ff86730d6e20fca9d85bd0d7a05cc48d86e30afe0c1c86485f121da17a4985861f0a9a3e742ca8f99093e1c0414f8f768c3f1adc0448103107e54ec12486e102de19c22dec6e10d764aeca3c89c88aff0924370816f12da28b2124c6890112040c374891b0dc21adc598824905b62bf430f872284930224310810305e2143c583416f8afe19340fb866f10821ffc0b9808902061c2c48d86e10d721adc0b78249170a452c864912d18c617c41b6867321da179c2f442498dc207dc9288133230a0b5404486e90d761ae4a0693eb179905be9288133230a0b544218773107e1ff442088090112246c35f86b70492454c2ee82b9035e05ba124c6bb0fea022408192510266461416a88410ffe1ba448d86e1049251e433993eb17b1092632681f70efe49448c282490322482c4598b990ce6303a2bfc83f0112188408182f10dd2246c37086b713ae15fc2f885f513e654ec4e49503140226b22bfc83f0ffa21043ff90c9209a268495d89c882e70224310810305e21ba448d86e10d7a13e42bf85bd16a22d34633850d1f962e745ee92bb14b20b6c5468c45026620fc0b993eb14c516f627c80890c42040c17886e914a616f438f85030dc21af44b6866f2ace3f2c52745bd907e1ff442088090ffe022408186e912361b5c35f86b7181a17d48a985dd0e060ae40d7845d056616f45f4819105113036081850d169a294c41f80890c420bc437486e10d6e30345c28c6305b625b4a9d8a4f185e47144eb8bcd19373fd49284c0d8d7a0224310810305e213e47e5850d0fae294c37486e10d6e0b6c6068c9b02e6457416f953b17322f64aca8a591feb04cc9f54c9b81121ba437086bd16f22f0452c896d02664fac5244c0d8d7a3f2c04486e90dc24aec9608b5d026625b49f58a2c969b140c0814a5389f2040c3708a5315fa2c1c2818b3096970224374949a960f1b84044862102060bc4374891b0d7a1adc7e592bb161a2c943368a8d095611247fa883f2a762d2a529c6e112360224081857f09f2188417886e90d7a1adc2808b311f962c34546861f908220fc3ff914b219217c430f457f8afe4b8a526c32f07ed201e8548807107d28063398a010bd21e460d7879091cb1af435b9294900f1ff4403808912361afc35b85dd29ba454a416c55314a5203e1c0946e82e70224255844908f5040e08186e11635040e370891b011205cc40781f7230a0b544168c1d09f2188408180890dd2461416a8723107a1f8c41f87fd10821ffc3269251026607dc3708c0712361b5c35d86b9071610c4a068bb111ca51b40c88a4d0c2e2c1ca3c86af17f617c426c87030e0a16f4226844f02361ea2583c62f0ce60ef460c83050bea16f2526d46d032210c432694730c5e532c2df48e584b64fac51f4103901e1b8448d808902e607dc8c282d5105a3074326925111ca238c0818c190ce6303c744482da5c619848f588410cb251c45b5480f8dc226ea081c61910861dcc41f87fd1082202408141738dc21884603808912361864420883f107a210c40487fd0fc61dcc4b68a3f290e30740818c190ce626ec37088e511c61af435d918524a21934099901906da13545fd8c0d181d040e3708089123625b451f9487183a0b6c47288e30d7e1aec35c86b70bba454c0d782b90566040c4dd925103ee19348ac813301ca1d2c0b980a117611f9e37492e3247e4b123ecc71d14991e4618f943c8ce3495c52446218dc21c745a6461f8dd211945a8867308f217ac2f49257164a06bc18f8a2523d250f45864619906e0222235c13f1b2e07dc10d43a58196365a1cec3352ae245ec90e810b20e90a160fb82498c9a515c92840898dc202245aa422ba98e4b52044c6e10112326c1708248845314ac76d40898dc20e9453382d90dc227f437083a514ce11ac5ef80a127ce1b5c48d8689128e252c6108089073a31ac2a183991742192c5aa866f0d7e1adc0fb9251026648bc11487e70fd609443c88775042e08ac0b98285217911ae9f386e10dae246c344894712963084044839d18d6150c1cc8ba116aa1aec33b906f13f90e7648d86e10c3e2d541d2808927ce1aec2358c4917421914533870b0b520e743fc8fbb0ce218645ef439d97421914533866f0e1630842d490c90be20e745ef836f0c42152c40781af108228044168c9288d71b8448d861f174219145aa83a514ce19bc044870b0b521bc42a491e51082203c1b7846b17bd187e3708b5518424f9c37186bb0c96187c3fa92d523a2153c2ac84f918fe464c624461f8dc22f7c3708b5527ce1aec30f86ef192619cca3c89fc8c3f1b841d28a6716aa4fac099925113f918668f187210a9214dc6498c492a0631fa2ffc84123c50e9637083a516a911ae37093e70d760e763fa89fc87330dc4280844b0c8a) (q (ReplayFast.packedGroup 6 0x412c5e8836d239511e638994e8889305cc64084a918950af686d90d68577022448e4285a04617bc64685ea84570224137955d0e05040e1bd845a8113022437081032332209a044c089057a209c11586050e760bc429284ab089244e2115c2bb09660224413860502061b8435e822b050a57045a3856d0a410a161158089104e0af425586ed12361b8436b828517b22d742fa92b522950a160448827057a12ac376860512361b8435b867b050a552c5ee873b05e2141c30c422b8112209c15e86050d7a1adcac782f1045619ec23c422b857a022441386050d7a563c17886e112361aec371822b08f62f62115d58f0aba1d141158c3725a912ce30284b30cf6022441382bd02061adc2dc82f108f314c423c44b38dc2318c15e84b30112209c178891b08f717d43fd42bb8112209c15e86050dc223344d682f108f60aea2becf2b0a5b38b40b38ea888f7278c15e8089104e0bc4296846f09861b5c48d84ab0ce20f2422486ed0c0a1b8c35e81790e6211ec3f88fdb0af215f448a84f90806192c1bd84f5077a52449858e2d079a3cda4f1c2bd0112209c178852d08de130c25591a6857714b423783c90ac6473c52780a1057526b6302873b119b02244138103168e1b5c48d8089104e0af425583c90dda181437086b70a5a4abc466867b08f311e43f889a18a12483248ac6e1050a2e62466cc910ce22f723fbc5092b951ae60c18d672479176e01e90c2896712cc41342bd8112209c2ed88270c0a022437086b70ada12c446682bd0d72130c48a8a49185e4b5c16b8bc11e56028490f87f6922b181434188cd057a1ae4044882712361b8435f86bb0d6e30bc96b948d18821bac9468b792012272235cc089104e12c4302891b0dc2245435c91cf13c6148c63186eb0bea439c41887492af11ae62b686e10e8a245430293a90112209c258856d12361b8435d86b90cea4a9c5278bcd18c60b5c05086eb0fee4a348c380b1170a0204a0549158c0a4ea40448827096215b437086bf0d6e19ec3ca909d254e293c5e680a105ae1fdc05780c327263caa3fbce472352389215ec60505ca0b843fb856d0dc2181439885350792022441384b1057a028451247f7919a181417282e10ada1b8c37087310e8a1fdc48a822b16f22c7c5c249158dc22c323fbc56d0dc21814398872f119a0b94044882712361b8c36b86bd0d6e0e2c18387f70be217d448a8bd9178244cc2f5930b054a127c9c991a9015e389c79a4915a5fe55fc617422b84561d12466c827089654fc04448b38fde15e215dc46f095e130c15d48278dc2209c58d46718dda0c843348670905b0b2497547038e064942415c52b1e99209e30286e129ee26ea302c60502061b84612481d8dda42c230fc6630c3d201e32694448ff7142482691a324191fde86487ff105e12c428390e70d6a44da3ecc18704091f561bd850f07791c0e60791848c4318ec1de46198a621f52303c5b9184918160818bd48bbb14d45e745db85e212ce08185b8857b0aec9c991a9015e38c215dcf49243e3952142c1030dc22dac2dc86e101120a145b5817305e233845c2428581121b845b586b702062e9433d85b902e60bc414286bd0a4257045ae85350af21fc423c8b790ab63efa142c1030dc22dac0448509168d040e081854b0c32176c044891b0dc217741428b0d07020af415d944305ba289215dc6e1050a0aec5a842bd8206148c35e861909de201c04485db0a6e0bc435b868523021af408185230c32201c3ec82850bba176c044891b063e11948a587fb0fed0aee40382850bb6246c2ee83070206148c30c86bd011214dc17891130a961c7437186e105b60aec58683812afa40b4a37831d0c410aee48d80890bb60b6c2ee82490d12201c18381030a46186435e853705e2444c2a586e90dc61b8436b86bf0442207446588cd1192233c5ec9257038617c495186050c0e432441387ff05720af415d882f291e1c0c08484b3219e01bc059841d0eae1f147b0481d923602242ed82db0bba092440382850206148c30c86bd0fb21192403c285020615243708b248c430b9c8ab80c31e4d0a1608180890a961ba4370828514aa188404482db0d7a1b8408185230c32152c48d85db0bba09242a486d7103a201c35d87f510550a1635e86e10206148c30c854b123602242ed85dd05b609242a486d7103a201c29b82f1222621043ff920b03220a144d6882b93e61f644e445dd8206148c30c86bd0112176c29b82f12226152c2a486e116ba2de43ec8b9905b6177240ec3070dd219842fd928f103a1fe43ff8fbb105e411c1768704900f31145ee87d91921092612487208fef17d441547d9aa0647a4ab892a52591177608185230112246c2fa85dc8c33040c2a186188bbb1ba436b86bd0d6e177230cc1030a460224374891b0dc21b5c35e86b7222e244c48a85490a960b6c6178bcd0fb2186463147d98d7a4594214839c8ce317d43fb462192da28ca30fc5fb15fd176e2ed87d88c3317d42eed2450e420c7c41f849b0ffa45b22edc5db0112040c291891b0dc21af435b85430a92152c16d8bfb17de2ec47e583812a061a1460c85f5248a0c7c8c045db8112040c29186e912361b8451f948714aa0b6460e883f0ffa150c2a4854b17f62fbc5d88381105a10a433b83f718320c7c2fa92448b7b167c2d18f428aff42148ba4249a1fe) (ReplayFast.packedGroup 6 0x16bc81b8cdb0bee34f46a386330d9e13bc6a181530ae232945e294db266934de0218d36978b1b0c3678bc51186129469bc0e5096517de2d685b106be34cc18b8d43075e17da000ccab26460002632ccdb1a8617de0a98ca48003514c6559329013a32ac31586330b5a000498583fa800334f46a083511a2e336c08c8d37017232ac36186cf0b5a16bc81b8d39079a361c25980e5094233cc23a8bb9177631946a585f70001361e9b78d179a2e32aa69bcd3d1a82027431586330086011c8268cf307f6438469c4d1781be4cd403580fa978b2edc29e8bc499c70f3c1e88d8c995740b465585a51a6d32ae69b8fd90c4a18cc1de8d871ec2338c9f4945124ea3a2468b801b01e602640a68caa9fb33f64816504d8d861b3c02180470941411e02091bea0870ecc2904c718b5a16bc638502d82f234da804c3b328693fd69bc80929fb704948954d51808235427dfc5af0b6223327b0cd3702f23efc65580c90c6618942ce85a51b0e0ef47b04fd98b3a34da7dfc1531a6e49ac6c344b38b6616c401884b29f53077c119906c9f3308dc8ab4f7783d6034c356826a9ec305240a98d171b2e32aa3cbc0c920050afe061900283270afc3cb81929adb1b4435d828d24cd35761a08d6d1ab93cde0e681b09e4f17d42f986e09cab0104022824e9c8f01a40ba4e2781864fea6c0ccf302b632fa6a8c0330b6616c403e80df004d34ce2d685b12661326e6558cb108c2327a647c6350da216b42d986bb191d325e0f58a68991f0fac1684c6798ce35ca622d397012527d664d8c450e7a27d40bc8d4b02f2323c3cc8c4502f2323c3538c9b01e616b42d987030b5e1aec64b938b1aa249bc1a0835d181a34f46948d2f1a72350405f803f13fe0bac25b8d3321860a646954d6d83da1cca647c9f502f2323a6b3c5ad0b6631024fac5af193603cc4fa85ad193603cc4f64c9b8c0e1d0264bc5ad0b5e07bc64b4c998b5a16bc5eb4c9786c6183a648c12b2969323e6a586a9188932362dc8bfc9903078c0e24c7f86d21cca63dc24b05cd31e603380650e651fee1b987fa93eb27fc2fa89f48f0f1b0c36885af0b660ac4412878698eb4d246944c6799be11846b64c658b5a16c49db4c45988a1d0c2dc89bc989f03249fd4c4581e61cfa621c6c30d9e16442d1849a988307940d34c379a9636046974c35a0461e1a60dc6330b5a18942d8835f07860c6a60cc0e520e5303e1b28442981b2f7423d4c058cf244725eec2f118112f6e1b290cf09992f561b290be8ce319c441e45dfa15241542ef4bd1a7ae14245fd4bcf85e211ea5cec62328492e6e0518fd8970f1adc35e8a8c96832d0429f883d0fc6140c8844b859f5a395c1e68fa896a310841fc4b4f88a24b7a133c45104cd2d3637b84511519247e1c0891e96971a041bb84009677016402a84c4966b19dc023804106ee426a58fc66d2b6d2c361e68ed2960f015402c84cc95ff015402c84c895c73ce41e68f4095a33d442ec8f3a952b19dc1c08713166a1aba546c043008e12924a0c53718060bc44a04a638b72307a530c65925312966829871301121b5422b92cb004d294e2b98f2894a30b749f54a01812a026c326807887b30d64814843f07b218f24fbc047278d250e06580d324e11b8637089f6922b195c38d46e18dc251945a746e1969e24542b686e0928325044a18523169e28046328a51294624541708537193129465a78a0118ca24542b68943128204e409b90530a6e14c429a8c9918862f6c22886f71faa570423c87170e89215642a862f254d280648a856d0e8624542958a009493039490b4a01969e24542b68745140205e409a891509fe133c4a1894113ee2924398918515c5292607986571e5e3b6c7a682c728b61c5c82d4a01969e0b5c4b68a6093e749547f749e384ea070c90291f5213a0abc48ec12123e5245664b8ae30112306c23d891518ca31ec2a194331736202c3f4847b122a319463d854310860b6c48e49df86e245f24d6c65703ee489c38d4915922a144464b4915922a1cfc571924d13ed245638e89148ce31f8c33849218152455c8db491f8d02100248ec7250e461c8483d866f0de2323c5ed8a6120fa310a48dc1e504c924562dc8c1a919b0d6419d46698de619a2413c0890e2618cc1c395108e4f1bbc39348138382208a3fdc54109a9185e2af91ce873f0314134439b873e185c1cd47338b5e16b430745ef8bde17ac17e945e88f711ec59d470383d2069a23dc47b13bd1b8617087428cd319a4821467186e65102111c2231025186607f934f244511ee5688921123e02241379251230a11ec3388b870cb21b8407986192a0d1b8e928826f192a4dd48a446e188f61d12338c6710cae31fa338cc7f011211ec1c59251230a09bc490891f01e63fac30cc19b20b61d0a259c077004d11ee25989210c9a247c23d8703189e2e1c282925103ee515c0d18c75026606443228a95180918168c484d4896719d4640867318f21bbc33b8bd10cf229448c282d5193511ee326918524a209bc04481f70e2a248448f9483189e11ec640952728d241740bc84b301e631fa259ca511242247ca08940d004e02c45e892470a8202843998e3088f7193448f892124a2022438a847b0dde1bc463c8c352a0e16bc915819b2aad11ee63f80f3249a13e48c292511242247ca418c4f05aa04cc0fb8715281a)))) (q (q (ReplayFast.packedGroup 6 0x35046668d730b1e166c25e8fa919fe36846c1839716e5162e00083050c6618942cc83c4890b15b405d80b50096013c00085ad0b5e169465f8d2f1a7212f47d482f508ea36141938b7318761ebc18387db09710c8e0be812b016a02f400083050c5618cc31283c11a7a34046c68ccb1b2a11d424285851b360fdc19144859b2a00046cc83f1872e11745af43238166057c89f8d1a82fb04ac05a80bd000216bc2d88fbf276a0cfc6808ccb1b2a367c1f88d9b08e6057c68d8d5119ce11845f3412b994a04ac656817d090a32bc05c8323193912162d08484864732840958cad02fa0c8c65285a300020c1465a8ca10d861b3c2d785b11962127c23993b5196e057c6518d5119362f9a191cca50166163c65780b9193a4cec1918ca2890b3efc1efc35907bd05f60958cad0b5e16c40be8cb5090a3efc2c5833e890b04ac656817d196a121465285af0b62420419c83df0b170fc465780b919390c8e059815d02b632a464e875707e232bc05780bf046e329a0bec12b195a329405986c30d9e148c0be910f093d05f636186d10d9216bc35d908105fd04ae65085f3193e0364095817d064605a464e432388ee000417a804b009e02cc89f83c906461ee43b6810482fb057c651412b8be6000417a8ca1194a012c1828cb50ef632bc05f8ca7025605f42b685850b1632cc64d8cb1071e11d43d4412b82561e1a0bec17d19491dee65a8ca50b1e05e22f9cca1194a17cc23b8475196a32c42c58ca5024a05f6059817c8be7000417a8ca10be632bc05c8c9d1aa2328c3bd815f19691dee6528125009602cc000877b1966501487d8cb08ef704949b445f3994a0494059877b193a02dc6538ced097a32dc64e831f0d8618ac31986cf0b5a16bc29183d1094a10045dc8bbb0be61ab45de477b994a32846a88ca302be33a465a475ba4e61dda3abc3e30bef16bc2d893fe897b0d9c60d432985ea0c8a18bc5ad0b66357c91d8d4c843303147cc417f82fe0a7c9a341c788ea1d520bfc03f007a358a06ec1c720da3532039cc010bea2ffa000ccab00e6353c00040c18d5a1d12046c5af15ae348c79385fb15bd0006655800100e60374060808d1a2e05fc6679327197218ac2d685a50b4616446658ccd19a6480c22f930b1992310c9ad40dd8b3a17da060c125018216740bf8067266903060928175011b16b42d88067062d01ce0008cab0b5a16c465f93b72646352c6c78d2903aa00b469e835301824ca46a080dd1a5e30dc6c880bf00e61deca178cf3053e48f46954073817e3544687875b0f8601cc10c8d4280e716b42d89377063632941c58073011908669948d410aea107c1c583952742329206ec0c11a7a010401b85b30b62086405e8ca500ea009c06e8787018201042d885b3006e34f410c80bd194a01d401380dd19e64ca46a08d8f1a523ea46958183018a352c1a981eb204a0d5c69c8475065108666c78fa9018234ac01e8d4b1a7a0d4c69481d5005a08643ab878b1a56352c0ea85ad261636146d34219a652350408a8c0a8183352c69e835319b6030465280bd043212f408b81191a6256b46a044bd9b1e34a47d48d2b0306352c0ea802d21fa3ea469580c500fa49f210cc0c11a96363c31586350b5a18942d78c370d5e08644f38f2713dd030666d80c102323d82060c041006e01d40608cdb1a7a12f405f8d2f160a08dc56d8c191a1e05249d88d4295b73ea436186d1056d12f69d08d4b1b1e34a40ea802d1a7a0d4c67290950fba1d4c3e1838b076e4ca46a18cdb06a616b42d78d410aea117c20f8adb097933962d6803f19c93d869948d409b2334c46a587011b21363e6a58d8f1a624c8c2d685b3265235043808d911ada48ec6a893649b2318ac3128c370d5e1b826c7d36719b6363c9b683b72741363e66d81551a8534ce0f79024862f34cc18b4d4f9a2e49fa699c6330c4a034497a4d238b5e353c56b4c7198e211ea68ec05302fd34666cf83cd1b2533b69e28cb499d304946c74ce5a61634e2671c11f02f9306e2d685af0d5644422fbd0812669000665580010bee343c9b2937b176f053c6a145f780020274655862b0c6617dc60d93291a6634741fd8d9119ca4cd45f48ce90ada161467f8ce3176d33a60338d6899cb32ac04e8c1b1a3a34646c886331a6618ac1fd8ce5277e32ac699932919d205146588caf1a4632d2674ccab1a664ca46738ced19d2348e1e68d229b23347499486c30d9e4efc24d4ce5995a05146724d1d8b5a4c2a68cccab183634cc68d809d1a320f3468e93349a4711c42b98bb69a3b34643198cab1a6618ac1fd93291a3a1b0c367806700d64f049b4849b1a4611c45db4d8f8b1e44aa2fbc5f71955345e03593348bef03247b3933480030274655862b0c6616bc00085f71a2e01dc9e183fd206e338c3618d171a6e1b3c2d78cab0c5618cc04e807727860ff481b84a527c603cc6c785af195640dc9948cfe9b1f18ac319809d07fa2f0268bccab1a2e306e60d93349b0f435486c4d17813a32ac31586330b5e34cc1fe90371a2e338e6718d9b079a364268bccab265216bc81b86cf0d86126c5e28cff176e15b42d68cab0b62420418c4bb78b3a2eda67fd3211a2e11c42398cfe9a2f363c23b8d04978b047c8f945f78002345c04e8cab0c5618cc6a38cdb0bee0ff469e83cf178a4db42d685b100ee0edc8d593b0978b) (ReplayFast.packedGroup 6 0x170c8e7825102f6545480089130896202c27d84d111620db4a85403392da223c2d0881f00ba01842b684cd0962161c2fd8ef9006237fc01981451d21161e01a803724ae161c31f85d310b2099c4994587806200d42c385c3125a21642fc865f03e6195ca86868e8b0f017c030893b12661bac9698587081a22c22d0c88f0ffa17cc2d045f7912e170c44e45f38dd617e487345a189621b6c2d085f10bf6495c49685c31275168617291cf103a1c2415c846500be018492b817b0386184c15685c3092a23f22c3c035006e194430885d284a3161c128806f0a46473c9cb93990be616842fb80ab0eae4aec34f88a70a9622d23abc7570a96151c480475791a2152445e469f8d3e152c465869f0a96148c2d0850d006e14442e19033118a04ec18382df1c9a05b47c0469f8a46473c4fa860d0a46473c445460d8dfe022413684788bef17dc2c3825100de17cc2d085b90a920e04342884f1f8a23f22fbc58727324e5c7e4896d027516862d08537179d168629191cf13ea249c29889010b42557c44545f384a201bc29191cf11ce094403785f30a6e236a2f9c25100de148c8e785f311ce152c45c45f38a46473c128806f0b0e239c2a488d508a244c447145a1a39e25422c3c25100de4e649cb85870b42148c8e785431141170e36f952c8b43224c2c3c13d240912f6044826d2ab9099e0f986570efd094629191cf0082011c128826711a63f8c1cf82df1149099e29191cf04a2099a1cfc045008218ec317824e84a309441cf83ed8a92152c45f439f808e010c29186ff094a11442a1854b11810946023817b008a010402185230d0a3f8c1c08377283a446c313824f04a20b541cf86ff094a45e42918b87008e01041fc85430a6e241c2148a65121a244494b8908873f15242a188ea84cf011c02185230a82151c48b826712050c2e354934117ad00362db800d06150d5e01e8ec31d660fb425e83570c961944811860d1d623b2c431885b073e16dc76283ad1d7d11a6062846886af0fb476183570c8e16842c38ec5097a17cc3ab8dcc8b0f00f475984bd07da0d5c32390231d623b0c1ac869f2b0e3b2c75f85b710b50d5e01c8e151d860d5c76280c70b0d0d5e1ab8ecb073e17da1abc357097a17cc6e683ed0b863afc3abc391109517de25e886286af12f42f98dcd007a3acc76190230c1a3ac4765839f125e22b42db83572b0e3afa25ec5f31b9a0fb401e8eb31d86196432686530c1a3b2c25e835906ae3b141cf88ac897b0fb4329864d0cb200e470a8ec32b0e3afc2fb8ec5018e12f22fbcec3007a3acc1f6864d0ca6183476586590be637341cf8391115917ce2fb83ed0072385401e8eb31d864ccc1f18ec50eae1964109864d0ca63ac43068ecb073e17cc497460d83c60d742f2860c8eaf00e49c18e1486af0d641ab8ec507223afa2fbc03d1d6600e470a82431d7a08cc1758eb68be716dc2d0cebf0b2f0d5cac343ed807238541f680c31d590fb601c8e15007a3acc7618d0d1a160fb42cb83f320910e7e1cf868b1d6d165e056801f003a01fc04085e72a020ce21f6c0391c2a00f47598ec31a1a342c11f942907da02aa2c7c45d0f51162e1198268873f1a2401e8eb30072385411981df073d161e1ac84bd87c610fa242c2db144d0fc691483e781124e52193c20923050c8e2908c5b0a3505f62778e88801305f400485a502f205f2095cbd127ae3142004c17d00120c8c09580b320050c8e0598001060a18cc3678625077a48849d08d9701e613d47448d990172333a095c787064605f4004803101661b0c31586330d9e1b4436485af0d760c9c03a812b270603bc07987a701520f9c28d81772102137c096810705fe0fda1f3c6c30c5618cc31285af0b62165c2c28a4307ee3d9c19d4327987e331405c8d70864705f46278008836b06d4687417d816605f41918d3d017202fc65f8d2f1f322b6a191c009016605f49f080f32836350c19180df02aa336a191c5af096604ac02c8045008e24f465f8d85016e306c697417d8012343c0be81b5825636020bec17d1a1e002400d8781176d05f600485ad0b6634f405c80bf197e34bc03a923b1a523ea46958183009a02cc3ad923c825700c42d985b1208d002609580bb02fa0c8c1f383df1f7e00246b78cf9017635cc23a8d2f016635a405d80b5198a02cc000830519be319c0a2808b1a261ec41e4913e80131e1c0be812b016a02cc0048fa91fde32fa004c78707ce12f419183df1f7e05f4025804f009a02cc00083f11fde35046958d851a720bd423a832724da1edc00481b487e31e1c0be80b31fde33ca1efc6c30d9e0f7c25043e782fa04ac05d80bd016634f46b88fef0f0d0c8e0958323017a34f405d92e91ae10c8e0be80b3221e0d940be812b017602d40598cbf1a5e0c8c1f386ad08850c8e3ab84bd1f5236146a58d39008233cc1b280b300020c1436186cf0b5a16bc6a384a508ee30ec4798c75217607946b6812917a905f609580bb016a02f400083050c6618942d7817d07e20c8c2d08fbf0b26161c6798cbf1a5e34e46a18d47097a3ea423b83971b0a0f145b94323817a0c8a1f8c3230d861b3c2d08587197e1d5c25243238b4634f20bec12b017a1b0c367817d0942127c2a985f70b2234f20bec12b017602d4000817d0646162c2f9848519e6163c2cd8cff07e2341a2f9c0010b5e)) (q (ReplayFast.packedGroup 6 0x1cf42ca858322c62f8447c849d090e2fa464a88828b0f219c2888467a49a220a202cbe9051d0e6e065826482b324dc0ac839b1155056649c86dd1216056448c8511262a24ac36c802f005a19142df87ad103e10144788fcd118e1cf430f8934880b1b64017802d0c8a16fc40087d111ba14342558b4887371dc449f86e90dba242c49c81591232144401792bb11e24c5446e892b0e7a12ac452893482b3056428488dc82b31dc449f8405118e05643b78fbb0b0e24da0acc15911e2119c46e41598dba242c49c839b1156144c014802b08a205647eb4467880a231c3b8893f005e00ac2548467209e1f22202c6dd121624e41cd88ab0a261dc449f802f00563f3447886f10a5e237425484670f923eec849888b12690e6e36e890b0ee224fc49b8405118e0e04374838b0ada24e4387802f000200a401688dd0f7e1f3c3e887ff0f7a20c4905839b21ce24ac201840d0be21b7c32785cf126a4eac33b83fb152a4dac3574405805200bc20285870f760e6a0acc13302b11efe017802b02e6119a3b8c939126e1dc439b89348ee31b7448589390e722464017802b0ee224ac36f931522de13e445588dd0c8610340b994f322d2119a3b8c6dd121624e439c8919005200bc36c928f0bf620043d687ff0f7e207c4178b45103a231c4788fcd10a613e4455840d07351b7636e850311b91b7623280290056217c440925102661b8c49588dd0dba2f543b8815897ab112ca78400f801e2f525edc00f17b529660078a58904f003c41349f7801e27da5cdc00f173530de00794a2905b003c416439d801e0e72595c00f16551d2e007874a8623003c1884c1b801e3cca051c00f01452a760078a9c9833003ca3b4abb801e2aea605c00f23993006007951a8667003c1994bff801e41925e8c00f281d2ef600794089777003c85d4bb9801e3fa25dbc00f25b52e1e007928a96e7003c8304b4d801e4b1a20ac00f08292d1e00791c8963f003c9274b03801e47e256fc00f22492b76007905a95b7003c8564ad7801e449a180c00f0601299600790ca9487003c7db49f5801e3ee24d1c00f20e925d6007906292a3003c82f4949801e3bf249ec00f202524ee0078ffe9267003c7f54027801e009a037c00f00dd071e08a81c6904319bc410492f843607e40fb813a871302141c4492d8e2225d2334c66920aa55b2493cfe52495247e341867b0389245e38e9134801b075400645db805a176a30fc6410c3d0af62b682bc90431bc441049138c9a55a245ec677117922d631c88b49097020c42549118d960fc2292c4fd0a49243638a91949213047c9b445ef8c5e17ba35cc1c90d710d0e3228948843f031c10f432986860ca2043c383010d11a611984688b430b7c2d0490783924f2a01bc55b006d240622994f891fb14544d148f38aba247a473c2792a39238e044919e91b702248c6428b81120a2a148c08905210a36044828c8dcb0224372435780760d5a46ac55b1699234604492389197192c96148c58d0a50621f5c08907d52306a08900e917b0ddc88248b98c96474245ac62922b522c632994de915b4cd480a48a78112541a452c6d9275922863899474913b1b64a33489b8c66513244cc02f271d225e04492b291270224949488f841a5082445c6770846192c1bd87130a2654dc1de830500024a141fd8887a62a4c2a43dc2e50d064772438c2b7055e03a4a45486b8caa405a434d2e321fe4a3a431c6b70d7a1282204cf39079a38ba04fc36f0812027c1ea486180aa347242dc04700823d0c71883cd1e7521662ba8f42909f108489d83f9279a4982425c00f0402501a424c25b270520669b5942a87eb1c541bb84230c9619dc2d792e1066a422c3ed83fa87df0fd41f7863c851f0224147480b82424d7c14b47dba1460fd4a0047b78b6e1184557477f805202d43a7477b85e60c523b6d435012a084403c475b80ee137c09e47578dfe159c24d470980ce019430846eb801e3fa4355860a8cc700ac0148db687e304a41f843d38cc620343e0840707a51b6e03e903a8aef03449fd4525881a206429290850fde15da359c34d06111a7e03b8add1b2d021e0ff80a7010d11b620684071605119e23686b308cd17de32b82150436061c0d444bd9c463c041128f0a84cf0ac441282b280bf003c02190e4801f12f4007405b82ce3a7201ac6f905c24a443a2400f801e221a018c6f905c243aa007c267001e016c018803500be1cdc25e8269042a21222f9c275056d099e13384bd11151756044929e8b8719dc214854f257d099e133869f04ce003c02d805f0baa09a42f9803520b22182133c6db001e016c02f85d504d217cc2e18267006a521c2fb905910b11b6e2f9800f00b6017c2ea8269006a226c82c88688d3f175444c466b81123f722f9d43f0bab175432484bd0be61dfc0fb887a8be712f442445d5897a221a133c4bd10e2003e00784bd04ce2122007c00f0e3a21ac879873e8ba700ec8a345a1a40a09d483e81c30dfa3ef22c3c533163d094632385d482f739d46f181451dad01860b1815b1d590176718815f1c19004e76892131d41004673b95091db1003e4b688a112da004c008800f027500de37b866a8027004c4b6889a80670c8441c401392da004c39b889c802725b444c896d111e2d1c4b6888f00ba016c0188013006e017c030856d0b421f9401986110c26) (q (ReplayFast.packedGroup 6 0xf401c8e0e93d700ec4f54c11982239824f5c0391c19044608b81111d3d27a64f589e8984f39ac0a38ecc9823396c0ad8e049803060c79b4bed83ca07ac1444bd59c0a39e40b18e60945f3a9c0b48f428bb317645174bc39ab2355c71c4b499c423a740b48f1692c3095c4b0496984ae25a2417c089105e3fe4308490f8226243a59cc0b71c550d161a28fa6964f1c44086872b01cd071e01d81c683a307443aa4b0b82320444754484784ae211a57dc64b2b412bde2b6870f0e26496c69f8d490ae2146c6a24aef805e458254ac6cb0d82047c096849e8bbb14ac2ee4a5b8e621d0252bc6250c660f02523cde302963b5a522cde71463052c76d4a2b81120a0436a49ed93da28ac0ec81cb1eb928ae4f68f59039e3d924f6c1cd03b6075c7ad49eb839e076c78049e99e12073479249e79e46073478349e584ea30024edc44b0e4d273e37d84a0938720f409a87e30f7526d60a3814b1b6d0186009816102ba383202ec9b500c201724dace171d2a05a476d49a9a26214449fc499d92a2412a4c4c44d0a7a134a4bbc5ad0ca618f24b2c0df2431082e8e78742834b082c0c381a492c7046408d8e6c928b006c054493f808e0d746994939876e365a49bc0d30d560d9c21f4935846644a2498c0e725b924ae010801b040924667158f03044a3c42487c1171cb5242e09a8b26914b1e6c4528c390a7a314a47ec8fd1c0237140a48dd691fb23f477d81531ccd23f60a2814d1d2523e61bb867d07f5238602180450559231e02281e300dd22ae2cb8963063910ae0a88e78884b10ac212806e914b150c61348819bba05447374875807603648a3485d8b6e133a410c06700da0992236c46d15f62ce2236c46d15ee102c57747f7826a26123cdc5370a6214ac61846b18c52188c72a46918a6a14c45e142bda1b6361c15e8c5284830904890863c8a0f1c0c14544cf93d6231c4c486b10266141c4ed82d5115627b44bb80890e7a50cc4f3899d0c86133c38d862313d21ba49898841108620343b9879b139e22940b8809d05be25943488a51080630444d4479b918e0b5445589ed0a0e276c4bb873d13ce1ac404489e9262620f43f1813328661e6c4ce44cf92ee2624358850713b614444e784cf07d51ac64da86b1139e231c4c4813505be25944f582d5115627b428189771042220437f89c28d63141c4ed898910ba27ac28889f48a0f26d445589ed0a0e1fdc4e7450793d61424283899d0a26231c16a88ab13da464c4e18fcd135255d44f4450793d6141c46382d5115627b48c989c30d62210c3a48fdf135215644f286ef10e91e6e3cd89b4918f231c4c448dd89ca04f2463c27526020b3c1f589768d6322ac4f686b10e42231c4e789e50a6615644d448cb84e2069a455c8ab13b61c7446548ab92ee23744b289eb0e6e279c12b826311c226242b6885d011209bc45589cf210645bc0bc809905ae3c5478694c90e321cbc2728ada915722ac4f448f188a224b2470c509136923764c481fd05c63f1a465c5b91369231e8ff89e8915f022484b47f789fe1ac441e87e30fee26d2358c2db0d61209e1c28826915722ac22589b4915714ac27f91c10ada42143f792b102e626d2452c5430a6e15242a589cf13b6270c4d495af13d521d64f48875179e05cc50f44cf899e51a2440c0891312323c13784cf0e1e220436a82bb1106069c012802108b5220e15d808900d2079c9ca828c910325dc267885d011209bc5a3946907d521d628890e30c6618344bb487381be04f2382c6d90f5a1ff42dd870503220ae4145474782e61d1a3a6c52b026a1d3426a4867916e2514206892890bf05446ed484f8cfe07f416f81c3240a1684853807d049d20c603591a0905f07a40f7828e903b07d49f948018dfe1bf483447d183d6079c10a47cf819a082c3e4c07927911efe01d80db068e45123dec6e90a521c7a2acc4510ab2003a0b7c3710cc243d40b788408f77150c2694727873214a48b846b18a520e6439187250fd247c230ac26d05150fd60f2828a873314a442193ed073247fc3704399873214a442191ff0e4e324c3e487250cde19b43df43998f7a14a442193ed23fe1c9c40087250cde1eec392866f0e461bc437386b120f61f3c4b693150cde197430a8a3d148e21cc52b8a3107320fd4211837711951ef63e487bd0a52210c8ff872717da305c83d8725175e19bc83e8a3c8f9314a442191f68f7b13e422588430a521c8c35887250c3613443f287cd29e219bc37886e720f64fb48ff87c90a5247fc3de461d8f7e324a1ccc61d0cde0e623e4c7c90f9f288c591907d16151f2632e866f0c3a15b4267851b12da28c438a87890f92195480b8a4704ea1c5c60047c98b5e14a42b68399148a47ec0e043999b1621d4515839914ad1efe6248a6720fa2f7a3dec5290f761c9e33387268f7711944b68a5a8ee323f4985884e8edf0774a7d409780f2025a36ec0f705190e761b3844483831bf433e878920e20cd48f481c103c6003c3658adf070645ec2008367018e01fc82486950ca24ef2007d1e920e2078c0e083350dfa19f43c4839d093655c408581231346003c2004645a0d20fea30fc379060516fe04c809b003647ba2c3c0770275119e1af843e868723844a3886706861454233434382b2251c2c3890f10ce16e43338657005200b4457850106860dc449886df262a) (ReplayFast.packedGroup 6 0x33a47b84d0f9762140c5e64d0b84824122683c4e30ba933b6a66928902a64d821e8c3d11ca133a67a9885d1ed5332e68b93e0997f09ec0134ca186f646c257fcd811a1d231611b90a2915b055c6f0489b8d063f12308cecd1c42056c74e44c59d4e38ac0ad8ed487e33a346fc81451de1040e0818129098a2bfc6658681020604a4388810101f6022401180e301c23fe4ae283f70c660fc439592d08207040c2cf84c28207040c2ca84c28207040c6658aff1a0e184403e813f027603b4ae046118d024c2409f4361a612226c1fe426b894604fa081c26b0b3e345c665910f0206473c58289b482072bfc66586810d1209ac2cf83650206345c222871116963efc6748d17221e26d2135cd1719962bfc1358123021a473c4a2930e84d7332c57f868102061c443448cbf0b2a168c147826b06d2184439986130f2a22b490183610ca2231458248ad80ba48544da426b820632fc2ca8ccb15fe1a043888ca10206345c3448cbf051e09ac57f859529d6168c4568cec994332841b04d0795fe332c7874ce9a306499266fceab02ce38ba665caff0aae32fe34488ad0e8932c66ec81511cd532869c1868107fa442c1c18098898b0d942cf84c4915b1ce42614361878e49c41bb8361115a0bdc1fb4aff9a3a130c2d18d1715fe04a4860811d01f6006c5304aff9a2e2bfc0918103021a006c0498d3c987f51ec82e4aff95fe040c2618d1727c234aa57fcd171a3a2bfc8e780ae95ff130c2d18d1d00b92986055805c91970f1c00f837d232d22860a781571b9d19ee31286330779179e31286330789171e14688cb05110e9e26f851c861f09b414641039962179c26185950b3e040c0949229099203ec1b080e3199618cc2ea41038986162465885e7187e130c2c4859f0b2a0a3c57f85e71962023c388868914c2040c1b4861123ce1ccc37a867b061e0e9c92382fd06220dec0fa8976874f171c2e4925319950bf638894ae8207130c2cf85e714c21964081812f09922b9c1b087d5027d040e3448cb10bce0a3c26185950b122984650872f061e1cac39c859f15fe0bf43728102861f1964104903f210e04fc1bd88a082071964388830f248e040c9298ccb19d2341cac742fd8bce196426185950b3e0bf45308ca10e5e32c438886890b5a0e9ca1c8209077253d217ed13305fa45ac31043a78bce130c2c4871119622984650872f074e1afc147872b270a32fc4bb81f51a3132fe388872f074e1afc3959253033a3462650c4c30b1232c414787950df2473c5738cbe94c3130c2cf8595051e32c42f38ca1275e04bc81e84c90df246ec1b08a611995328626185890b4632c465083690992048c68d4ca1898616241478cb10d1235346504a618986179c658863b0c662982650c4c30b46167c2ca8ca117850e9e98883a71a59040e32c8213020645fc4a84c3b83ea2522493c1471db1194e3458c2683132f4414641038352062410980250042040c36a45e799621a2449384c30b12194c094930d0bce4e841fc47e19d5e3d440af8edc8bcf194c09484c922ce0da465890c1098616242d1871d0fc2342c3d385e68fc346ec914465399621a2449386530986162468b8cde8ca71a241478d1719621c4432983690c22479c399867b1a9d194e68b8cb10ca644cc92493a28ca7130c32985a30b2a1c746858caa8ca71f846588d170b5a1c44329872f14211f8614784c30e7216242d185950d12249c68b8cb11a261a0c81f8c3b1b2e1f847444cdfa7421a0466f4d4f8ca62842689c7110e6a1adc68993109a9b473c81f4d13aa66344c6964cb189861c7469e81290992459c09484c906d2168c2ca92292376342c6584d3d898634ae2d18595194d348e78a82ef1e4134762c484c29a33473c9924d1386c25052147c06d1a2509c6138828e964f00fc01d8ea494c31ce437285890b4616543888d190e5e2c9c1dc8a611a371e9c02e4d198b12168c2cf859525221cd43d3862f19960d84264812300b9345e0338063099118461b486111a2701a42644d0b8b7229ea683c36105f64f4267cc185123d33b67448c3b98763d0266bcd1919ad33a680c814299cb39cc0a88de0936b26d4aa48e60987f30fc73f4cdfaade0252669cde502963b62667cde102a63d02666ce6d1bb6054c7904c9f9e2a327c7354ccb811e02449ed4ca1994232aa664c6250c6a0872662cde102963b5265fcff70b0d32e610482110c7932d63128635043532c66f481571e9d32b69ed8094995739ec0aa8f4e9953189c8d94acf8c462b3a653cca71b6e055c73b4ca782aa05446f24b8d8bf617e45c642fda2ce0bf2651ce7b1bd2051476e4b2782462c9a2f3cedd1c66058c7a842fd8e22535c89982fd0bcd328634594c2993f054c6ec4c9d9e2e0bb47974c9b881a2a4a641c2e12421255e12b89568427084c9e747a58f4a3b846414c95807e00f401c8e36991f00ac01780291b79249e2cf89268223044472d81131cd931d63448987081655da4f8c5fb13e1319e4d183f698b70b1c36a4c5382be3a9a628c37707f5310e72d8e6f02ce3812517ca2f1c5518863148620987f473c5824c3b9e2a1a2c7a74c39807630e25e1cf1105de3c7259cc3fd07f20dfc19d406187a23de2009c01300c2385c0b38e948eff2f0c05f8b388ebb074c0ed8f5485fb0bf419b402d805a16dc1a7932a80e31dfc3ae80709873)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d861a683551f2d3d76a1c89db031d07062d781c09bc710ac2b98de302a239d2736c5b9156d07461a881d090bf217c7364f5ba61612820c5c185031531d60798c749eb307d456f4e739daa051c7394f5588f60bc451c475586a21d52083c10101fe48a4083495792ae25e24c3ca91130d3d4e1ac844298eb07dc32b8acf195218f2548c56d18ea2a42193c0cb064e0eea49ed2551fce049c07c893c9e9f051474748e1898613d2459c05700aa0b1447040338de600ca2bfc57f11653cde285850916bd3cce9a780ff08b23f5a5d7c4a9175d17f62db85fc9e6314242858a869d9b3b34a708f149e4b3b3c79081491cd924f615b82b126ba24f278dc0250675319e2128c6693c71bf44f14f0b8b722db2784c0bd082d3c0e2dc8bf094c71cf45314c8597d226d24fdd207177118de33b8a01274218da3d2c7a5190922ae4fd88aa9d8316e45d942f9a9b2466c00f802505f22522238c47308e23b0261dc381195e07e461d41e183c20ada1e9c64307a53c061788c029dfb0c8c2784ef983fa558a778d29b05593b7676e81471cf53bbe59a8d9c9dd7144ca404ee19cda376c0a28ece885710ac6f3427b840209ec0c74071807201c2765c62d0c6f18dc1fe4ec58e26189c317837b142138a67148f2e9d8711cc2388ea49ca33944768816b1d292efe5d384b1177d3afe47080a28adf3c542b78f169d6f340c324865704c536965858e74918f0d746d288c694af00041828a569d633ac425894948b8f171c13f81ac9d6356146104baf975e12bc5d34cdf99be3ac2759cb19095e2c3a758cb5f09622dda74ece9d096212a455f4e9d955212bc5594e7f9e560ba478f47d19dae3cac0ae8ea885071f4410a82830589385673f8e4b02ba3852748cfc520913a2e7458f2a9d1b0d7c8bc4e8b9dae05847164e7f82c2392a730c0d11fdd392e7258eeb02b63af2005c3f700160fe21cec0d30d560e7272ac6290c621aba728c15f02ca3a8266fc4af09522da261dc713070230ec6574097819632e404b41998332063a322ccdf1e590efe1df864497132e242868c069c6f045471b4e33819a38cca1a4e3782363a7a719d183056938a676d815d1d59165e2cb933920d1383e32a95209bff1adc9f24dfb9e2a3c442ba8f129beb03346cb4bcf80ce565a56ccf2b1e5a15d4794434986923e7a445c0892481044e0898ea8904320849344859ab324c123cdc6e5248d13d627a86250d761c6c3a044f589ea1d0484b8bcf01122ab227ac7430e821c3c27a90970d6e1e6c2b284350d5a3c5c56c8287171910d621a885889eb1d0427a888b0e8513d63a184f513ea1d0432483b5269e37d4a498ca69beb1fd42b48691171913d627a874293374d3c65344f589ea15943cd813f1a5913d63a0909701121af427a934f13363774224c4491bea2fc26eece7502aa3d1a4cdd3151116425c35e84f520a20c6c044934f0d6e14dc16d8ddd24be37e44cd82e69bf33cb46fbc1551cdd377673a8f311e8e3d2479584631bba260a6fac4af0952308a445d4a9111615a227ac4f509e20e042b44de98cf2096c40387a729552e8e5d18f1490b33d1c7a685731e8115c656c8f16886b15c442c442f886a10bc0374de58aea2f0a6f0c6ad1e2d3776389856928fe0b9a6ecc1f5004d373e6e782eb05d23c2a6e7cf1b05de3c3242cc8591e9136f638990908ae315bc2b88f3e9b4f066c15d4d538d2e369a657c64d20ed00b6000802d1132354a310ce871dd205146f844899cf2379c0a28eda8903122424043c58c9618ec1018621078a10d404943c387861a5c31e439780020e5c1c78cae9b6f04bc84f4daf9d92541477d4da78d4218f26d0c041008e0fe26cfc2db1e5d366612e825f00dd364632590789b1f00748b94d8ba23e4daa6c3c3c306f2538a11cc22d047218f26a7c1631c4923e619a88f89a9b11ec1788b60831b06340134abb89ee0e1c55d4d359c523a940ad8ed29a270ddc88f4cf99a9234440b28d349907039490c49179796245c5d440a381460ac2629cd4d1a9e1a2c62948718da621c24edc1df20ad13ee27d89da8d2314dc34849e385be278a11fc07f047d2b760648d1283931be4641419583920652488c6c5122124060ee8cf886ff0dfc48041d3858e2b720c9c1d30325016e786805b1c41360e3d783288bbb518c29b85dc9b032f4436a448585ae12126b9c731002535c67458eef028a37da6b7c3f1079e346a6b6c0c7181d12061fc8d5f0901358e37b87429abf18cc31583fc9ab336b40a98e048ebb27b4983875c993b53ac88f84f2971b3d340aa8e78872b0e547d68e0107223e7211fc23f20352b661778f228a8b3274791453f971a2b6229dc7a7160a4e849c183772aa514e629c85450a7e14ec5df4545979615146164d479a8e34f46a492849aaf37e43458e02872b0e546fa838f1bf50e561ca83971f29353e7a88f170d163d0a6a6cecd1dba1a2c76a40bf9e2e02fc7a14d3d9e9a3b6c0a68de692bf095c4af4d2d9db6053c7a64927924e39dc0a78e60924f05544934d2b9e9a3b6c0a48e78915b22b47a0464591f2191268ed421194d00460088d1d1b9e054c7304d1d829a05246db4ccf999e39ca2e3c5c70359346e7038daf028a386a0c5c01d031620ea322c37724c219141e34b919db23aac0af8f4c95b32b645c84d13a69649d21e8c3d11f41119e1d7846699d3) (ReplayFast.packedGroup 6 0x244c6ac87370c9205e4099832b01461c54164861f127a50342b39191181a218c9f08e5b24aa37ec1778f211f023c72431c1790c924d3c051832b0e6e0ef498a930b0e36024482c8c6510c60a6c6ee8de51a45244e6ac87370c921c6c35f86b7262a05e4099832b01461c54a498df51b2e463cacd80cb24aa0a4c5d189130cee30347988d22981b11ec1788c0d1eaa2eac3748a509ab31d1419580770146296c3a086751ab24f840319255130e07226acc64d2032463c07588b499871c54a608df503ee0ad21ded099077a13ac2b34c6580ee46d48d68025004235ec45a8cac97471934a1188c100422344923498781ca47cc2ad813c8657028c19589870da218d416849878656028c4c38731098d261e1958179114226d405187410e2e261c051832b04ea0b440fb8179136a48a45238b03a4be266e23d82f11365261e7ca922a927b159484785688f3b3b3c711815b1d3d0cae051879d0c6a0caca258742865705e43ce832b09be18ac49e87370aca4dbc7f3901120164be4035806907be1ccc3c395b2927b028c0bc879d0656137c7768001060a1b0c36886bb074e4b642b18a5b16051e760518715127a137c4c387170e32266c3a187290e5a1e724cdc987127a1c6438b84df28b6417477680a30e2a3eb439b94111ec215920f0c1e105612146131885100b5261e9dc893d82f2266a45ac08509d604f2016c00100de41b40878cc3113200b46c9432ba69e31920c6cd591c5d028e4b78e37031a3f9c195870f0cae028c45a87430e621cb43948079127a3c0245ac0a30656195c387818d130e1cdc7d685650ace01e408080ff00d6018c01180e1012a50341bb9283084622d4919900481470cac387818d130e028c0bc88a10e2e146408094ed00c61ca43a185650ace3eb4249837708460fec32b870f26a63a4253bc01d002a006c0fc874a865706347f380a302f20cac3a08711250a3d6a195c987014605e428d88a0831b38dc0518179124e26d45d1870f0cae14ec38b832b0e6e1cc4396872914ee3de403c8e73184e3bc41db83a90776084caa08f931fae004c073818c9faf05e40098e8b274a2fac4c9868b1db93e4e5d18657014605e449389b50e1e0cac398872d1ef245546e74ef182f2028c4da89271ef23bc2195cba3014605e449389b50a76195c38789870e8615942b38fad1ef201e43c094230a320edc1d488f92506084cac182e72a820cac9c58dce9747028c0bc89270a36261e71b898701fe006c08080631fce1c4c0518179174602549428fd31eb7296c0094ba3930e03fc22c810100d24cb47f38713014605e445084dd1eb61c5ca76872917461d0a7adc0a302f2228426e89871fce1c4c3a28a5b0e8250ec2ae8f5b0025261e4c38e3781e62a024c3c0a302f2249c26e8fd90e26261c2ad87410e86195c7e9871728760b9c7c986310d321a4c10b8fd71c6e02527ebc01f003a373c9ae81e7062a4eca7c9c17901463f644c3855b0e821d0c7e98713124e1374a1d82e7197238dc500441b8836187a4c3c0a302f23e4c2ae8a811fa61cdc21d89871ce53e4e05181791fb2249c38984dd0e821d0c2b486571fa650ec33b82e71f263bc65088e37a4aa373a5d1d43b05ce3bc253bc3b31fad028e05187430e6229da051c0a3027e13ac4fc905102f22e8c324871b19a6524c9f094c100ce48ca5d1ca5b0e8229de394934f014604fc0bc8fd90b0e4f8407280eb299d028e9a7813f13f205e405187430ab6130c6ee8e9d14ed028e09f81791fb2161c072801700ee13ac27489f920a2050454080f3262a245439b943b0d6e0b9c7ee84f51c6e29dc5d18cad24aa028a5d1c2e70d5a2e8c2848a709fbb1cdc17386b70b0e03ac072915505613cce2898f329fb326d426f8ca69faf03347df83e514213efe1d9843a9e0303fc0118ebe97d71b845f58f009eb702c4ace80ae9e73192ca904ddf9e7239c40a98dde9c6f35ec7ad434586a60d441a241139c6e044c78f4fb99caa178cac14fb78b5e1c4c1c0921a9f67037c2c34fad8cea19dc2b34fa98dfe0aca7d3cfb30671314638086e08d8319dc36086c309264a146288a0095af2b5c16947078dd24aac38341c5879a38b20c5c18b03893e86035860e9f3f145432a900685973f9c9a79229020201ac1654f9b83ee460a7ccc1491c2d3e5e1f086869f2b1af436586c50d9e53b27c9c70f01e63de60658f789f0315d478f484990924cca74acdc902963a527bcc327142138062f28c809bb7015456f461f8c921c3c30f4833820203fc03193ba8f933a4c0a88e008c3f1a5c06687c88597114424e849f0df620ca128c2511bb506961db864b00ce019402987330776069437d82cb028509460a58ece831b010c2478497092a187c0c686d4834b0694128860e85970b2c56b4de3893a127c37d833899cb378c6724f718c663b124b4c9690dc13b9631082ed18b92c7e24e8047163d398e35b86bd093d37467728dd1029a05246dd4dd19ba2054c7314cd3994e4d3c450c8a119a53d9e76881491cdd393e32b865529250f461e883cb079e393a7b2c0c71ee13d8656f8b9a9cb701dc9c980929b4b15cc7894b0b9616369408a8e5a918f3d947b08fab069e3e4a2e6c5cd0dc91c2646385e50e113d961a88f649e333c4c3808f1892c7258c7b34f7187c63d4a7b5d1eb151d3d9e78f81171ce93d961a583531f35)) (q (ReplayFast.packedGroup 6 0x48ec1d2942105220e2c01690f1055a073402887c7011a1a2420f8d650bb63552046c08d1a9500b636885ad0b6648ec14880cb0b5e2f5c36786c3093e00241a58001005e18ac31986350d921aec0f5935d05fe0fdc67f81b51f6a096c4248317005a174c682846119b106d6361862b0e7e40fc172873483431e6407784b301ae09cc5cb86d100ee06d4148861f0342189431586af0b0612cc361873f0e6a0cc428f809106c2455c843813e86c31b3c361849f00020c142d785b11abe0cfc1b582c327310cc6312862b0d5e12cc06b80090696000401786c30b5e16c435d850f06624e846cb836100ce0a6419c82ad062e337467f87510ba61d7c1fd8d04836b18d463981b484e71b3c3618583093e2e5c2b685af0b624ed467f87990b5e16b4304868900120d2c000938b00ce365c1c58273083e1f0c3b08769020a34141fd8cd8907716b42d78af8836b495441d40ef8d9e1b4407781b4920b18cc367817929763a220e6c1cd03b6073c6b041cd9afa07346b543ff8da201a41ff48e180020c143198625182921761458fe70f0d1d5e66484dd800216b426e45618eae15823b2cd2f01763292360c4df00020c143198625277214640798a5725ee4f8230fc001060a18942d981e723850d2e000834b069a36522e7c45d21b9165e573813e8a0f1b442d685b301e6141a26ecd2910ba352a1ffc1e9051640421fdc46101e90ef682180f320110cc631985b30b6204e45de432b8b7e03cc28f400d8ef21e0c00643279a82045467942ad807a00ec67b428380020c146bc4273800234046c68d9507fe339a128c0f3013508fe02c8053088903de051823f010e022438880f6847f08fc04380a3011203de5f4880b061d021e07b8711010e4a146b980a304a21c4404487290e62491c46d84e9130d094603b87110112187c09d423f8e1e1d02102c20d257901ce23d82f100e5069e00b805501f503de07b81a70e1e1c4c28d822c834f021c0518205034e08fc3118631077a3eb211fc0cb064e2802102c087250a028c04481a704a208fc136860d0409094694280a3011215942b484dd09b619dc77780cd2b0656cc1ae87410c92144c03c95131402165c8cd80650c1e178c1988d80847f1a5c066c0cd07662802116cd45029e344207bc08701ee1c5494280a304de02240d3941b09be1594102c5670a3240141d49582834f028c044891281ef021c03b80a313f204fc09d80170c1a2382043c0870e6e19d438880f7034e228428d852109ba192ca018d72810f03dc0d389b501461d0434c86ad0d521a8c043925104de0b3c168822d173e1c3c044939504de0b3c168927724a202246818fc107f618542e78c40810f069c05180890e82228407b870f0d461a644da826d2a5e021c102828304a1081626e94030025021e1368fc10516081426e8086840b18f41038239030e08145cf937881ef069c05180f704de0b3c39880f7034e028c137808911421c54a978a4705a249440518089047e15942b38519166a279211fc60d160503de0d388a1014603dc39b832a81ef069c4da80f7047e09cc3a0870f05070a1c37f856484e7028c128d2b90ac908fe39881a7136a1d043878fc1014602240d387410e1e03dc4da826d2a5e021e13680890aca159c17386ff1f5240140de80870ec903de07b81a70d82228207bc1a7114213744da80a30e82192412880f701f6049c3898615055a004c0c2823e81ef069c051808911421c4c4da82732a5e291c07b802104a21d0432484dd0c1a004c11f828324be11ec1788b12847f241415688070cf208fa128c1a71142028c04484db0e260a540d394c905de09420d3cad9034e1cdc9dc493bab66035449d9582920b40ac30a82ad0dfa24120d3cad9034e2e8a5d7ce0502a236b25d1c4df014602244c389f90aca03b49154ad9814602244898ca7034e4dd43ec4987827e24f66c4902e834f069c06f893d0282137c7d688c10c92192c1d3493d814602243988913a12e1d020d3c141014602246538fd913f23eb4a348eed11c619ac0d3893d1226310249ec141040e0c0414a41a783ce27e416481410146022450381a71227191c46080ed052908fe11f863c9173016402b873290c7560c7dc93b51ca91f6637c902a8ecb12846ed939487ff49ec3b283fe892f183428c448f892e123c46d43fb8c7618c437f880107f615a2138c7d904e208121d5c3ab0a4121465d78bbe8eb737f47a78ef48d83028c26d85d4877b183449e432b8baa136c28d41a58e264032051c0a3065606942d786250b5a1b4431a862b05a20b341de942127c2530403380650c1e4cfa1dec1a50c6a1b4405182cd01e6296a0d2c0a3034a483c1de81a50656028c360883302f2249c38b82752b3e0b447e98f9b0aca014c4f246c18146069452f43bd8146069452d84c6834b0cac05187151ab20ef43ad81a50e2e187e3949246834b028c1958d59077a06943a1418b83160aca0d2c75b09be506c72787151f5a3de435787370e2e159c2b292470d82069490443bd86563564727817900ee028c38a9285077a1d0c38d86bf267a1cb4a93918f198650849f08e5b00c6261c4318850877b356419580a30e2a192439b89130c3e032ca1086ad0d32097477c83b90779187e4898d590e6e192438d86bf262a05e4099832b0146187c8c791512982396c45c8c0d10c737ec1758ad88c3f) (q (ReplayFast.packedGroup 6 0x1694910860900f6002465b8153029a33bca288d2680e700340178905001100be0068001060a01cc33d800d005e32cc00480d528a2052c68f40d5801a32cc0a88cea80e71694004402f801a002456e91db19d6051c68f4009801a000418280730cf603541b2802f2082000406e8d4b01aa003418280730cf60d941c580d7005e18cc31285af0b62336c2668463021e04bc09180ef1a62002457d81db11323e9c69c40dd801a0004182817d00e700bc06b817f0b5a16bc06e807282ff035401791b518fe352a06ac02f0b5a16bc06a807301ae142400686250d761c6c017800d0b5e16b406a807301ae30849978001060a05fc2f3812b214a34dc1ef8be7095e35020bfc02f0b5e16b406a807301ae0376285850901b903566a5800d00020c1406a817da68a19ea06ad345001a00bc9978d4d01ae0e5c5c48c7904a100be2d685af005e03cc39e860906c2352a03dc00d00020c1433d80ef00f6117406a407b8b5e16b429f8b8f1e4e2e52017c02f01ae01ec2c68431001a18cc367817c81bb16b42d7935481ab0e3c6ca407b801a0004182867b01ae00bc361862b0da216b431285af0b663a24852807b26de2fa4860937500d601a430782670d5d01ee00690a500020c1433d862b0d9e01ec6cb80cb01a9035e0068d4281ab31e4a11402f8b5a16bc3048d4b0b5a16bc3d2402d8fe61cfa006c02d005e00340298fef218d00be01780f3001a00b406b8053002a024c06a402f801a00b401780d79172011c02280430d861b3c2d78a8d167633fc6c288f481ab00349b2808d89be3bb2017c02d001a1b0c3688a5b219900b62cc862b001a010431980470b06100436786c3151a22e402185ad0b5e165467f88fb11de23d445f85f519ad0036017800d005a3d14017800d0da202340798d6701aa0ef442e40d5805e02340798d67001a1b4442e802f011a03cc006802d024e037498e8a570a3103061058262811b00bc01680c102fe0354016936313c200b406a802f0e8a05fc006808d0e8216b42d9825d04e61b0c06a800d0da216bc2d9828b1fce3462046d3630d8618ac3a08735053627849b381a1199100be17f808d01e606d4804802f01ae00320dac17f005e0354016862b0c4a1abc9b18c711a9505fe00680d5005a1b0c36784c320820d6c5f484a4805f0034016834b001a02341d393450b5e16b4304876501aa1b0c39b80f30b661c0c63c802d000200bc31586330d9e4d8c23d82f1036a141c093893f02fe037424d83f7057a04746bb8d9b1b46356c1938cff03a106d663b879881bb003406a86330d9e0732046c08d01aa00b43a086350c4a086c5ab8990811b00b400686cf01aa4c7c191400d85fe4dbc046800d2842103a006c08d0b5a16cc91d802d01aa1b4414880f3066232643a2825b036a03742d786351f6a00041828d5d005e103c69883a51a6e243c1c58009055a352c694800d0ea106d66db936308f60bc4603408d8c6a18940da81ef043602343ab41ef836a00b4315862503de0234079833106d507be19581b5a68a07bc52b81b5005a14820f7d34501aa16b42d7828303d2183c1b481ee850731e431a939d081d07be1ae828281ab03540f780cf121200b4189878683df07bc06a802d0da2028c18b828b1ace03cc060431783de035418b83bd81e63dda18bc3bd03df07bc06a802d0da2028c18b80f31ace0a2c093931d26ca035401686c0862f00b405181ef01aa1b0c31a86d10b5a16bc2d9831726ca48ec065828b024e1d1452d8be9056e3ed47fa41ef81aa00b40f743bd805a030406a41ab81a606aa198c02d077909ce91d88e083df1b442d685b301464dbc91d829083570d945dd40d585fe035206bc79926ce1d5a06ac27301aa035c19540d5805a16b42d780d5235e0cc206ac273035600b41d393450b5e16b4304873707f64e6c26f8d5101aa141c1ff8fa12021035606a85af0b5a182431586330d9e049c0f7893f127615821fdc27303564d941d3c0f30b5a16bc4198507024e4e2c0338ff486d71abc3a243618b5a16bc2678f2713e227ba1a5c369208106ae17f81aa866342043074317805a4c7c18b432b8c6a189410b84dc862f295c1d341ab84e600b452d87990da218d4166862526ce085c4c8408d8da216b42d9808d03550bfe016817884e700b43688273051a028a139c02d0da20bfc07982730c3e0a4405142ff84e600b49dc86350da20b4431586250e8a1abc1de821b132109ce0168273210246bc399427384e606d607981b50f3109ce01693b9081d073686084f6805b16642ca802c836b1b442d685b30e060a4463b40ef8b5a16bc53d883a811b187c146402d8b3a00b40798001060a1b442d686250b5e16cc046873d0c124dbc9b290c1269e4dd403491c305150236288851501e60caca49840e805b16740168be9011900b62c1808d005a03bc0da85b10b5e1b3c361849f1aa2357c19f8cff0b5a4dd461a86d105162b020dac6350da20b444c840ef996a33249b38786811b4dbc016c02d17d2160c016931f011a03bc3c381a1819616b42d9923b0b5e2f5c36786c3093e000418286350da216c40f5951706d606d419f8fb51abe0adc0dc93a081df00b498f808d0c6a189410b80d7a6ce1e62046d38315fd00b60168d37081d00b65cb834b0ada000401786c30c6a1b442d686250b5e16cc00480ef0966035c2c181a117ae) (ReplayFast.packedGroup 6 0x414a451f80024bc2248c0010921039e00080e68a0f00047e844dd8002225a25dc001250912ce000902088ff000492e447d80021752231c0010d290eee00083ba8893000491542b580020ad20e9c00103a5103e00090488803000481843ff800240e21fdc00120950fde000900487cf000423f43df800240621cbc00111810e3e000863c82f7000436a4037806e143c0bd871d071e0e5a1d3ce8b102e1f421cbc5b917f50e3e0bd871d071e1cec8cc8b1a871f05ec01b86f90a1e1c741708275252252b439d8583239e321c251879520ba45340f080e5004e01dc93c903723322ec451f8541220505ee01b850f071e181c0bd8b310a1e0b6c63586e9072e2f342a585831e5e1bfc16f8a4f0142294471889d702661e9c928810709110e5e000873f0cee41bc4eb438f8c0e05ec01b850f09f204d42a1838f027e160c76d438f85b6150c09a846f072e0e3c3f48843106e48948f187210c390e5e00087150aa63b6c797873f059250321c7c7fb23aa2ec21c3c10b163d0dae044826f15ad0a8e09a87ba82f700dc28784f90b06181c0bd8bfb185e5564635417b865604d41b586e902f62fbc151951e86d73124378918a85470b6c30d860482f726243f48843106d00de0bd851f0aa200dc1b5899105462a021b5c17b0a3e15445ab436380021c443958c5a8643324c1908c48868300041b542f9ab3e26d2151c2a320a2536418d42a385f227720bdc001006e15b439f86890b06147c15189dd0b6a0e1418a806700d601b41a08363070e536419382c502f64e8404a8ec500ba006c27b8451021905ee651848902f6258c77081db0e02476430085490f6a12ea1c2c01f004a0e144a442a38002147c39f80372756170c389858309ca0e5c1519051062a019c6cb913f132250ec17382fe8547000401b873f0b06147c27284e32756170c389838f0c9a07dca1d863d229a1a641d3893900ce0c74371925528ca00040fb864d28ae173415183c596920bbc9f843a78002160c39f8037071e07dc28f84e50e26193431e8699026e24ba1c7c0010a3e4eac2e1836b071d0e5e28f93ab0b862fa41d3832721821274035831d0dc60e3a17fc2ff11010d8607f810100460e5a195c32b06c10ef6634853d188d0e9e82890c1072f01ac18a436b91ca407a128c135166100de128873b006d0a0ea49828284a300dc1b5851f0002153430382510002306c099860d12da25f45748a0f0fea1ba45288aa486d70e5c1b580370b06181c1d383bd22322de45f78ac11e6a466c1838c3c877b1ba4326851f0a923d242558b1b17622ad460d822b026619e45288a3e874f31242a48f35174230845748307233632221cbc36b072d0a0e9d08282872f160c1c7c9c90c0e44644fe953913750dae00080370b06147c389836b18760e1e60d899086d7000428f85c3101e19dc1c085830e26181c1b5864d0fea500c59f86af20a24ed430185e30f350dae4c893a106d615244e4436b92da455c03190c108550d86626853d18dd0d6e2a48bb4869731548cd89d08663428c00080c51b150cae2a19572806f00dca1f919918390c9e5f4810101fe4d3c031801b08b235d453041d58cbe4dca01bc00103aa147c39f803709c617549a742bda9aa3d2201bc03703aa160c39f851f0e2600045f482ad0e560c9c03483e7020107560ea8ae50e7e160c19580010a3e175427182bc86571cfc28f80010baa138c4da93a100ba0a6c18742ff85fe10aa0eac0370b06000428f873f03aa18345ab8a8083ab1cfc5ab89910002147c39f8b570df2075439a86230c620af42718d8f0baa515c4808fbd0d7e09e49d9858703ca24ba0eac0010a3e1cfc5ab872f03aa138c2ea8a8083ab1c4c76e8e73136a075434581ef184d0c9e3f0805d26e2314c3c74317854a55ac17341d5800226d47398edd1ef2194a01bc0370b06147c389873f062e0224193919b03aa1a041c095c907fa1c2419595bf00022fa43898bff2afa1b1414382b28657160c25141d58002147c2c183171a0e07544c84327800218244c986f5272907560008bff01122fa4389908919161cac9ca806303a90c5e5f4810101fe4d3c0318021003611644a48d75223e0172156ce511c510756057805c806f147c38981d508a2153439f93df006e0d745ab820f0e5e0ab4000845109ee0e1c1c2863b1f921c4c37f88e715762e6c9668027062e17241ae947d0671083e3ca88552752083a18bc6e5238e182217fc16d175d0af64da93a104e709cc15e816502da385a15ec2731db6058471842739e5e353c76841d58e7e160c28f82730002022438986f904da222c14884e109c626d40ea872f1202054a0eac0010e26075410985c484e709cc54042ad80020a8c07286e50b822cfa141c0990136006c031810d00b909ce39f858316ad097600082a284a31834540420b8002407a0f7c21112fd075600087132a2601e480c81d528b22d4c4a441d58002084ca8941d183aa17f20e6c1331c29071e2b68448836b14dc6cf41a183ee0f120bfc73914c505f635589fa805f075c01741538d8a21c2087c5131c1d03ce10a8ce881df09bc52c40dd8a2a1dc206bc1150f7d03562b6874680f71bcc23e4073868e071a017c2b90eb9003668e8926801313fc3a64001800205e40044001805e00240068001060a169433d402f8012168c01780090b5a16bc03980f30e7a)))) (q (q (ReplayFast.packedGroup 6 0x14345748a9329522acc574850908f61ce4575873d0dc219842868a9325762afc2a486f10e3e20fc3eb8f330e2641fc2c885890b1a153c3ea810f154645ac25d910708be20e40e28f3e90773eec41b8a7e8bc3221429b854b08f62a8c2f08fca906f478c8548a0d109e2b821c8c3911e110f0e1be801b0f4a023c1e1468f899e493456241db83ae076c34748338e623ca240cc0c31ad11d9611b8764902f1c3c324860e852f0a5414b82ac902701745f48bd4902351a432b918524a23bb40e945e582f203da0e0d07d03810d761ae8e010bca3c6a405c11f274d1ff655c854915951db69d0847f27050f2e326876c80c301847228f7d079a3dea030c0611c7e0f2c7204061879e018205ac0b51c611fee32486048ff302246058b4709f70b5427d46ef974a2e645ae8a2d0dde29423fac05500a605d2102c0cb04091fce35682628e4b1a1433f903685e311ec17883d48b030d948af40378b0a160401b4601808644521eac9b316260f548c28aac87ab0f5460482e1162517fe98a83eb27e90f5655683d5180e49344d943d5955a1fcc51c82dd07aa2fcc27c851b0a8619bc392883d0fc6180415143d5a88e0f543258c070a260ed455643d596260f54a2385c513650f565b087f3147219bc5d5854b01420dbc3fa8c03080e0f543e085fe8feb2eac2a58aad162609bc3f98a3917560284a42817901ee38c23f9c96d16251806223844d0c021bfc5f247db9302095c4b6895a89f704cc27d434b86962dec5bc87db16ee1cf45ba82db132e4c4c41e87e30fe6493454447f386962dec5bc87db09f214445b7955116bd1f860bf85a68fb72ddc1a58b7b16e23cdc5b886e90fa3337c50f457f889614a42bf434b95e60b845448997230a2bca058d187069602c23e7d23f21cd16a62d485fb10211f36a1892688bc316742f047bf84da0aea3ddc699071d1c1e15c87068f6b188c327828505211ece0ab92888f4b07e46ec479f8f3e38bc22f8e2c8f3f534c0b194a71db10eb61d683a1071d1e6e09a8b328f3316040bf46438cee0ff226bcb510f6644ea1dec4d7077917862ca817e8ba31c7424244d78a86152461544878de601721add3fd06b6150c9fe43df8c9a0f7a220c9a3149a009a20ac67d22f64b2419a881308aa268a1b0c96113a50d2e040838e863f095c4ae417f806e1ce401b873d02fd092682e945b0ba105fe01b817f0492144409f85150b060c6c5978b2d16222bd416d86432626510c4208b29130a203453a88b1237607cc2f8882914350c6e2a195ba849316e458e417f806e145428884f902fe1c5c2c187190b323c2c12481f706362e045c182db23d62dfc3718a8a8637150c09a82db09ae186ca4b8441107a1f8c8ea879916be2d9c3cd889d0f4a2d8a124c9990a8604d412494931db509262a1813508563b6c9ba90c10c1615c20bfc0370a2a144427c817f0e2e160c38c85990f3e0d841248ac703ee2b2416d91eb15562b14aac8ab90f4a0d2c54d424984de4944371893320ba064418d918505aa1b8c92881f728d21c3c2f0831f17ee315caac8307049230ac79a8c5f0a961bec5e4856108290c7e8c282d50dc607dc8f58bf52ab230a418f8bc70697101c2a58f42863f461416a931310822024243831f066a55941a545e197f23164183920b1e6a1fe42a4854b1f7630b45e58721090e0cd46304361a8d217841b08ac7159226c416d9443099d17864e989d505b626c49899443108220fc26787cd0ffa47b44df87b5093a4eac5f095b122861bec4d385e107a7152c1e947b597d2238c14d89e51f8d1e96ad8848783ee1c3c1fc84870976463c168821918e90d86a5085d106c2007c82e8099136911ae03281e508d51e7e27c837109af150c09a84d50fd2210c2a195c7106e1b820bfc0370a2213e438b8c8d0b7204d41b8817f0c86308c4de8ab724a21b8c4538c1303221b642fd85bb0ff2421426b8989088e1124781479ba0ce2d6a3cccb6923ae2e0a3c7c07d28251e1e272905d07110e16828838486b7152c1ad4771a25e091c12041a5818e44fa01bc599006d000600081a4891f000424744978002125a20dc00108351db60008a76819b00040664769800254a2043c001010d03de00080f68c6f000431b476580023ada04bc001012d171e00085c68ec30004515475f800256223aec00110b11d5e0008da68ea3000465c474d800238ca3a5c0011aa51d1e0008dbc8e67000465747098002222a381c001167d08e60008238878700041e146f380024e9236ac00114211b460008d0a8d9f0004aa342fd80020bf2109c00104251b26000899c8483000412046c3800224c2360c00111e11aee00089348d5f0004441469580021f3a345c001101519ee00087da8cbf000440c43b980020ee2329c0010ed90fbe00083ee8c7b0004486463580022b52103c001040d0a5e00082968c670004496462b80022442306c0010c1918960008a0087b300041ec461f80022e6a23cc00108f10aee00082ba8c3b0004a1541438002050a307c0010e95182600094ec8c0b000484546018002556a2fec0012821179e00089228bc700047e045db80024a0a2eac00129cd174e000879e8b930004a1d45c580021fd22e0c00128f10a1e00082868b670004a0645b18002236a03cc00100f116be000937e8b5b00049b545618002491a29fc001272909fe000827e852b) (ReplayFast.packedGroup 6 0x5441685d2808b146c0d040439f3649c2020c0890d82146a00cc4550bfa04f200bcf171b4a3c4200ac04500aa014c0238017002a0104021805700b2093c00c8177034e0be4171808708860f941ed823f11e60fec09e82650ece1842043c1a705f20b8c02a8053003205dc02280410086015c0468265010e1d9c02d408d85f2093c39881a703ee0be438a805500a600640bb824f002e005402080430026461445a808d01fa329c6568d9d0e5a0ee2046c08d049d0be600c80450e85069e00b801502760154029801902ee01040218013010f093c00c8045267900661278055002e005402080430fea021c2c18589003204ec88081a701f630420d3c047008605248a74019849e160c0d387f500aa014c00b8015080e093c2c68583034e1fd402a8017116a0be402a80530032015c02c8d9d188a48cc48a42f981f6329a0d3c2f9008a1cfa043c7f5049e010402181a7010e093c77684df0a9a23fc2c683ec834f11141cf88ff073e093c2a9854d0fea19f402080430b1a13140d38d0f18220f347cc4445873e093c776854d11fd101e4d693f5012603f4008439f89f20e7c1f687f5034e249a1f6c7f5049e011402980151dda15342a788bf11ee0fb404a88a9080e22b21f6c24f1dda153432a83b510f90e7e2c6824e85f3093c2a887f5002a005c09e8041008635cc127c39f049e0be46d0805500a60104021817700ba069c265941b08550e7e12782f91b42011c029801509ae02540d385a50855093e17c80470082010c02a8053002e005412788f30889093e00a8053008e0be41cf84d7012a36840208043049e12741f689030a8623ac0d385a519da144447f43ed808e005417c8053073e135c6d0824f0086152445b88e90a1a0fb42cd84711f4a11dc76343ed849e011c02080431d860af21cfc2f9008e010c127849d008a1e641cf85490a6224a21cfc8ed0a6e240a17cc0470086093c24e805500a6005c00a804105f205dc02e813b0f9e014c02c804505f2110c02a8177008e010c127849d073d0be602a8053002e0054287809507da1fd417c443f9b9a056c6d843ed808e010c127849d07da179c0218015002e01540298041027610fa287c05300aa010c0208015002e111402a8053002e0054976850f0276208c0ba84cb834e011c021824f093a0104a6682bd26c2117c2654823808e010c127849d0f9f179c1f644cb91b23cec23a8eac849f2c1c12784cb00aa016495d84c8899701540298017002a01040218445827a10fe0ba805c849f1fd402a801701f6093c00a80430082014c04a859519d9093e021804100ba3bb4022805500a6011c02c844509960fe446a8059008a014c21f80430082005404a801726a228bc215824f10cd0fb61f688d30a8e240a358c1671d350e7e02380431e763ab47a4885b21bd0be607d842a849f14dc2a588c2810f160c88040458082010c127804510c2021c02e8eed05f22c1c46a86b105790be6022824f0e81021e02288610086021a022c24f113e01540298175049e011402087cf02663bb440788cf10460e7c2a6855111fe25543788a5105f1208e127854b0e7625521cfc24f008238c40508879073e21b23e7c24f1112494443642f9a1de21e2127c017049e005409d805300aa05d402080430e7a021c02e427f8cea0e3a127c6490f9e0ed4137824f1b3a20d4411424f849e1f3c029805502ea022432483b50e1e005c17c916f04fe224c0fb8a070b8a494434c8787040d0be6029805502ea005c00a813d01f626d213fc26f076a0224387801722de069c44982f911c6138c14e827e849f1f3c029805502ea00548c28093049e069c44082eb19611f3e4598055002e03f40298175008a00540218057058a09d415986b7108e3bb43e7916f0d32025465882ef10bd211e029805502ea26d4411c0531f360b423e7c6490e1e014c00a8eed0592174c1c7809509ca334a3b3c84710c90e7e0f9825b0cf2446a171c2e3073d1ac649288ff095e25322f3c6f905c21f3a1cfc39f0d62179a127c05300ae3be41278260820b1d9c3ac926302091f3e13a90cc849f01140208679049d1e2697186e90f9d1c9e09987268cfb011c02080431a6918063398822884b03ac65f813a87a30f445c241e38a961504637400fa3d241c40f186fb0cfa1e2490e800f038211542608c66882b47a483881e30c02042421284148adf15bc789483987d646e241bc08917a205ea3ccc041008e36845a5823e8bc319641c781f91eb112ce32c84b28b0b19d42e9447b83e6096c40387a7216d10260fa8de8859714347ce41c58b0a1e62087c10f159229fc0e28543026a20dc41e87e32a8a2aca0e2caeb14fe2b9c4bd410f95d220e4575810f014611ec55985e108121fbc4d08abf059611440e2871302f206d47a68e7908561c5c2898147052a20ee76d83a50ae120e6574810f08f62acc2f084090fde268455f81c50af61cdc4298c9b0dc11786087847b20fe221429b85350a622bac5518abf07021a047e493a915b629fa204c10f08f6028c0e2883b15d62ba439b86e102f20c9c7a6842b1cf2144c549840d028e3d0ca0d8eda821f2ba40e28ab30e2641fc28887390e7a2bac37085e1107216442c6854d0a9e3d04551840715261f54087916b097610222f0c549216a178241cc51128f63d342d193571f5e3a4c2308f9d2952531418a41c59566)) (q (ReplayFast.packedGroup 6 0x221c82c923705250b6616c9554878f06ec1c580dd0ad506eeaaa85150dba0e2c06e83c7295206ec1ad8d2d269e2e320ddd5550376167c21994330d7a1adc28a931529520f1c36e849f020e042c493869f28b6362420c41bb871617b4aaa8515078e52a4a1986bf0dae183c25386dd245206ec32b9315097e361c04884c100861b74330810f124e04fc34f9465102a039416a87071f5106ee914931501ba1a2432b8d17051e249c376945b12da06a4134946a833306ec0cc46ed827e0d6c69543c7aaaa14541e3837b0dd90f1eaaa85a30b4a1b7428a931528660e2c2f680dd021e1ba41e3835b0eca1eb6330951f073d1d9620a8ac5157212ac3f343c78d7a1adc731849b02124c2c0ba8091078d17b6aaa85b902050a4e14985ec8e4f0b9c58446178a46070445240dd81ba185a0c5cf671e590376aaa84211f3e1b743448657135250cc06e86bf0d6e023c04883770e1e176c0fb82d110d6417409e923301ca01b49ae943103150376a1986bf0d6e145498a865713521b7409f80dd0b22249c9968fe70abd1c862b085868ddb527c48a46178d121d0c30b86dd05b6043c2cc8a6d0cae07dc98a8f6a8dbb166492646178c2e3c2c5c546178d123f0a30ac1f5146916ee2958535122d0e0e0fc8383071d15f614c86148667481c7ae903f13b6427c98182b30666043202bc0572aa5157e15982b105260b9c0f98231042d13760bb8378880307d413b94fd042d0a861368089023a0a84379437d9e3e3c742b98f2286f31bfc3844103873e040c55b8a710e72028c5ab43138fc2473a0d1d4330e85064639c83d48207002434486550e1e157c92685130a2a0f543a1833503221a0c0f98fc5077651241bc837d19524bec17c819b0ece068c37b86f502062f5c53d857d06261b7481a41a381121c3c0a18401136a0c4c0c44191a49a144c34485150e860cd4044870f0c2e06440d192fd289213742f341918e1e285c58c8b150c821b642fd8829103e1eb42dd81910f7d185e34486f90e8515f67598f4a8abf02243448983286645bc3a184152a56157a2b7c6310e5e40ba2afc68904c60c7c1ea817912ba14ac619439f8d121c743a180090a2a0e7c4c1924d14e10e7e28a8655076a0b641cf84cd155e0b6c94b44cd8a2a19541da810e873f0b6412b839f12da28f21cfc5150caa0ed412b82db12e2281455781f323d50b6628a9314801326545788b6b03ee195c0048b6d0dda28a416c839f099a2d8c8f58b68899b2bc43718a86801313342b78009150e157c3ec811d061d15be37c800907aa337c1cf868916be040c38885310ade1f6c30b808905860b0437981791e923c4c99e94a50af9185e85089f31e2515be5738af0801300241ea84cd8e722daa004c39f0ada1a242668b5b0876102c29a81791e86156c20a83730011133626686171451133626680a116b64ea42afc2e115e113361cf825704421a243908b5b16d64ea42af86810ada1c4426687271062160489587cd0ade388438c86d1818e1b42266c56d099a05e42b68f171c4214ac6d28415272611448ab8d74899b15b49039431206a1d942668e2d0ae638c2393c56d0e4e481c81a87651c551c9e2b681791e211c862b686890792102c21d87211e22487c71c4721a40e40d48518e2a873f0e7c3938b66873f2dac54386ed14522db416c839f16ca2da439088430e922d9c324873d076a0f5427c9581092e0d2a376c96d15e10e7e5438b6716d22dac324839f16be1bb43938b6d0e7a0ed41ea84f90fa11c9e39b8b6a873f2dac1cf873716d90e7e37d8b6b0c92022416d8af104de16c439e83b508f2111c1cf83d509f21c9c20a4811a49a1fe62cc8742882b2c445fd89b117f21fe45fe896d146e2aac3718bf5290e2fdc39e841507a91fe65558bfb066a26c23fad0870fc31ce4051441593621ba438e856d17f62aac588870f249a07dc92887430a3216cc09995431752294451b433581122042007c3350aa6003c20a849c801f154c19a800e81773c5c05d8de68f9f0d441aa8fa28f4b18c431480c7081d092e32b91df0a76092a3ccd3150b33160c2cc859d0b2a183a2b4c60d0ad11d9e029847e8dd7130c21a44258caa1c0c7754015802a1092364c015106d178600a85e0838b00540e243c3802a0f0a33ec0150ff1187e00a88168c1f00543f04037802a00da2f3c0150f49110600a8440870b00541c2417f802a05fa0d5c015035505f600a817c8ba70054a8b44f5802a13d2287c0151b31062600a818889af005436444cb802a212a262c0150dd5116e00a8d32888b00545ed40ef802a03ba221c015104d10be00a861e880f005461b422b802a08aa1ffc01510590fee00a8b2a87db00543074311802a0c421f2c01518350ee600a8a9c873f005460c436b802a302a180c01513c90bee00a8bfe85f300545e842e3802a2ef2132c0151775093e00a9380847f00545dc41e1802a2e1a0e9c01516e5069e00a8b4c834300545a34177802a2b7a073c01503a5023600a8300810f0054532406f802a290a02cc01513e9015e00a89a280ab00544ba4053802a2542022c0151291009e00a8026808700540374019802a1cec97387110e621ca42d8864b176e006439b902f002a16c41378089040207f4022851b05f6116c1ff80e705860b040f0842f0086019c4a193390631006600a85b10cea1c4400c836a808f) (q (ReplayFast.packedGroup 6 0x141a067c0cf00b204e409b9301004e51eca298eaa819f016428a85291cba033ca1081511b95033e28a80591a123aac067852d1b9608447b8875104721a64065839d04d114a629480588a2b01642968dcb0a2a3aaa296c1511cba14a6a288eaa8a4f03144b691568a4b51549f045159d6a1e5c1778eb880e73d2c79e80731d5d0e1e00d80210dfe0e1a1e9c2e70d0a523c159851516710ef661788a507a61cf41de43d38d120f4c408852487a70f4c61845258a4a150c2a489be8a4b276429e89ca8a2b090c9a645118d021bdc38883a68a0b108c7fe450181120a5418744ff815e19dc20743d38e3a0f4a27ec6170bb913564af89c489a31a8c3ae44c182821c0a25fc0d71a35104e35e84128733032c1cc44b98e720bc20ddc055037512dea9587f4896b1b2c2f0434f8e2a31d20e8c34f03a112c60e293b883eb0d1c3e7419983ea06620d4c5930351127e31d8862877f0ddc1df448181ae35ba1f3c3e7090111ae34a874c889f04d4597443381ae34846a281790b2233440b18da885f30be4364875702ed10365f4892681af035c20684bb0a761c543898250881b035c69084ba81b708cc85140d7881a2282001c0d701b6000c3b5424187d209043d285ae883304d4596440d9c4e1032209c6c50a7d10460a58dca81f303e495b440d881a10440a58dc2882310340a2801106ea372c206801102f216440af88fc881b39940a88dd487ab164400843c180ca391a1cfc5af26650e76034806502ea3aaa1ccc74d0ca6082415a4375823e49fa1b8c17d098a0e742ed931886db4a1c28f434d8466507a19ace4b063f0c7c0b1815f1c210c7e70c81691d2d0c4e09c801484f31bf413c817a854709bc33e42a188b2009a124c59929d508ae32b83350ade076e2e0822a8353166c0bf416fa8d206a2081c16f04de022420a81030c921cf439b871b07aa13e40ed852b04920a845f881c7089a54f2150c4490dfe111ca7f81a0849305bc081873d07aa076c04487370c921c6c27c8415210a1fbc95881c70fd61dd4295826f0e1e25b437f83011482068416b813302e202845d985b30a31076e081873d07aa10540ed841502de040c39e85430112192438d84f907aa1c3c15184470d6a113409a84d50a4e0db430d871f10861d242bc844924be2e9c0fb87328207040c0b78249183e0cd44db424982de1c7440894690ff217fa0b7c10315620a840b782490e7a0f540bc84c30aca0c1674e8f4884930a8412484150e7a0f54051817909fe3d3428c830507aa13fc05181791e9a281433787170892111c0d1430587aa13fc05181791e9a07f43fd83a90c3210aa150c2490a861052124c16f156d07560bc882a82df040c39b8ab08207040c57395550b3207542da810301ba05bc32b89ad03e307dca2b946908d606a20ead55502de166498a8aae82df040c19a86dd2aa9040e0ea816f0e72040c1c5956082df075439c81d506260c7c344826305c21be40b783d50146321c9be81f1175a453451d8535014238f20f8c1f10716040a0f8c64f0dbe0754344841504920a84131831f03e21ce428c42a18fc242220f8c009049256a42828ecd26ae31720edc7e905b60e620eac16f0d12133c0c8c7990e8505be0b789bd032215b43448743020610544dc856d0c821c341c582a1081a0dc429289af03aa257433285a903e2512a0eac9b90d12474c2dd89a50af654c45a2416f882a05bc33089b90f7a17ec420880d253a002432a81d482df10544dc86d9073e150c0b785fb0c82198497187e710d22c5c420834d0236203425c868d03b61f74208884d248507561c585290c82198437487bd0db217ec3f38869108220f458b84af096e12d41828809101a1f8c0ed868d168a100c20985750f62075420c836d06ea0f0457793831176235c47c88de88331344227884d15dd0f4e2a187fc878f04d44ef43a79f923f3438b87190d9d0b66295853516010a8627e850107a906d61998a1d142e14241998a1d14460a840da8a19144e285c2978fcf22ee198433387f1144241ac23242a1944a25641998a1d036a286429882d90e26288c257865702f20f1c1d38f490e6e1cc4795867b0146481c150852c874f3d24398855d29663cac1d3914d123a14b21e3c333036a130a16cca1b036a28641998a1d089a288c257953c836b28940da8a2705b21ce450e42d9942e280c51184b10c1a338450d41b5944a06d450e873d05b106d616c856d0e3a0b9c0bc80f703690b6616c8333944a256436e8a0285b3288c51083c708ca17e41998a1d0a660b621e3c71d0e860ccc1e38a1b0832285a1e3c6fb078e21041998a21144a144495d90e3142618bc1e9441994461ba45a043c7a44a0cce1998a151442285c5118a252b5e286c33086e92a3d0cce5118a21143a0ccc2fc8a170a6e1e22199ca1d142a288c510846f08ca53bc2ac85f1143614a416cc789142d0a4e2cc8fca837704e417141a39386525a06ec38b0cae17b4aaa86dd0a2a037495d81a303ee519498a82d5021e47ac08186e90cc2547c34741a38716555406e92bb0dba17b408786e90f5a29d206ec3c70376555428a865701ba1634a9040dd878e0decaaa81bb05b21a241c580dd0346008c7e9813704f2039436e865728661adc2c6855f26ba48ca0d1c08f01223f4c28a86dd0cae04ec0fb946504ea25b40d185c10d0e163435b87d50666) (ReplayFast.packedGroup 6 0x3004783823105d23cba02fc23f016a379c71880b71e2e083477f80bf03da1aac1b3804b009a02cc6a481ab08b6017c73c8ead01b209a41b881a929a603d418587630b6a1df40cb423f847e02ec5828d49016602fc11f80bb074a07cc1d982b5048e15121d9c23f017602cc98d43a583e601d46a483a5012b0ad404a43a58cfe3fc211fc0bf1a920e9432c823f0b5e0cc211fc0bf0d564e3411f43a59a9202fc355823f271a24dc1ee83e90d5607b41b389770c2502fe6a48f43017a379c1d283b3017e0e4411d87510422083411780750166344c40243b387223d0c05e93831bcd0e967a180bd1bce02fc0f6903f0d5202fa1c8cf43017238c21adc48306f10c8e3158322863f09bc16881fd160a0c02097ce73025e051c76b85731db50c6e2b6831b063e141c39782e70cf21d0a18fc70f06360c7c18084bb05aa09ca18dc63106b6141c18d945c86b718c4956431f8636141c09f94a905d20bac1be937519ca0e9400b431b886a1c5c2b6870f0e5e1d0c33b86990cf24534173831b00ee0c7c09e85dd01da0a542b8431f886a1c5c38784e3052a09741e2431b8e5e1d0c4b686770d3245343878ce517d2178c1e2431989820b2417b4301948e33142b98a4485ef17f446e838e858b183426142c3a6ae0c9a160d309119a23ca148d3372b161f92146c9b5076639ca13cd24d124e16fc450414b84f23ba40a58df084f3055c0a78dd2834f05e407b831a825f39e42b98e7481a31a4c34e838e8033034400c858d01ed006606886a10d5a04bc00c88e3023a0f14094c7152242031c30284fe8033006421c8437031d0066350869704de1c540688019059e1b4414d805c80331c5400c812901a204bc27a87410d5a247413c828d0e960b240d3428d89ca0e8c28c4279a2421fec4e041a7834e016a068c26f0b4a03447ed8fef0519006637c8018834f0bac4228e2480331c54044826f02f600640d3845707ca132c35084ed04fd006638a808904de05ec09780190c5247f41684019825e022438a827900320484379401984f21cdc00c82910e2a19d439d90d31cc20b0442b86d129990b06097808900321c54137817b0e763a3433a856307b609fc1ef82010d4e1cc4566883885231cec28b4279825e238c08e81c884af09bc45382d0849b509c03e821f0939079e38a83ed0406009a097c26f01121c541808379041651a4168808d0e9504a61378129051a04bc14881e7088904a6094858083e3063c7d441ad83d60fd20c7c2c10586010a08dc657135a4c540f8411784ea04fa07ecfd50a2103e6874922d26e208dc326861c81e729ac0508be280e30c7c0b5816d02ca382a002c101000a05d406894c50782093c038815702aa36fa038c00502ae01c4a5a82c5298a0f0412781750166030c00280f302f216442ce85a301f236ec07e81631b6903f66e0811b1b72075c1e780390ada30fc07e846f022e323c2af93150631045e1a884170a1a1d5207ed1f302d236ca07cc155000903ce0ab81551b5501c600281790b2253141e0824f020200be0ab81551b8900160bc85910b3a05d406194c50782093c002802f2b563f9c6d7402f82f216442ce87c8800b05e42c8859d0b46166c0ba80d1018602cca6283c1049e15b416294b5000a00bcad580f31d0e3e2c7b98e491f0e37c47b4802b022e0d4401c83cf03ae01c412b841c81e752d4162817902ea030c2ce857b02da390a071c16d02d6384a017c43301e603e40c783f9005e3f9c07e80e300460cec6ff8278831f0d6c20384f302023b0431d862f0c4209342e840f9805e3f9c07c402f9dca3742002c1790b2216742d1859b02ea034406180b3298a0f04127856d058a52d401780f3020237443ad84bf18ba0fc42ac803903ae0d4417b81ad0dfe00140c7838b082e00ac0148dc2800b11bc3ad8351097e00e424d8d7108a60e4418a838b082e00143d14391897e00e46478df31b0650da0d6c35b28f6520418a81ac85ef05e42ce83f10b461d6c2c8856d298a0fe45ce8ff3031e06b417b83be835b0d4425f8039191e37cc1c881631ba9063e3ad8351097e00e423793ab191e37cc3aa839108c103ce0808480805f05e42c8859d0b46034406183c1298a56ac61f802f0b52063c39f93150bee2f3c18c81ad01e6495c2a58a4a805f00bc74281511bdd00be61f802f031f1cf42af402f8ab21cfc98a85f7179e06b40178593063212cc46380f300e2088452582e702d209d42a182c906c2033c0dd82a5031d166ea6283c1049e05e42b694b50b3516a61e4833907a1166e25c855e8b2737b46fe8e031aae31422bdc16d05da38ea2bcc4a3123e00c22bace1b02d23a622afc97d069e2a022acc11b022e3a3a259ce531c0e393471a87b71cb111862308dc2877f0efc18a42c587820b12171cf8f02d239220b7ce2f1e0a089478a406183ee51741a780c903ee1c5403b91db09764e743cb945102f205d4a6288e3025a49ac2d28c3f15ce0b8c09e816f070e4c542598b5106b6156403042e38cb20b8c3c987d480c33dfc0308d0e8ab30bbc74181551edd0b8e7b882e3222505be1e0816e8a7b250463e42e39fc20b8c271947a869f2b9c0fb8a07069e1cfa299c7b3299914be13682908a5b4c046c7427f8e2209fa17fc6290c6214b41ff82fe8a5b24ac26045299db6051c4094515838a03da283cf2b14a63cba1cec13f23fa))))) (q (q (q (ReplayFast.packedGroup 6 0x188c32a88ab133e133c4e389b9060e1524165417d81b21cf402f86e1021e0224a1989d50cc2525c2a1883d0fc60f1c4cf40f580be133406c873d00be1b8407a899f1356206c84640f592d225b44c740d980be1664926810e80bf1cf42cc80d90cae493407a86e9156229f44d6813312da282c3378a512a3e2a844d4805e81b303d439e8599262a1ba4267898d02fa259c52a883f12f20ed49fb826f0c4618fc38285f101b254d20bec96d131903d62cc80f5122a1afc32b924d262a00c406e817d12da07dc8c782d5023647ac98989a9108220345048a9f2b862a3a0beca79290e0ccc0f982db23d503d62cc9315099e0b6c44e40eb85423f2a06cc6fd0bd60a142be40bf81b202fc17892590146075206cc0bf24b20bc405181791e9a14dc29a8acb1e1e2a6a05fc1030a12140c2868b7d2a4a2b0a05dc1e3179a150c5f140b78042006c2b08044816b1c5413a82d10c5218c431d840f07f902b64b280df00ee1b147fd861900c603bc9f040978e7e00c43a2409584562042043d14d01ad0206369827701d60ee202fc59900622b1c53a873f01ba046a027c0871bc5013637f8478806b0f5447e40318e3a16e40188739163500c602682b90062072439d8739006a1be417085990e221c7402f80810aa2262c8e787950d861bcc3b79207009e16e42a28a970a8e2aa2040c2e1009a0ae40e48275059e03946c482cc80db2fa4471405f8aaa2d5a02dc1cd066a1ac470e404d809a16445ab404d809a2b9c39c897c809f09bc202404d96ae0134170902f0aaa155c17091850e761ce40fe918704c619ac08e805a809b013417080890e22013c3ca86f50aa2158449e405b92d6016a027c2e12a561dbc02787290aaa054c2d8404f98da40ba026c2e104de0b4c3d080890e76166439c8711009a00d48c3404d84e6004c5f4868b1e49012e0af81631c2500b6016804b0722352425d404b809e01340258f07005a02cc6a480810c4618c41cf8e31016e3c5c0ef8268809f013c0258f07005a35240f9805f1c6202dc07a8f1680bf091415a93a0809f01340258f07005a35240278e31016e3c5c0ef80f50735013e9c1802c809701b471880b71e2e012c3f9806d1c6202dc78b802d0096013c1138f2f009a352402f82051dfe02cc10882090d72175c56883d9056a1cbc7cb407583d609a2027c04b00da38c405b8f17005a02cc026804f041a246a027c05f1ea23bfc48387850ef2013ca168f34809f3bfc483878d0f721e143bc804d00da38c405b8f17005a0ebc0f780b3005a119c1e4835f075e3bfc0368e31016e3c5c02f804f1a9201d48148f3b15a21dec1924075812e4e442da8194809b01b471880b71bc1012e0368e31016e3c5c0168d4900961a9434d825b00f20252025c04b1e4601d4110806d1c6202dc78b8403005a013405980810d0a119c79a81b70f1a1fb40568f490b7a303a056c02d00be3d4438081d128723bfa025c06d1c6202dc78b802d1a920e640368e31016e3c5c0f58221005a017c7a880b30c461a1433c804b1e7602d42338f35015a06cc0c081831dfe08348e140ad8f0a1e0c17a80ac816b06a47df40ad83563d24016805f1ea2013c7a6845d1eee0c3410685b71dfd012e33f86790d0a18c431181ab1e92012c0598d4906b21c9419c833d1ea60f642e98f3505e611bc2b681a9071639e4a6987a880eb01b471880b71e2e017c02580b31a92175c56883590102188c31883e10e4a19e419c833d1ea63cd41ec801f05e611bc2b681a907163d34056826500e902b679a8e31016e3c5c016805f1ea23c8c04a820d1dfe0364a164095805a02cc049408180da38c405b8f17005a35241cc40758b1e3d22036c02d160a01b401680750166352404a806d005a352431d876c80db4f34016c02d1bce02d405d80bd1e860fa411d808103521e3c69e402d9bce02f47a1808102fa06a403680b5017600b437b80bf0e6900b602f80bb1bce02d405e8f4302fa01b4040919d016602b478394d7032e1ce40d88ad1005a305a0d8c3592469065e7a887011e4607ac9b88fb0817f086469e406d8176379c05a80bf08d23c1c05e8f43192e3c8c1318221009a52f477f818303621e343ef822f04765294036808103523d342b6805f1ea2012c6a4919d0e7e1c042e790451e6a0eb418e40bf9bce02f404080b50e7e1b747a181a92b264d3c6a3408182fa1d0c6f380b5017a3d0c040817d0176352405f86f926fa086451840bf8876196419840ad83be162a040cde7017a3d0c05d86ad1bce02d405f8081016602f47a183dd015a08846a48627017618bc35d8f0700be013c0268f65087635b479d8ad107160e841d18f491e6a3d3417a845d06121f143d540bf9bce02f47a180b50176352405f819704c6108c1b64197817e379c05e8f43017620840bec0bb1bce02f43568f42817f379c05e8f43016a02ec6a48221046608ec11785ad1e0e147c8578de7016a02f47a18f651e7602ec02f8f511a920e2c1d683b10ca23cd47a682f5017e0d947a4845d0d661eac3c581b30302060c6208efe817f379c05a80bd1e863d9479d805f15a202ec7a8804d262e0f249ea938680bf017c05f8f17017602dc9c18e30817f017c26280be80bf02fc11f8e31016e3c5c0be80bf047e38c405b8f171a92017c79180b51bce083477f80d9247a3c1c07ac2350731036611087770eb2) (ReplayFast.packedGroup 6 0x10bc08384a5236a45549c989f727a646b46ff8fa9027e4164164810312da481c4129457043a142427e867307763d32016c003231e040c27d8052803b002407f801d00a600b4022805f000614640bc81970315011602f8003005a146400e8053001205e407f82e702fa011433c825b03e6015c0de824a808b159c2ee8d2a805b0074029805f02f2000c38780dd005a0b9c2ed85670bba3b6c20c870f0bb619e42048766805b007437f80530e1e00b4318863b03e6179c25a848502f6011436f837f065e05f428295830a761c5ca9b402d81ba014c004870f005a16cc0cb8044805b017c0bc80030e1e00b42ed85670bba011476d82db0f35014e0fb82d0805b017c0bc8003090a1064393401d801203fc32b800300be1c3c09f945b1b1204f42fe8085231e01dc03e892f047208740f291ad122a1a6428c826901ba034c8fd805f02f21c3c00e83e70856339429e401d80be05e400185dd08550026016881104da493404486570006017c387822b0dee18cc09f800908aa114c00e81770a321abc0f0939f00a6197a022c00300be05e42b385dd1e5d00b60228657005a1854926805f0e1e007c00d81f903c2087434c820700a6125a022c02d0cae185438784dc805b1c3c1bc801da49a000c02f870f0d8a11542298009004e023c28c4009804a007417c40038012017c00180a2801300b4094805f02f201140378f4d169e0022037c003008a017c03f81791e5e00b4228870f0a261c5c193842b052a39e40a3883a808b04a429b8535005a114402f8179000601fc0378aa710a61bdc39b8a85020e10ec548850b1e523d0438b8e7306c629ba016c129000601bc01685310a6a2a62016c00300be05e4094805f09860c12001c60d008a1be4016805f00de000c0bc94a90876027405b847d09c609b438782f109860c6c04182bb04260a0a04ec05f02f21bac25c408380be01bc21d817905e2130c180404580be000c3a1402d80de017c2b4805f02f21cc4001808900fe017c178855b00de017c2618f2b10a22fac205883322de10ea001c7370302183403f805f0e6e05e403782f10d223cbc324870f0986020c7a48851244a210c3b98003115e00641ff83e5063604dc17b400380fe017c0bc8f2f0c920224037870f070a0b9c33c9461067e3cec0018709008a13842768d2c80073d241a3803f1e5e0b9c110802d053a0a9c15489e702263c1c756800308ea3b6c0b88105098202743a780df00564d82041c4c30d22020a022c679008902de2708442808b02dc1c784c103fe07ec02240098a161424004407f824e022403f805f030e137c274847d212d061e02f8179024e02248b7807f04f2136c23e807f030301bc02f8568824f01fc066c05f014501fe06683e505aa4c04a54946529263f1c093827d00de01fc32480550c0a453402f817905fd049e03f80cd05aa4614037805f02f20bc439b860d00be130c348925f1e91033602f817900fe0bc439b806f032e1834261869105b6020e0e38f4880ff017c03f808300de52a423680cd024e04a602f82f0824f017c0bc806f295210ec3488f42819b01fc041860d032d020e03f805f00de52a416a80cd02f2020ca8c812722aa4e4c8da82691b9d049e42a805f00de52a421d82f102f2049c38b870f0f0e1bdc05b85872a321c649ef896f041e50c4497408380be05e416a82f10876130c0414127967a1baa066c05f02f2017c162805f05aa0bc403794a90876020e18d8fb080ff2d5c0be406f80be01bc03f83810106033426f934f2182037c03187190e8619dc260863d0032455c32140cd80de017c0bc807f019a04a41f240cd819a017c0378fc901062fa40bc807f0a26060407d8127030e35d417d86c5055a018c034806b00be0b9c1e982b3106208f40de861e830f017c0bc81288303017c037817900fe0e04010801b008a04a602f8186819b020c02f80a301fe11646ba40838106017c037807f09861c5c3a1867704160602041c07f00be01bc0bc81b102fa06cc04186770e1e03340c489b5070219241c7818f03fa04a417f418f80fe01bc0d8817d0366020c33b870f019a25bc0c4c05f02f201fc1c085c52aa6065c173888081070e0433b870f0c920e3c216842700be01bc0bc851300320e1420d89b50106063c0c441b380be01bc0bc807f0a2a3f640518811201106c60d8853b00be0bc402f81791fb233920d8c05f00de05e403f838105e203f40c3c5150e8503f618d83fc80ff01bc2ae868107021c3c03f8f0f070a1be438c8717071e02dc2f3896e80ff1cdc2ae806f0a261a0402f808902f203f41c0870f0e320e3c0d88d7505f61b1415d8187008a01fc1fe8831090d06c603784e308f901be0d8817d00be05e403783810c9219dc07b84f309de1164260406f80be05e40d9838100be1c3c3248677071e03dc037947b099506ce0be81b18aba3c3cae084590d8a1b4c35e87371f9a017c26182f10702157427986810e1e05e409d84c1084a10d403e8657106223cc29f835912de1ed436d41ab80be17920c0c70f0301065e16d8a82832b02248c280e724a1060e59b8b42809b0134a5c40fd81fa3f3438b86c083031bfc1d3417d80be1d0a07ac44b089a2aa2040c44b0345017e02f85b90062020436e89bc810300c402f8e6c809b020402640d98a92150c1de405f8b324c5406c805f01ea05f44d4854f2b5e)) (q (ReplayFast.packedGroup 6 0x28ca006c0030b22154c01b800d010e01d4717405f97d2017a03ac0030aa615340508075026a2f3203ac003014200dc0068553010e16442aa854d00ea2fa4880813f269e022476084490cde111c0d18bcc80eb000c01b800d0b223b6400180370a9a04fc2c8800d0aa6021c0498645194e0b1c022858900ea05bc14c8d228127320c6534045828210ca006c0030aa61534291800d05aa024c8f188430ee6026c0018553008a1e9c2a68591012a053c70b4045800600342c885550aa600dc2a68523013a00d417380a3014202dc0578063008902de70b814d1b59028e0018d0e813b000c291854d0aa6003404991e310861dcc16a809b826605c404ac0a11a1d024e001854d0aaa563400185551849011638a804480f3000c4658e8880eb4174a2d86ff1906032c03b8965284205dc36484a100f2024c03a89db1f51024e37f850f213e0cb4133407980d6481c09883390d521b32006c0030b2200dc03c8093001a0b5c0c5400d8a9a04fc0018591006e519400640938aa601e485185910a9a2fa4009814128b6417406f8027011f0024041c6990d4617f203cc0030b22155401b854d00f2020c5f48ca71906131a041c13f090a2fa40c540798006154c2c8808305ba16342c480370a9a11bc2b6808f002655ec4b28e6f005627ac795845f00f1023e3d3914d1141020e001858d0b2216242aa854d08de15b4ac6894f12a601e616b8f0d1d423ca4795825304aa04543aa406f81ae4402032c27505be0ac202fcc830319011620983790201002604b8003801201bc001805f0a3202fa004c06500de0224001870f0caa02542b7808f001217f4817872b05f900260478009010601bc0328095096e098c02280030402080c1f5809300f221cc658407980de08040328009011e0fac041809500f219541da826f00064f841db806728aa450c8fe882e8127023c0998065011201bc04a805f05e212dc03c8655076a13e400181030106002426a8361052225a2047c06f241e025203cc06500de19541da808904de020c00480030e1e01e42d8836b034203b4a34831907d615bc0c840798106017c6b1406f808a000c09f80830012023c13180950d0601bc065807880df023c02f809505e2024c041806f0012182c03280890e1e410429f86c70e5206b45348300812701940418009136a2fb4ad3408f811e0024a648c2727062fa4308408f8106017c04d81290126023c114409b8012000c3fb40938012000c4c2408fa67a0bac7684065801225bc02f80a300ca020c643874280cb017c0418009019a030404a80cd239e020c004895700be01940bc934f1961019602f80830e86002404993e100ca000ca2d805f24aa023c05185788127017c041809d0e8501e6004870f0136024c32a8078813b0274047805f0146128a04ec08f012a1cb46434095810605f2047c00912dd020e39b805f05e202dc069809d0006017c04180950dd219240048973076a13e40478a1e813b000c09f8133013a020a069c05f012a01140d580b70012000c76d87f7034e020c04a86e9008a06ac004800312e634b427c80190a52287c253831e816f14dc04a409d81aa040a04ac09d0106002400189d9026a14ac06a8094813b017c5ee8082812b00244de408f82e61052041c10f0c920ed404187370012000c02f84f9012a11bc047810313fe0bc492f86f10afd025604187370012017c4e389ff05e226e404786ff0545023e004898e8107002400189d480df0024855405784821dc2016c7bb0435002602f82f1005a000c02f8bd30011007604688730a01002602b806f003a017c0bc80a300124bba037c05700be05e4051800925de000c02f81f70012512c4524057805a000c02b811b00be146202bc05f02f2028c0048003027e015c76d852b14e9015e001844f095e29ca016c02d008b017c0bc402d80be0bc40048003005a0114257817302062c3a022c00900be130c02282f10cae000c387805701ee4cf42b28ca1012a39fc79587290e5a04fc1758287071e291c1048c2680af4934004800300be3d24452822b027e0b645238377011e1e0429d80fc805b043c02b802d0006017c00484c30e1e01bc11581f7012a16cc29c8f4880df493402b802d0012017c26182f10e1e01bc523808f0f020ea418d821304da1c3c14580830d8a0aea041c0890e1e0a5a037c003027d015e016800900be130c32b80030e1e028c07b8089249a204404a87290e5a050c52383a904261efa016c05f05e2000c087802d0952040c58c402d80be0bc40048003185a2c8c115826f005a312a022c05f02f2028c004800305e2130c74e8f49114a2b9c00ec0090a6229ca004c01d0006045c02f8009003a1afc05181790d8e01144da853b003a1afc02f81790da61c3c139825d00b901163878608803b007400486f700be028c083873702f2195c001870f008a46d48aa939300ae26d4493853b0a321c5c9cf83a902f6226c241817704d2100202bc657000604fca2d84b703ee463c13480e7235a085a022c01d00121bdc02f80a3020e1cdc0bc82f10cae000c387806f0806015c340838300fe011428c892680ff516c09e80e5163d01be02f81790cae000c18d8435025e1cd438b813f28b6039a02bc05f02f2000c201843b0b2e01161468926803b002402f8179003a115400d80210046195c001870f05e2028c37f83870216) (q (ReplayFast.packedGroup 6 0x2c14ade80df0855001e0058357053e002c00380db06ae003c90f82a50a89003e005800701b60d5c121854527de202c01881c3240a054a005c14506ea0d5a003c03d000e002c05281511e0d002e01f803d000e3d8c1f980b500163d7c0da82dd1f62228a005c0b505ce00f400383570062202c783400786ae0a9405a810900160d5c14f82ab26fa001c08e800f051200ec0e1801a8077223401d803d007e119444888950cce113403d400f809202940ee835702120a7c003800f0a8a047ca62804280930d5c0848007023a006e58284890186251496e400f823a03141198945160a4b74244400786ae082c24583e307e60a7c155801b001e4df405a81d30882029c3b78c81090a001c0248f751f1a3d5c7c887010325074e1ab829f03be074a105c1df007e3e141ab829f1ef60bb47b64153807a00fc23285df114505469ac8356828b00f478340b5821202d41f184c7007e00f47b182a506ad02d608480b50186051205ac109007a02d480e82431e0d02d61ab8109098e02d414d80c50ae1051690280b48213002c524835680170d5c01f8381028a434400580c707c606a46718f3a801705147e48381007e042400580c31e7504261ab81451f9205441a68153021201f407283f30882074e940854482a3054c0848151028a0d5c01e803f1ec6126419781d3055d054e08481451f9201f41ab80e5007a00fc14f8f6307e60f8c296844082a305147e4913d06ad05160848357028a0aac14f871317d212ec0a88bc5069a15120a8c7131aea1af43618488828b04241c0803d06ae054c27b8bc51e0d04261ab803d02120474152814505be2c146f581511cf905161ab8109054a1c4c1ab811d007a39f425d913d1bd6051476f41099f920d5c14d8219021249fc2b84209802627e432241d38626074a07dc1b301ab035428680fa81bb06cc06e420787c6487a102c62d0c7231ea0ffc6fd0bd107ee6e781fb0b3222849ba8ca683f7002409880f7139902066cb808100ee4f6a064c0c90c6d07e60d9860d017507d61718eba83371664098417783ee1c541bc8257033605da0efc0db018a08cc0ef800f269907be627830e83db07b470d81651c9107b60b681631dd1012e6d7804b0ae9073669681cd1c5d07ae326807883cb166427741e3868a024c0fa8faa83c31a2400441d58b3203f20e6c1631db1042e2c8802380463b1c2388ec88047008c7d784771f49008e23891a48037008c00d810b1d7d07069cd81cc801f003c0e041d18e260a84364418389ce110a001c0030305073600183228177000c05d41c98006157a0e3c00315a501060018040837b000c37741b780062d520d9c003223106c60018250835f000c57641ad800647620d5c0030641069e001832a8347000c1d541a1800617320ccc00312f9065e0018a808323000c303418f80063bf20c6c0031d61062e0018b588257000c0954189800656920c3c00307f5060600195a282fb000cac8417b800652720b9c00321a505c60018e888287000c4a341358006252a098c0030e8104be00188c88253000c43b41278006297208dc003141d045e0018bc0821f000c644410580062e82081c00317bd04060018c4881ff000c59240fd8006146a07dc003184903ce0018c9281cf000c53340e18006313206ec00317c503560018ba481a7000c5ae40cd80062bf2060c003173102fe00189c8816f000c32d40af80063082055c003137502760018b1a8137000c28e409780061b9204ac9270e42329a049c35306aa0d22043c0030a41020e67c8273097632141564081800612c203cc0031321017e13b8198806f166477d400d800600dc2a9859100be020c3d38079001a042c880400d829e000c02f8591006e249c2c8805f0b1a3b542a980830f4e385c291854d001a020403c80e1010e000c4be8a8103e60b42043c00301c202241fb8b0d1a1d01e6001854d006e154c2c6808700be035c29187a7006a1e9c07d806b00c601e405540878006017c2c685910aa600dc2a6809b0a4602040438493091a249c38480fe810f000c0a78e171da63b541e68d0e81031c5467a8d3f1a22020409a8b008107000c02f8591006e2282040cd3b079a330202fc0030aa6153402f8d0f000615342c880370126000c006854d027e164401b85530b121634040808705be1912040c00300be153409f8141001a16442c485550aa600dc044848f04de0fdc7608083012a11544e78bcd00062f645d886670101025609e8077194d020e00180df0106025a043c46f0f4e44fc90b91410166037c64f8b0b199e3aac7a3925506a2333473b866303ae21d202fc003010e153401b85910b1a017c82e8141001a154c04b80950112020c00d8455085d020e09f8141027a485c0418c04812b04fc37f82df00ca495489f8644810f000c2a680370b22163402f813f026600342aa8523010e31bc91282db10861dcc0b886ff04ea0b7c4f182b71e52318c0d783cd0bbd017e24a8c8301ca2fa46ef8ccf242e0f3402f408780061554303800306e6140c0a081330a4619b4a4b883d0fc61364223837915690036043800d0a9a000c04a8503147d02560018a4e810f000c2c88553006e021c04a809b881a440204ac0030a9a00dc2c8809501272fa404940958006153409980370b22154c0438e2f001a1554291864505aa01d400180f3149e19c483d40758006) (ReplayFast.packedGroup 6 0x24492a896300a60004a2b80db02121dbc19e8c9513da078c0aa8f1502de095a00cc27503ee0b440f080f128ca2b9c0cd8ca71ee208d406d81450e2a07dc068801d0b1216342a6800905be4ccc0018137027213a46cb939d010232ac0ec838b0ede024c0d0825d052a04440ac819d062100260fb8219001200642c8801c803307dc38a800901b20fbc00e81c101ea071400d80d915ce000c0fb817122024d3ca2b8019111e329a00dc1f704ea006c64182d08037007400480031fce07146534009803a519416f8ae703ee1c5406c81c1014a066c004801b0042019c11c803e8043007457380a50012183c07a81f70e2a070400d8123042e006200dcae703365194010801b02e22e42010cae7033605c4a664009803a07dc38a81c1014a0024113801d0006519416f81f70e2a07042d180a5001203d406c876915ce066c11780b7296a4d6409280210dfe01fc0b8804a8043066c38a81c102e21f240218068803b2b9c098401b8e2a12ec00d4019a8ca07dc11381c30e2a036423581b9003207a411a819b026200740109277033a06141cb80610c1e4d0ca2d8fb70dfa08fc2f7848b080100760fb945d0e2a03640e181f7044e11ac0dc800311a2172c00c823500aa023438a81f7044e320c25d8449003a084c8ed81711a4500762b580610789006611a800303ee1c5492a82751f8e0a741058f7105a2516c12884d6800707dc00e82270006238c928807703ee40bc0448715052a05dc14e80ed01de0e72001c01d03c2006412d871503ee089c25d877f24a240bc0e1806d01b245fc0ca81310ada066c03b82d502661b8c06f80ad12ca200c3b081f100aa18341dc81db0dce071c06885230b12197406d82a70226076461c89ed03c651546cb838b1786000c20f81810f861c8c3a9883d025e04a2001c9ed0ada023c00184bd05de3c62001c1290006049c2fa8072825f1c2c528812f0445023e0d6810314a2039a00ec0d924a21c540a2808f046a076c0fb902f24a21c54a2d801c84b7514c0308c91296a0494471406d853601b2111c753083a1f0c050841f1c3e32f47108e2f071a0e4c11141d9a0d20cf40338cac82b330e42b68cab02b2076412c816f1c762b8c03a425982aa39aa0ecc77f03b2096c12c415982b20d0a12dc77f0ea61f0c20f891882b305642fa887e84af21bc12c42558f4e3ecc00941f58946065a01dd47b0075059e859804f066d038e0fa80e31cae059c764425382aa310a128c8d10ac1025609f81410d7a1b142718094849b02a46fa405980b205b4706424b823e0012123c567001a15aa122c0fb039905ee2758551038e0b9a064c55b02f50026064800883d707ac004424188f6002211fc601001100b6016800880330064004423d8b0a0022068c0d10011079e0f38008847709fc004423989fe002211bd523001108d61ef8008808f011c004401f803e0022119d06b001108c63218008845f0f2c004422b9e720022114c49f001103de07b8008844f281c0044221a7b2002210fce55001108762688008843742dc00442198e8e002210bc50f001108566c8800884272bec00442118b860022107c7d30011083631a80088417189400441fda1f200220fdc807001106260c48008830f061c00441f187da00220efc8bd00110776a9b800883a7203c00441c9a93200220e3c5c90011070ea368008838316cc00441b9a84600220dac1b90011068e8868008833f42e400441938c0600220c8c6a90011055e353800882a71a8400441518d3a00220a2c69900110426349800881f319e400440f58cee0022070c6750011036e339800881b3193400440c78c960022062c647001102de12f8008816b096c00440a988620022053c423001102962148008811703d4269408384da07c200fc659003d01ee0188f0280d300c4736405982d62af2024c0310321010e38e80d8803f007c1e140418a6245da01fd30f0b4d00ee34082c0804f1ba43788100802f39a473d8e71220e176200ac059038a0f92007c54701c1002e25d89b517d2389c00582ad001e031411b80f9015201a49bc400f8976002c713803f0b320704523800f0392005403c8ca9159e0854043828108fe29141738473008203fa00ac3e501f9002e01f8e27097601f406f939b10e604ec0bf84e509c6002c4e081a5043e068c0fe85af06060ec400a8027059a086412181c9069e09ec00c819f016d002e03e80df027600fc9cd8e27001e12ec00b803b0a0e010c0e4816b2912002a021c07d01be149c09d403ba73605fc03e80df027600eca0f9489038d00ee03e80df273605fc01d813a802f389c25d821900fa037c09d834f007e4e6c0bf899b002e4dd4177837c807f389c25d88a1187e01f406f8027027614b410c834f007e4e6c2d38435133500fe71384bb114201f406f8c3f004e04ec1009121007b1d2c004400f97d212ec007881928a200f40ab859d01ad00f640c8dc7029e1674208400f97d212ec0078dc880770d3c4cd400f89762fa474a9375001d006e10c834e801f2fa425d8e9502ae3aac9cd8ea902fe01f406f813d09ca00a409d8ead0226006c06389c1034a087c0d1824d03fa17541e48b271d4a3b0c75183b1068e0d2c194846301161ebc007874e80373a540ab8eab27363aa40bf8ead1d4e15cc178400f89763a54813834d13d1002e0058921018a2c140fd400b8106)))) (q (q (ReplayFast.packedGroup 6 0x4fbc00587130b46006c28080e303660b6c0038f8c8013002422881e5001218340cb800502724aec00180990dfe041c0128787194d00260048025000a44fc0d2806700c61324307400980520024014805d005606a40548df50a6500ae014805d0c1e166429987130056000c665402b832e3ecc04a8500805300149c291f30c1e018c072871300523dc42c38f9b007900a6002938502fe047465340258056009412481d300fa1c4c014806322ae1d7c0628097005a1144217402d83a60924014806322ae00ac3af815100d60094108833b037e4e243628292805709240e9807d0a9e1664a3d80ea8053074c10880a50a9e166493f8fcd261a169a00dc0d5004601ea00cc1030142039a00bc131001700c4005801182f203da005c00501c2002c7d8400980124bca005c00b01c2061c38886f9032e07ac008400b82f2006400b82f100161c4421a815300ae063415e4019802e0bc400580e10e2203945e2811d053647cc0358063239e128c1529157003251ec21a815702a6535c2fe803b087a08f42f38271032d006607082a90e22138c38481f4802f038430681f480230224367400b898611442ad80e10dee002c22181f480171c4426186f701c24a9c2ad800b002211448da84ef0476061c9cd80c501b2171c297819680230324261400b81c2130c953855b07fe006a003cebd1f123e0c7c2811505ea11d4a0240058032002c002811f17d200d2002c007000a002c0088599009605340a4843f189e38240ad8e5e800f002c00b80110976389c2ce88fc800b002c0088019000a168c77b40058032005c0058011005600142d28ef3017202f470e84bb1bad0016016800b003200a40038011007204946278577000a375c77980510f8e15b40f094d1006d001600c800b296a05d477180c303ae072c7738edf05320a7c00240398032399c0088155006d00d60088599078253141278034805b006408c81151cce2fa474d402b8032002c00883510b4a3bca014c02b0052399c6278dd6800f00e40038e1c801f03740d9800e8033002c00c824b00221664005801906ea005c044826d005a1834248803103fa02ea016c08900160dd400b86c3055200fc0f64019801600442ce801f008a002c0618175025a004464e8031002e12ec00c94c501ae069c041849d005a090c1038d13289d011600f804b007f004401692ed0062068c05d402d802205c4018950f03f2035200fc197003b000c0cc40198032131c0cb40198016001415f8e27061d005e00e8d2500321c4c388800b002e2a540d340178e2a065c36594b502ea030c00b8cbb02d233c200ec7150e2606c200cc00b003235fc692816102ba33541ba8d0c8033002c00c816502c6057c67d8375198d00660058d1502d605b467883751975002e00580190459002e008800b003a05fc0e68031003e05c406a950f206606cc696401f802200740bf860f00160734409879f25da108420a80a30a8234b200ec00b002216540e6859f00ba09cc00e819704ea048c40980f1240a007c00184c9051e345c1b48261043e0b4200fc197090640cc473844902e2025c93b82d104060c4200ec12301120d6c15486f280331664008c01901fa007c00e817917d2006400884bb0256073200fc1790e22006400f85dd1a91007e0168019014e007a016c7110e2a007400c8af7121634942ee8ecb1016344200fc09b02e6011200ec01902f203f40958b9080330f9400e801909ee1164228810d02422fa41878196803b05e402e87130015006600c8179070218bc3138713055a017425d88c501620f948ef8078803718340cb401980362fa41bd83e5032e183408692dd00c63dc400c401b81d2063a00cc0870021005e23e808904ba0a94102400980b248c2002c07100b5000e000800915ce02ec0018ae728ca0b7c52f82d5026606bc002907b10861dcc7f6811a800b000c573946505be002416a81af00ea478441e87e300022b9c004800328ca0b7c52f8133048e41748a687150336001400b801f027a4d3c07280ed171a53141e08061009e022c54d401781b241740fb8715071200b464191db2999001600080090145000606c800928ca0b7c573800303ee1c5400e819b003200142a685910b1a297c8a68139000213ac0a280db0212505c01681d90ede006c01f8017008e0894734404784b23a0201fc003269e297a00dd34f1c09001600c8ae70336007406c800928ca0b7c001871500364b0427884f30586116431780b11026001496e8063007d006e573819b28f6006400e800928ca0b7c13a8003229a04dc0dd8047009a0b0c00d9360809b329c7f38532808f2b9c0cd947b0376017ca32800905be45340998019003a03640018715298a168c00285a52b560184031811f028a06440b380470daa07fc1a08315009a03ec029c3950379013606787c902d2381a00ccae703360074004946505be000c00c921f298a0f042d18591000a1694a3d811f00c2059c1a0815502160f4408b403fa5824bb4279804b01f63dc401a401981e22b9c0cd801d0012519416f8ca72666006401f92c11a5a4bb4122403f95ce066c00c947b0012519416f80f1194e4ccc00e8275026e06ec010801b803609342d3402182aa533200dc2a5009a207404b40198012519416f80f115ce066c6539333003a078406c8275000607dc2a6858d0b12006403380b30196) (ReplayFast.packedGroup 5 0x4f8c2d285a300220dd403e87cb057e2c8403285a103921bfc19d8315003605c40118043072a0d2a008d4510b4a000c9f18031033600040038011003204f40428231003a00bc3e4401d8062000400380ba8033050400180ed003100462d2800327c60024018819b0002001c13a82cd1b1249c4072817101c5000600480310002091ca2d905d038a00342c680030b22004465380df03ce03141f5801e802303d482e81412706524ca108c83223a07040ef8189059208a41ae85f280030714006858d0012050400184e909d600440f080010b22002c10693e100c647cc00e8df9003314040cc4011838a163400181e10a4a002a004c079000700240018197027e1834008891d17d20c3a008c0290012006400180270b1a04fc01284df09d600440a081e1000203640e3817b0016524424282551bee0822014c0190006164401340198262004600486f915ce065c8288d8f027e11f401481d109c6001c03b807d02f214cc5f4809480130014008803114be065c00482e7090a0014291818b036e00b430680ff0056051c0a791ff10861d2402082f10032052c7438c4f1e5900ae00482e7090a00ac002402d85ce121400281b1005752dc0984009a40a065c0f98005016a07ec07c80090482448c17282a7048e060c38981c68013002407c81fb016a48140cb81f30056086cab5829903de1e741778610805707cc10c80d9000a0fbc0ea9453045900260fd9205001200ac3d34009816a21ec004402b83e6086406c800506ea0fbc0ea822c8053050409f84e90e11009e0028007027d007616a8ca7160a094c3224019838a001a007c1dd02e1002e1158000801303e405a8317033d00060048001020a143405740018002001c2a6800902fa001c29180490a9a009c01282db0e4620fc004800b0a1a034a005c7d7095600cc119850d01810026003852300921534013802505b61c8c42088090ffe160c2c8858d0e2600240828101015e040c00590c90b56043c07980c501b6064c92b80b100323962005c103004e17c400580db24ae083c0ff879101cd002e013872310821f04081866d013e04041b78143026a20fc3eb80f303564a84334803307ae0d440e784ad15c633f48b58b928013001c2a6800901fe000c05f4009800e16442c18589297e000605580010139001e2cc80090b4a00140048007018e444c11b94b108b24f8c001813a800f009400494c528f6002c18a8007032e183400291db001e0e540664007803a001400384ed0d8a0094a3d8009298a183419b8bc509960c548ed800b0e26168c00d80d1044225b400281330366014a003c02528f60024a62860d066e00145e2831528a2)) (q (ReplayFast.packedGroup 2 0x490280310e2a00140e2800d023a000c00980070b12087400a82470b7e09d438a81c103be084c10a81b50402380440082b2800f000400281c5114100060188001000e066c004801101be25945f4813d00fa14ca008c011194e320c01093608023000c9c18ca680130024018819b0002001c82e8003298a) (q (ReplayFast.packedGroup 1 0x3dc135400381ee0012000c001000a16440008005038a249c0018079000200140e2800d023a000c0039383240a4f74018806f03c2002c0078246800f) (ReplayFast.packedGroup 0 0x205e40018001026200040bc801701c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33124 : (runProg 6 (evenMask 217) (s33124,get4 s33124 0) p33124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h64 h78 h79 h91 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33124 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),(R (R Z5192 u22 22) u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,(R Z5769 u106 106),Z2029,Z2029⟩,⟨Z2692,Z6878,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z214 65),(R Z4293 u26 26),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1322,(R (R (R Z5338 u26 26) u29 29) u62 62),Z1322,Z1322⟩,⟨Z2217,(R Z5851 u124 124),Z2217,Z2217⟩,⟨(R u117 Z2846 117),Z7114,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4618,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1703 65),(R Z5534 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2353,Z6210,Z2353,Z2353⟩,⟨Z3072,(R Z7412 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z811,(R (R Z5103 u22 22) u29 29),Z811,Z811⟩,⟨(R u117 Z1911 117),Z5683,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2481,Z6606,Z2481,Z2481⟩,⟨Z3496,Z7772,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5231 u29 29),Z1129,Z1129⟩,⟨Z2058,(R (R (R Z5786 u62 62) u106 106) u124 124),Z2058,Z2058⟩,⟨(R u53 Z2736 53),(R Z6934 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4418 u29 29),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1377 91),(R Z5369 u26 26),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨(R u128 Z2899 128),(R Z7193 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4664 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,(R Z5554 u29 29),Z1782,Z1782⟩,⟨(R (R Z2400 u78 78) u106 106),Z6280,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),(R Z7440 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z901,(R (R Z5136 u22 22) u62 62),Z901,Z901⟩,⟨Z1951,(R (R Z5705 u62 62) u124 124),Z1951,Z1951⟩,⟨Z2498,Z6674,Z2498,Z2498⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1169,(R Z5276 u106 106),Z1169,Z1169⟩,⟨Z2080,(R Z5809 u62 62),Z2080,Z2080⟩,⟨(R u53 Z2754 53),Z6986,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4524,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1422 91),(R (R Z5388 u26 26) u62 62),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2275,(R Z6044 u16 16),Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z7274,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4710 u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1818,(R Z5572 u29 29),Z1818,Z1818⟩,⟨(R u15 Z2416 15),(R Z6330 u16 16),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7475 u16 16),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u91 Z958 91),(R Z5158 u22 22),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1973,(R Z5723 u62 62),Z1973,Z1973⟩,⟨Z2597,Z6743,Z2597,Z2597⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4174 u22 22),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),(R Z5307 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,(R Z5829 u124 124),Z2151,Z2151⟩,⟨(R u53 Z2808 53),(R Z7053 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4577 u106 106) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1592 91),(R (R Z5409 u26 26) u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2326,Z6126,Z2326,Z2326⟩,⟨(R u121 Z2979 121),Z7339,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5065 u22 22),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1859 68),(R Z5665 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2448,Z6406,Z2448,Z2448⟩,⟨Z3415,Z7606,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5176 u22 22) u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R Z5751 u124 124),Z2009,Z2009⟩,⟨Z2645,(R Z6787 u16 16),Z2645,Z2645⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5202 u26 26),Z1105,Z1105⟩,⟨Z2034,(R Z5773 u106 106),Z2034,Z2034⟩,⟨(R Z2713 u124 124),Z6898,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z228,(R (R Z4308 u26 26) u62 62),Z228,Z228⟩,⟨(R Z1335 u94 94),(R Z5354 u26 26),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2223,(R (R Z5860 u62 62) u124 124),Z2223,Z2223⟩,⟨Z2859,Z7148,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z529 91),Z4628,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1734,(R Z5538 u29 29),Z1734,Z1734⟩,⟨(R u14 Z2361 14),Z6220,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3078 u64 64),(R Z7421 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5109 u22 22) u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5691 u62 62),Z1919,Z1919⟩,⟨(R u128 Z2486 128),Z6620,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R Z5248 u106 106),Z1153,Z1153⟩,⟨Z2064,Z5790,Z2064,Z2064⟩,⟨(R u117 Z2741 117),(R Z6939 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4480,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1386 91),(R (R Z5373 u26 26) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨(R u128 Z2903 128),(R Z7197 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4672,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1790,(R Z5560 u29 29),Z1790,Z1790⟩,⟨Z2404,(R Z6294 u16 16),Z2404,Z2404⟩,⟨(R u128 Z3243 128),(R Z7455 u16 16),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z914,(R Z5142 u22 22),Z914,Z914⟩,⟨Z1959,(R Z5709 u106 106),Z1959,Z1959⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6692,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3637,Z7827,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4126 u22 22) u26 26),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1177,(R Z5283 u62 62),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5814 u62 62) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2781 117),Z7005,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4545 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,(R (R Z5394 u26 26) u124 124),Z1487,Z1487⟩,⟨(R (R Z2292 u106 106) u124 124),Z6074,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2939 121),Z7287,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4722 u62 62) u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u4 Z1828 4),(R (R Z5578 u29 29) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u15 Z2420 15),(R Z6340 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3337,(R Z7480 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5163 u22 22) u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨Z2601,(R Z6749 u16 16),Z2601,Z2601⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4178 u22 22) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),(R Z5311 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2159,Z5834,Z2159,Z2159⟩,⟨(R u53 Z2818 53),(R Z7069 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4588 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R (R Z5415 u26 26) u62 62) u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2334,Z6150,Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z7366,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5070 u22 22) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1864 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2452 u79 79),Z6432,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3425,Z7656,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5180 u22 22) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,(R Z5756 u106 106),Z2013,Z2013⟩,⟨Z2660,(R Z6791 u16 16),Z2660,Z2660⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z5207 u26 26),Z1118,Z1118⟩,⟨Z2046,(R (R Z5777 u62 62) u106 106),Z2046,Z2046⟩,⟨(R Z2717 u124 124),Z6908,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z270,(R Z4387 u29 29),Z270,Z270⟩,⟨(R Z1339 u94 94),(R Z5359 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R Z5864 u62 62),Z2230,Z2230⟩,⟨(R Z2883 u64 64),Z7165,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4640 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1744,(R (R Z5543 u29 29) u106 106),Z1744,Z1744⟩,⟨Z2377,(R Z6236 u16 16),Z2377,Z2377⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7428 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,(R (R (R Z5113 u22 22) u29 29) u62 62),Z864,Z864⟩,⟨Z1937,(R Z5695 u124 124),Z1937,Z1937⟩,⟨(R u128 Z2490 128),Z6642,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3540,Z7794,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3863,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1160,(R Z5265 u124 124),Z1160,Z1160⟩,⟨Z2070,Z5795,Z2070,Z2070⟩,⟨(R u117 Z2745 117),(R Z6943 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4506 u62 62),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1390 91),(R (R Z5378 u26 26) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨(R u57 Z2914 57),Z7212,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z595,(R Z4681 u124 124),Z595,Z595⟩,⟨Z1803,(R (R Z5564 u29 29) u62 62),Z1803,Z1803⟩,⟨(R u15 Z2408 15),(R Z6306 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3247 128),(R Z7463 u16 16),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5149 u22 22) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1964,(R (R Z5715 u62 62) u106 106),Z1964,Z1964⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6728,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4158 u22 22),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z5295 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5821 u62 62),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2785 117),Z7023,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4550,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1498 u94 94),(R (R Z5400 u26 26) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2316,Z6088,Z2316,Z2316⟩,⟨(R u121 Z2943 121),(R Z7298 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z4730 u62 62),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨(R u4 Z1836 4),(R (R Z5582 u29 29) u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2430,Z6370,Z2430,Z2430⟩,⟨Z3352,(R Z7486 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z982 4),(R Z5167 u22 22),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1995,(R Z5735 u124 124),Z1995,Z1995⟩,⟨Z2608,Z6768,Z2608,Z2608⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4190 u26 26),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5330 u26 26) u29 29) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R u53 Z2822 53),(R Z7075 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z440,Z4601,Z440,Z440⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5522 u29 29) u106 106),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨(R u57 Z3011 57),Z7384,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R (R Z5078 u22 22) u26 26) u106 106),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u53 Z1879 53),Z5673,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2456,Z6470,Z2456,Z2456⟩,⟨Z3458,Z7683,Z3458,Z3458⟩⟩,⟨⟨Z1023,(R (R Z5184 u22 22) u124 124),Z1023,Z1023⟩,⟨Z2021,(R Z5760 u106 106),Z2021,Z2021⟩,⟨Z2666,Z6852,Z2666,Z2666⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z5226 u29 29),Z1125,Z1125⟩,⟨Z2053,(R (R Z5781 u62 62) u106 106),Z2053,Z2053⟩,⟨(R u53 Z2725 53),Z6923,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4406 u29 29),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1372 91),(R Z5364 u26 26),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,(R Z5870 u124 124),Z2235,Z2235⟩,⟨(R u128 Z2894 128),Z7184,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4653,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5548 u29 29) u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6266,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 Z3198 128),(R Z7432 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z891,(R Z5130 u22 22),Z891,Z891⟩,⟨Z1945,(R Z5700 u62 62),Z1945,Z1945⟩,⟨(R u128 Z2494 128),Z6658,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1164,(R Z5270 u106 106),Z1164,Z1164⟩,⟨Z2076,Z5801,Z2076,Z2076⟩,⟨(R u117 Z2750 117),Z6976,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4514 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,(R Z5382 u26 26),Z1394,Z1394⟩,⟨Z2264,Z6030,Z2264,Z2264⟩,⟨(R u121 Z2931 121),Z7244,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,(R Z4701 u62 62),Z645,Z645⟩,⟨Z1814,(R Z5568 u29 29),Z1814,Z1814⟩,⟨Z2412,(R Z6322 u16 16),Z2412,Z2412⟩,⟨(R u128 Z3293 128),(R Z7470 u16 16),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5154 u22 22) u106 106) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2581,Z6736,Z2581,Z2581⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4166 u22 22),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1205 u22 22),(R Z5301 u62 62),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2128 121),(R Z5825 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2789 117),Z7032,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4556 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1562 32),(R Z5404 u26 26),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2321,Z6102,Z2321,Z2321⟩,⟨(R u57 Z2948 57),(R Z7303 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R (R Z5059 u22 22) u29 29),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R u68 Z1851 68),(R (R Z5586 u29 29) u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2438,Z6384,Z2438,Z2438⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z989 4),(R Z5171 u22 22),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2004,(R Z5745 u62 62),Z2004,Z2004⟩,⟨Z2623,(R Z6781 u16 16),Z2623,Z2623⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4248 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5334 u26 26) u29 29),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2210,(R Z5844 u124 124),Z2210,Z2210⟩,⟨(R u117 Z2836 117),(R Z7079 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4609 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5527 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7390,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5084 u22 22) u26 26),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u117 Z1903 117),(R Z5678 u62 62),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6486,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3489,Z7712,Z3489,Z3489⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5188 u22 22) u62 62),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2025,(R (R Z5765 u106 106) u124 124),Z2025,Z2025⟩,⟨Z2671,Z6870,Z2671,Z2671⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1069 117),(R (R Z5194 u26 26) u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z5770 u106 106),Z2030,Z2030⟩,⟨Z2693,Z6879,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4301 u26 26) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1328,(R (R Z5339 u26 26) u29 29),Z1328,Z1328⟩,⟨Z2219,(R Z5855 u62 62),Z2219,Z2219⟩,⟨(R u117 Z2847 117),Z7115,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨Z1706,(R Z5535 u29 29),Z1706,Z1706⟩,⟨(R u14 Z2355 14),Z6212,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3073 u64 64),(R Z7417 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5105 u22 22) u29 29) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R Z5684 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u128 Z2483 128),Z6610,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3498,Z7773,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,(R (R Z5232 u29 29) u124 124),Z1130,Z1130⟩,⟨Z2059,(R (R Z5787 u106 106) u124 124),Z2059,Z2059⟩,⟨(R u117 Z2737 117),(R Z6935 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z304,(R Z4419 u29 29),Z304,Z304⟩,⟨(R u91 Z1379 91),(R (R Z5370 u26 26) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨(R u128 Z2900 128),(R Z7194 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4666 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,(R (R Z5556 u29 29) u124 124),Z1787,Z1787⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨(R Z3234 u64 64),(R Z7441 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z908,(R Z5137 u22 22),Z908,Z908⟩,⟨Z1952,(R Z5706 u124 124),Z1952,Z1952⟩,⟨(R u128 Z2499 128),Z6678,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3620,Z7821,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1172,Z5278,Z1172,Z1172⟩,⟨Z2081,(R Z5811 u124 124),Z2081,Z2081⟩,⟨(R u53 Z2756 53),Z6988,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4528,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1423 91),(R Z5390 u26 26),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6050,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2936 121),Z7275,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4712 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1822 4),(R (R Z5575 u29 29) u62 62),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u15 Z2417 15),(R Z6334 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7476 u16 16),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u91 Z961 91),(R Z5159 u22 22),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1974,Z5724,Z1974,Z1974⟩,⟨Z2598,Z6744,Z2598,Z2598⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4175 u22 22),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),(R Z5308 u62 62),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2154,(R Z5830 u62 62),Z2154,Z2154⟩,⟨(R u53 Z2809 53),Z7057,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4582 u62 62) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1594,(R (R Z5412 u26 26) u124 124),Z1594,Z1594⟩,⟨Z2328,Z6138,Z2328,Z2328⟩,⟨(R u121 Z2981 121),Z7340,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5066 u22 22),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1860 68),(R Z5666 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2449 u79 79),Z6422,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3417,Z7615,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5177 u22 22),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R Z5752 u62 62),Z2010,Z2010⟩,⟨Z2647,(R Z6788 u16 16),Z2647,Z2647⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5204 u26 26),Z1108,Z1108⟩,⟨Z2038,(R Z5774 u106 106),Z2038,Z2038⟩,⟨(R Z2714 u124 124),Z6901,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4310 u26 26),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1336 u94 94),(R Z5355 u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z5861 u124 124),Z2224,Z2224⟩,⟨Z2878,Z7154,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z535 91),Z4629,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1735,(R (R Z5539 u29 29) u124 124),Z1735,Z1735⟩,⟨(R u14 Z2363 14),Z6222,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7423 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5110 u22 22) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨Z2487,Z6622,Z2487,Z2487⟩,⟨Z3505,Z7787,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1155,(R Z5255 u124 124),Z1155,Z1155⟩,⟨Z2065,Z5792,Z2065,Z2065⟩,⟨(R u117 Z2742 117),(R Z6940 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4493,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1387 91),(R (R Z5374 u26 26) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨Z2904,(R Z7198 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z589 68),Z4673,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1796,(R Z5561 u29 29),Z1796,Z1796⟩,⟨(R u15 Z2405 15),(R Z6298 u16 16),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3244 128),(R Z7456 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z915,(R (R Z5145 u22 22) u124 124),Z915,Z915⟩,⟨Z1961,(R Z5710 u106 106),Z1961,Z1961⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6713,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3639,Z7835,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4143 u22 22),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1178,Z5284,Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R Z5815 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2782 117),Z7006,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4546 u62 62),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1490,(R Z5396 u26 26),Z1490,Z1490⟩,⟨(R Z2293 u124 124),Z6078,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2940 121),Z7290,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R (R Z4723 u62 62) u124 124),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨(R u4 Z1831 4),(R (R Z5579 u29 29) u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u15 Z2421 15),(R Z6342 u16 16),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3339,(R Z7481 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z976 4),(R Z5164 u22 22),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,(R Z5729 u124 124),Z1982,Z1982⟩,⟨Z2602,Z6760,Z2602,Z2602⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4182 u22 22) u62 62),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1234 u96 96),(R Z5312 u62 62),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2161,(R (R Z5835 u62 62) u124 124),Z2161,Z2161⟩,⟨(R u53 Z2819 53),(R Z7070 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4592,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5416 u26 26) u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2336,Z6154,Z2336,Z2336⟩,⟨(R u57 Z3001 57),Z7367,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5071 u22 22) u62 62),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1865,(R (R Z5670 u62 62) u106 106),Z1865,Z1865⟩,⟨(R Z2453 u79 79),Z6442,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3427,Z7663,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5181 u22 22) u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z5757 u106 106),Z2014,Z2014⟩,⟨Z2661,Z6815,Z2661,Z2661⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R Z5223 u29 29),Z1121,Z1121⟩,⟨Z2050,(R Z5778 u106 106),Z2050,Z2050⟩,⟨(R Z2718 u124 124),Z6913,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4390 u29 29),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1340 u94 94),(R (R Z5360 u26 26) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2232,(R (R Z5866 u62 62) u124 124),Z2232,Z2232⟩,⟨(R u128 Z2890 128),Z7167,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4642 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1750,(R (R Z5544 u29 29) u106 106),Z1750,Z1750⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7429 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5114 u22 22) u29 29),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1938,Z5697,Z1938,Z1938⟩,⟨Z2491,Z6646,Z2491,Z2491⟩,⟨Z3543,Z7803,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1161,(R Z5266 u62 62),Z1161,Z1161⟩,⟨Z2071,Z5798,Z2071,Z2071⟩,⟨(R u117 Z2747 117),(R Z6944 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R Z4508 u62 62),Z334,Z334⟩,⟨(R u91 Z1391 91),(R (R (R Z5379 u26 26) u106 106) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,Z6014,Z2256,Z2256⟩,⟨(R u57 Z2917 57),Z7224,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,(R Z4686 u62 62),Z599,Z599⟩,⟨Z1805,(R Z5565 u29 29),Z1805,Z1805⟩,⟨Z2409,(R Z6314 u16 16),Z2409,Z2409⟩,⟨Z3256,(R Z7464 u16 16),Z3256,Z3256⟩⟩,⟨⟨Z940,(R (R Z5150 u22 22) u106 106),Z940,Z940⟩,⟨Z1965,(R Z5716 u106 106),Z1965,Z1965⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6731,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4160 u22 22),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1187 32),(R Z5296 u62 62),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2123 121),Z5822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2786 117),Z7027,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4552,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1499,(R (R Z5401 u26 26) u62 62),Z1499,Z1499⟩,⟨Z2318,Z6090,Z2318,Z2318⟩,⟨(R u121 Z2944 121),(R Z7300 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4731 u62 62),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1837 4),(R Z5583 u29 29),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2432,Z6374,Z2432,Z2432⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z984 4),(R Z5168 u22 22),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z5737,Z1998,Z1998⟩,⟨Z2609,Z6770,Z2609,Z2609⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4241 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R (R Z5331 u26 26) u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R u117 Z2833 117),(R Z7076 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z447 14),Z4602,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1659,(R Z5523 u29 29),Z1659,Z1659⟩,⟨Z2345,(R Z6174 u16 16),Z2345,Z2345⟩,⟨(R u57 Z3013 57),Z7385,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5080 u22 22) u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2459,Z6474,Z2459,Z2459⟩,⟨Z3465,Z7701,Z3465,Z3465⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5185 u22 22) u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2022,(R Z5761 u106 106),Z2022,Z2022⟩,⟨Z2667,Z6859,Z2667,Z2667⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z5227 u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,(R (R Z5783 u106 106) u124 124),Z2054,Z2054⟩,⟨(R u53 Z2728 53),Z6928,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4410 u29 29) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1373 91),(R Z5365 u26 26),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,(R (R Z5872 u62 62) u124 124),Z2236,Z2236⟩,⟨Z2895,Z7185,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),Z4658,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5549 u29 29) u62 62) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6270,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3209 u94 94),(R Z7435 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z895,(R Z5131 u22 22),Z895,Z895⟩,⟨Z1946,(R Z5702 u124 124),Z1946,Z1946⟩,⟨Z2495,Z6662,Z2495,Z2495⟩,⟨Z3615,Z7810,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,(R Z5271 u106 106),Z1165,Z1165⟩,⟨Z2077,Z5802,Z2077,Z2077⟩,⟨(R u117 Z2751 117),Z6978,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4515 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1412 32),(R Z5383 u26 26),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2267,Z6040,Z2267,Z2267⟩,⟨(R u121 Z2932 121),Z7261,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4702 u62 62),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1815,(R (R Z5569 u29 29) u124 124),Z1815,Z1815⟩,⟨Z2413,(R Z6324 u16 16),Z2413,Z2413⟩,⟨(R u128 Z3298 128),(R Z7471 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u91 Z945 91),(R (R (R Z5155 u22 22) u62 62) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1970,Z5720,Z1970,Z1970⟩,⟨Z2582,Z6737,Z2582,Z2582⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4167 u22 22),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1212,(R Z5304 u124 124),Z1212,Z1212⟩,⟨(R Z2131 u106 106),(R Z5826 u62 62),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2805,(R Z7038 u16 16),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z398 1),(R Z4562 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5405 u26 26) u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2322,(R Z6110 u16 16),Z2322,Z2322⟩,⟨(R u57 Z2949 57),(R Z7304 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5061 u22 22),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),(R Z5653 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2439,Z6390,Z2439,Z2439⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z990 4),(R Z5172 u22 22),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2005,(R Z5747 u124 124),Z2005,Z2005⟩,⟨Z2634,(R Z6782 u16 16),Z2634,Z2634⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4258 u26 26) u29 29),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R (R Z5335 u26 26) u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z5847 u124 124),Z2212,Z2212⟩,⟨(R u117 Z2843 117),(R Z7080 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4612 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1694 65),(R Z5528 u29 29),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2349,Z6200,Z2349,Z2349⟩,⟨(R u121 Z3039 121),Z7392,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z5085 u22 22) u26 26) u124 124),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u117 Z1905 117),Z5679,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6502,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3491,Z7715,Z3491,Z3491⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5189 u22 22),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R (R Z5766 u62 62) u106 106),Z2026,Z2026⟩,⟨Z2677,Z6871,Z2677,Z2677⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,(R (R Z5198 u26 26) u106 106),Z1070,Z1070⟩,⟨Z2032,(R (R Z5771 u106 106) u124 124),Z2032,Z2032⟩,⟨Z2698,(R Z6886 u16 16),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4304 u26 26) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1329,(R Z5352 u26 26),Z1329,Z1329⟩,⟨Z2220,(R Z5858 u62 62),Z2220,Z2220⟩,⟨(R u117 Z2848 117),Z7124,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4622,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1712,(R Z5536 u29 29),Z1712,Z1712⟩,⟨(R u14 Z2357 14),Z6214,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3074 u64 64),(R Z7419 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5107 u22 22) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5685 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2484,Z6612,Z2484,Z2484⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R (R Z5233 u29 29) u62 62),Z1135,Z1135⟩,⟨Z2061,(R (R Z5788 u62 62) u106 106),Z2061,Z2061⟩,⟨(R u117 Z2738 117),(R Z6937 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,(R Z4420 u29 29),Z317,Z317⟩,⟨(R u91 Z1384 91),(R (R Z5371 u26 26) u62 62),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2241,(R Z5970 u16 16),Z2241,Z2241⟩,⟨Z2901,(R Z7195 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z583 68),(R Z4668 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1788,(R (R Z5557 u29 29) u62 62),Z1788,Z1788⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨(R Z3235 u64 64),(R Z7442 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z911,(R (R Z5138 u22 22) u106 106),Z911,Z911⟩,⟨Z1954,(R Z5707 u62 62),Z1954,Z1954⟩,⟨(R u128 Z2500 128),Z6682,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3633,Z7823,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1174,Z5281,Z1174,Z1174⟩,⟨Z2082,(R Z5812 u62 62),Z2082,Z2082⟩,⟨(R u53 Z2759 53),Z6989,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4530,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5391 u26 26),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2290 u106 106),Z6054,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2937 121),Z7280,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4720,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1825 4),(R Z5576 u29 29),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2418,(R Z6336 u16 16),Z2418,Z2418⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7477 u16 16),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨Z966,(R Z5161 u22 22),Z966,Z966⟩,⟨Z1975,Z5725,Z1975,Z1975⟩,⟨Z2599,Z6745,Z2599,Z2599⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4176 u22 22),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1231,Z5309,Z1231,Z1231⟩,⟨Z2157,(R Z5832 u124 124),Z2157,Z2157⟩,⟨(R u53 Z2810 53),Z7064,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4584 u62 62) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1597 91),(R (R Z5413 u26 26) u62 62),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2330,Z6142,Z2330,Z2330⟩,⟨(R (R Z2998 u106 106) u124 124),Z7349,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5067 u22 22),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1862 68),(R Z5667 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2450 u79 79),Z6426,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3420,Z7641,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5178 u22 22),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2011,(R Z5754 u106 106),Z2011,Z2011⟩,⟨Z2649,(R Z6789 u16 16),Z2649,Z2649⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5205 u26 26) u124 124),Z1114,Z1114⟩,⟨Z2044,(R Z5775 u106 106),Z2044,Z2044⟩,⟨Z2715,(R Z6902 u16 16),Z2715,Z2715⟩⟩,⟨⟨(R Z251 u22 22),(R Z4311 u26 26),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R Z1337 u94 94),(R Z5356 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2226,(R Z5862 u62 62),Z2226,Z2226⟩,⟨(R Z2880 u64 64),Z7159,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4636,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1736,(R (R Z5540 u29 29) u62 62),Z1736,Z1736⟩,⟨(R u14 Z2366 14),Z6224,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7425 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u22 22) u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,Z5693,Z1926,Z1926⟩,⟨(R u128 Z2488 128),Z6630,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3506,Z7788,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1157,(R Z5256 u62 62),Z1157,Z1157⟩,⟨Z2066,(R Z5793 u124 124),Z2066,Z2066⟩,⟨(R u117 Z2743 117),(R Z6941 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,Z4499,Z330,Z330⟩,⟨(R u91 Z1388 91),(R (R Z5375 u26 26) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2246,Z6002,Z2246,Z2246⟩,⟨(R u128 Z2905 128),(R Z7199 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4674,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1799,(R Z5562 u29 29),Z1799,Z1799⟩,⟨Z2406,(R Z6300 u16 16),Z2406,Z2406⟩,⟨(R u128 Z3245 128),(R Z7457 u16 16),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z916,(R (R Z5146 u22 22) u62 62),Z916,Z916⟩,⟨Z1962,(R Z5711 u106 106),Z1962,Z1962⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6716 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4151 u22 22) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1179,Z5285,Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z5816 u62 62),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2783 117),Z7012,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4547 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u94 94),(R Z5397 u26 26),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6082,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2941 121),(R Z7295 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4724 u62 62) u124 124),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u4 Z1833 4),(R Z5580 u29 29),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2428,Z6350,Z2428,Z2428⟩,⟨Z3341,(R Z7483 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z978 4),(R Z5165 u22 22),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z5730 u62 62),Z1984,Z1984⟩,⟨Z2606,Z6761,Z2606,Z2606⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4184 u22 22) u62 62),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5328 u26 26) u29 29),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2162,(R Z5836 u124 124),Z2162,Z2162⟩,⟨(R u53 Z2820 53),(R Z7071 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4596,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1611 32),(R (R Z5417 u26 26) u62 62),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨(R u57 Z3002 57),Z7373,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z5072 u22 22),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1871,(R Z5671 u106 106),Z1871,Z1871⟩,⟨Z2454,Z6462,Z2454,Z2454⟩,⟨Z3430,Z7670,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5182 u22 22),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2016,(R (R Z5758 u106 106) u124 124),Z2016,Z2016⟩,⟨Z2663,Z6825,Z2663,Z2663⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),(R Z5224 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2051,(R Z5779 u106 106),Z2051,Z2051⟩,⟨(R u53 Z2721 53),Z6914,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4391 u29 29),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1368 91),(R Z5362 u26 26),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2233,(R Z5868 u62 62),Z2233,Z2233⟩,⟨Z2891,(R Z7173 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z555 4),(R Z4644 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),(R (R Z5545 u29 29) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2388,Z6260,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7430 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5128 u22 22) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1939,Z5698,Z1939,Z1939⟩,⟨(R u128 Z2492 128),Z6654,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3550,Z7805,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1162,Z5267,Z1162,Z1162⟩,⟨Z2072,(R Z5799 u124 124),Z2072,Z2072⟩,⟨(R u117 Z2748 117),Z6955,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4510,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1392 91),(R (R (R Z5380 u26 26) u62 62) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2259,Z6018,Z2259,Z2259⟩,⟨(R u57 Z2921 57),Z7234,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4693,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1808,(R Z5566 u29 29),Z1808,Z1808⟩,⟨(R u15 Z2410 15),(R Z6316 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3263,(R Z7465 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5151 u22 22) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1966,Z5717,Z1966,Z1966⟩,⟨Z2560,Z6732,Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4162 u22 22),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1190 32),Z5297,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2125 121),Z5823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2787 117),Z7028,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R Z4554 u106 106),Z384,Z384⟩,⟨Z1553,(R Z5402 u26 26),Z1553,Z1553⟩,⟨Z2319,Z6092,Z2319,Z2319⟩,⟨(R u121 Z2945 121),(R Z7301 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 (R u14 Z671 14) 30),(R Z4732 u62 62),(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,⟨(R u4 Z1838 4),(R (R (R Z5584 u29 29) u62 62) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2433,Z6378,Z2433,Z2433⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5169 u22 22) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,(R Z5741 u62 62),Z2001,Z2001⟩,⟨Z2611,Z6775,Z2611,Z2611⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4243 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5332 u26 26) u29 29),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,(R Z5840 u124 124),Z2198,Z2198⟩,⟨(R u117 Z2834 117),(R Z7077 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z464 u26 26),Z4604,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1663 1),(R Z5524 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2346,(R Z6176 u16 16),Z2346,Z2346⟩,⟨(R u121 Z3036 121),Z7388,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5081 u22 22) u26 26),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u53 Z1888 53),Z5676,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2465,Z6476,Z2465,Z2465⟩,⟨Z3467,Z7702,Z3467,Z3467⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5186 u22 22),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2023,(R Z5762 u106 106),Z2023,Z2023⟩,⟨Z2668,Z6860,Z2668,Z2668⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R Z5228 u29 29),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2055,(R (R Z5784 u62 62) u106 106),Z2055,Z2055⟩,⟨(R u53 Z2729 53),Z6929,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,(R (R Z4414 u29 29) u62 62),Z281,Z281⟩,⟨(R u91 Z1374 91),(R Z5366 u26 26),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨(R u128 Z2896 128),(R Z7190 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4660,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1764 u106 106),(R (R Z5550 u29 29) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2398 u78 78),Z6274,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3211,(R Z7438 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z897,(R Z5132 u22 22),Z897,Z897⟩,⟨Z1949,(R Z5703 u62 62),Z1949,Z1949⟩,⟨(R u128 Z2496 128),Z6664,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3616,Z7812,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1166,(R (R Z5274 u106 106) u124 124),Z1166,Z1166⟩,⟨Z2078,(R Z5805 u62 62),Z2078,Z2078⟩,⟨(R u117 Z2752 117),Z6979,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4518,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1413 32),(R Z5385 u26 26),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2268,(R Z6041 u16 16),Z2268,Z2268⟩,⟨(R u121 Z2933 121),Z7262,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4704 u62 62),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1816,(R (R Z5570 u29 29) u62 62),Z1816,Z1816⟩,⟨(R u15 Z2414 15),(R Z6326 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3304 128),(R Z7472 u16 16),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5156 u22 22) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,Z5721,Z1971,Z1971⟩,⟨Z2584,Z6740,Z2584,Z2584⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4168 u22 22),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,(R Z5305 u62 62),Z1221,Z1221⟩,⟨Z2147,Z5827,Z2147,Z2147⟩,⟨Z2806,Z7049,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),(R Z4569 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1573 15),(R Z5407 u26 26),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2323,Z6118,Z2323,Z2323⟩,⟨(R u57 Z2954 57),(R Z7305 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5063 u22 22) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1854 68),(R Z5661 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2441,Z6394,Z2441,Z2441⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),(R Z5174 u22 22),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2007,(R Z5748 u62 62),Z2007,Z2007⟩,⟨Z2635,(R Z6784 u16 16),Z2635,Z2635⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4280 u26 26),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R (R Z5336 u26 26) u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z5849,Z2215,Z2215⟩,⟨(R u117 Z2844 117),Z7104,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4614 u62 62),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1698 65),(R (R Z5530 u29 29) u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2350,Z6204,Z2350,Z2350⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7400 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5086 u22 22) u26 26) u62 62),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u117 Z1907 117),Z5680,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6526,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3493,Z7720,Z3493,Z3493⟩⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5190 u22 22) u62 62) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,(R Z5767 u106 106),Z2027,Z2027⟩,⟨Z2690,Z6874,Z2690,Z2690⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1103,(R Z5201 u26 26),Z1103,Z1103⟩,⟨Z2033,(R (R Z5772 u62 62) u106 106),Z2033,Z2033⟩,⟨Z2699,Z6897,Z2699,Z2699⟩⟩,⟨⟨Z225,(R (R Z4306 u26 26) u62 62),Z225,Z225⟩,⟨Z1330,(R (R Z5353 u26 26) u106 106),Z1330,Z1330⟩,⟨Z2221,Z5859,Z2221,Z2221⟩,⟨Z2857,Z7141,Z2857,Z2857⟩⟩,⟨⟨Z523,Z4624,Z523,Z523⟩,⟨Z1729,(R Z5537 u29 29),Z1729,Z1729⟩,⟨Z2359,Z6218,Z2359,Z2359⟩,⟨(R Z3075 u64 64),(R Z7420 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5108 u22 22) u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R Z5690 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2485,Z6614,Z2485,Z2485⟩,⟨Z3501,Z7783,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5234 u29 29),Z1146,Z1146⟩,⟨Z2062,Z5789,Z2062,Z2062⟩,⟨(R u117 Z2740 117),(R Z6938 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,Z4470,Z323,Z323⟩,⟨(R u91 Z1385 91),(R Z5372 u26 26),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u128 Z2902 128),(R Z7196 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4670,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1789,(R Z5559 u29 29),Z1789,Z1789⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨Z3237,(R Z7453 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z913,(R Z5140 u22 22),Z913,Z913⟩,⟨Z1957,(R Z5708 u106 106),Z1957,Z1957⟩,⟨Z2502,Z6684,Z2502,Z2502⟩,⟨Z3635,Z7825,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4124 u22 22),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1175,(R Z5282 u124 124),Z1175,Z1175⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨(R u117 Z2780 117),Z7004,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4533,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,(R Z5393 u26 26),Z1485,Z1485⟩,⟨(R (R Z2291 u106 106) u124 124),Z6068,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2938 121),Z7283,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R (R Z4721 u62 62) u124 124),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨(R u4 Z1827 4),(R Z5577 u29 29),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u15 Z2419 15),(R Z6338 u16 16),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3331,(R Z7479 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z970,(R (R Z5162 u22 22) u124 124),Z970,Z970⟩,⟨Z1976,Z5726,Z1976,Z1976⟩,⟨Z2600,Z6748,Z2600,Z2600⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4177 u22 22) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1232 u96 96),(R (R Z5310 u62 62) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2158,(R Z5833 u62 62),Z2158,Z2158⟩,⟨(R u53 Z2817 53),Z7065,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4586 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5414 u26 26),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2332,Z6146,Z2332,Z2332⟩,⟨Z2999,Z7350,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z722 15),(R Z5069 u22 22),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1863 68),(R Z5668 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2451 u79 79),Z6430,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3422,Z7655,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5179 u22 22),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R Z5755 u106 106),Z2012,Z2012⟩,⟨Z2658,(R Z6790 u16 16),Z2658,Z2658⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R (R Z5206 u26 26) u62 62),Z1115,Z1115⟩,⟨Z2045,(R (R Z5776 u106 106) u124 124),Z2045,Z2045⟩,⟨(R Z2716 u124 124),Z6904,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z264,(R (R Z4382 u29 29) u106 106),Z264,Z264⟩,⟨Z1338,(R Z5357 u26 26),Z1338,Z1338⟩,⟨Z2228,(R Z5863 u124 124),Z2228,Z2228⟩,⟨(R Z2881 u64 64),Z7163,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R Z4637 u124 124),Z546,Z546⟩,⟨Z1738,(R (R Z5542 u29 29) u106 106),Z1738,Z1738⟩,⟨Z2376,(R Z6234 u16 16),Z2376,Z2376⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7426 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,(R (R (R Z5112 u22 22) u29 29) u124 124),Z859,Z859⟩,⟨Z1935,Z5694,Z1935,Z1935⟩,⟨Z2489,Z6634,Z2489,Z2489⟩,⟨Z3538,Z7791,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨Z2068,(R Z5794 u62 62),Z2068,Z2068⟩,⟨(R u117 Z2744 117),(R Z6942 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4501 u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1389 91),(R (R Z5376 u26 26) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2248,Z6006,Z2248,Z2248⟩,⟨Z2908,(R Z7200 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z592 68),Z4679,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1802,(R (R Z5563 u29 29) u124 124),Z1802,Z1802⟩,⟨Z2407,(R Z6302 u16 16),Z2407,Z2407⟩,⟨(R u128 Z3246 128),(R Z7458 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z917,(R (R Z5148 u22 22) u106 106),Z917,Z917⟩,⟨Z1963,(R (R Z5714 u106 106) u124 124),Z1963,Z1963⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6727,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,Z7843,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4154 u22 22),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1181,(R Z5290 u62 62),Z1181,Z1181⟩,⟨(R u57 Z2100 57),(R Z5820 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2784 117),Z7018,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4548 u62 62),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1496 u94 94),(R Z5399 u26 26),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2295,Z6086,Z2295,Z2295⟩,⟨(R u121 Z2942 121),(R Z7296 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u30 (R u14 Z662 14) 30),(R Z4729 u62 62),(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,⟨(R u4 Z1834 4),(R (R Z5581 u29 29) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2429,Z6358,Z2429,Z2429⟩,⟨Z3351,(R Z7484 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z980 4),(R Z5166 u22 22),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1986,Z5731,Z1986,Z1986⟩,⟨Z2607,(R Z6764 u16 16),Z2607,Z2607⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4189 u26 26),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R (R Z5329 u26 26) u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5837 u62 62),Z2189,Z2189⟩,⟨(R u53 Z2821 53),(R Z7073 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,Z4600,Z436,Z436⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5521 u29 29),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2342,Z6162,Z2342,Z2342⟩,⟨(R u57 Z3010 57),Z7379,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R (R Z5074 u22 22) u26 26) u29 29),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u53 Z1874 53),Z5672,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2455,Z6466,Z2455,Z2455⟩,⟨Z3451,Z7682,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5183 u22 22),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,(R (R Z5759 u62 62) u106 106),Z2018,Z2018⟩,⟨Z2665,Z6835,Z2665,Z2665⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),(R (R Z5225 u29 29) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,(R (R Z5780 u106 106) u124 124),Z2052,Z2052⟩,⟨(R u53 Z2724 53),(R Z6917 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z277,(R Z4398 u29 29),Z277,Z277⟩,⟨(R u91 Z1370 91),(R (R Z5363 u26 26) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2234,(R (R Z5869 u62 62) u124 124),Z2234,Z2234⟩,⟨(R u128 Z2893 128),Z7179,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4648,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1761,(R (R Z5546 u29 29) u106 106),Z1761,Z1761⟩,⟨(R Z2395 u106 106),Z6262,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 Z3196 128),(R Z7431 u16 16),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R Z5129 u22 22),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z1942,(R Z5699 u124 124),Z1942,Z1942⟩,⟨Z2493,Z6656,Z2493,Z2493⟩,⟨Z3585,Z7806,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R Z5269 u106 106),Z1163,Z1163⟩,⟨Z2073,(R Z5800 u62 62),Z2073,Z2073⟩,⟨(R u117 Z2749 117),Z6964,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4512,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1393 91),(R (R Z5381 u26 26) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2261,Z6022,Z2261,Z2261⟩,⟨(R u121 Z2930 121),Z7235,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z644,(R Z4697 u124 124),Z644,Z644⟩,⟨Z1813,(R Z5567 u29 29),Z1813,Z1813⟩,⟨(R u15 Z2411 15),(R Z6318 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3292 128),(R Z7469 u16 16),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5153 u22 22) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2576,(R Z6733 u16 16),Z2576,Z2576⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4164 u22 22),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1191 32),(R Z5300 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),Z7031,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,(R Z4555 u106 106),Z387,Z387⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5403 u26 26),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2320,Z6094,Z2320,Z2320⟩,⟨Z2946,(R Z7302 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u30 (R u14 Z672 14) 30),(R (R Z5057 u22 22) u26 26),(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,⟨(R u68 Z1848 68),(R (R Z5585 u29 29) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2435,Z6382,Z2435,Z2435⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5170 u22 22) u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2003,Z5743,Z2003,Z2003⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4245 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5333 u26 26) u29 29),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2207,Z5843,Z2207,Z2207⟩,⟨(R u117 Z2835 117),(R Z7078 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z469,Z4608,Z469,Z469⟩,⟨(R u65 Z1689 65),(R Z5525 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨(R u121 Z3037 121),Z7389,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5082 u22 22) u26 26),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1900 117),(R Z5677 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2475 u64 64),Z6482,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3488,Z7709,Z3488,Z3488⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5187 u22 22) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2024,(R Z5764 u106 106),Z2024,Z2024⟩,⟨Z2670,Z6865,Z2670,Z2670⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5230 u29 29),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2056,(R Z5785 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2735 53),(R Z6933 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4416 u29 29) u62 62),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u91 Z1375 91),(R Z5367 u26 26),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2238,Z5958,Z2238,Z2238⟩,⟨Z2897,(R Z7191 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z577 68),(R Z4662 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1765,(R Z5552 u29 29),Z1765,Z1765⟩,⟨(R (R Z2399 u78 78) u106 106),Z6278,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3232 u64 64),(R Z7439 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z899,(R (R Z5135 u22 22) u124 124),Z899,Z899⟩,⟨Z1950,Z5704,Z1950,Z1950⟩,⟨(R u128 Z2497 128),Z6666,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3617,Z7818,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1167,(R (R Z5275 u62 62) u106 106),Z1167,Z1167⟩,⟨Z2079,(R Z5808 u124 124),Z2079,Z2079⟩,⟨Z2753,Z6985,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z4520,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z5387 u26 26) u124 124),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2273,(R Z6042 u16 16),Z2273,Z2273⟩,⟨(R u121 Z2934 121),Z7269,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4705,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1817,(R Z5571 u29 29),Z1817,Z1817⟩,⟨Z2415,(R Z6328 u16 16),Z2415,Z2415⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7474 u16 16),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨Z956,(R Z5157 u22 22),Z956,Z956⟩,⟨Z1972,(R Z5722 u124 124),Z1972,Z1972⟩,⟨Z2585,Z6742,Z2585,Z2585⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4169 u22 22),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1224,Z5306,Z1224,Z1224⟩,⟨Z2149,Z5828,Z2149,Z2149⟩,⟨(R u53 Z2807 53),Z7050,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4571 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1590 91),(R Z5408 u26 26),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2325,Z6122,Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z7329,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5064 u22 22),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),(R Z5663 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2444,Z6402,Z2444,Z2444⟩,⟨Z3413,Z7602,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5175 u22 22) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2008,(R (R Z5750 u62 62) u124 124),Z2008,Z2008⟩,⟨Z2639,(R Z6786 u16 16),Z2639,Z2639⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4289 u26 26),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1316,(R (R (R Z5337 u26 26) u29 29) u124 124),Z1316,Z1316⟩,⟨Z2216,(R (R Z5850 u62 62) u124 124),Z2216,Z2216⟩,⟨(R u117 Z2845 117),Z7109,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4616 u62 62),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R Z5531 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u14 Z2352 14),Z6206,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7408 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5087 u22 22) u26 26),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1909 117),Z5681,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6592,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3495,Z7727,Z3495,Z3495⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5191 u22 22) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,(R Z5768 u106 106),Z2028,Z2028⟩,⟨Z2691,Z6876,Z2691,Z2691⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33124 ok33124)
